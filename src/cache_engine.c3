// moka/cache_engine — the moka-style TTL cache engine, the C3 port of the
// C twin's cache_engine.c: 16 shards (one DashMap{String, Slot, 16}), fills
// that never run under the shard lock (exactly one leader fills, concurrent
// callers wait on the leader's condition variable and share the result), a
// 5-second tombstone grace that keeps evicted bytes readable through the
// request's send, a bounded sweep (SWEEP_WINDOW entries scanned per eviction,
// expired ones first, else the oldest by expiry time), and a brotli twin of
// every body at COMPRESS_MIN_BYTES or more, compressed once per fill, never
// per request.
//
// The engine is generic on purpose: a String key to a CachedBody{raw, brotli}
// byte cache with a time to live, single-flight fills, tombstones and a
// bounded sweep. It carries no business strings — callers build their own
// keys with createTheCacheKey and bring their own fills (FillFn).
//
// The C-law doors are free functions taking the engine or entry pointer,
// because the C doors accept nullptr and a C3 `&self` receiver traps on null
// before the guard runs, so the method form cannot carry that contract.

module moka;

import std::collections::list;
import std::atomic;
import std::thread;
import std::time;
import std::core::mem;

const sz COMPRESS_MIN_BYTES    = 1024;
const int SHARD_COUNT          = 16;
const sz SWEEP_WINDOW          = 64;
const long TOMBSTONE_GRACE_SEC = 5;

struct CachedBody
{
	String raw;
	String brotli;
}

alias FillFn = fn String(void* ctx);

struct CacheEntry
{
	String key;
	String raw;
	String brotli;
	long expires_at;
	long retire_at;
}

struct InFlight
{
	String key;
	ConditionVariable cond;
	bool done;
	bool ok;
	int waiters;
}

struct Slot
{
	CacheEntry* entry;
	InFlight* flight;
}

alias CacheMap   = DashMap{String, Slot, SHARD_COUNT};
alias CacheShard = Shard{String, Slot};

struct CacheEngine
{
	sz max_entries;
	long ttl_sec;
	Atomic{sz} count;
	sz sweep_cursor;
	CacheMap map;
	Mutex tomb_lock;
	List{CacheEntry*} tombs;
	long next_sweep_sec;
}

// -- Helpers ------------------------------------------------------------------

fn long now_sec() @inline => ((long)time::now()) / (long)time::SEC;

fn String create_the_cache_key(String[] parts) => string::tjoin(parts, "|");

fn CacheEntry* create_the_cache_entry(String key, String raw)
{
	if (raw.len == 0) return null;

	/* The entry owns its copies (the C twin's contract): the caller's key and
	   the fill's body are usually request-pool memory that dies at the
	   response send, while the entry lives for the TTL — the borrow ruling's
	   own exception (the source's lifetime is genuinely shorter). */
	String owned_key = key.copy(mem);
	String owned_raw = raw.copy(mem);

	String brotli;
	if (raw.len >= COMPRESS_MIN_BYTES)
	{
		sz brotli_len = 0;
		char* ptr = compress_the_bytes_with_brotli(raw.ptr, raw.len, &brotli_len);
		if (ptr != null) brotli = (String)ptr[:brotli_len];
	}

	return mem::new(CacheEntry, {
		.key    = owned_key,
		.raw    = owned_raw,
		.brotli = brotli,
	});
}

/* Frees the owned key and raw copies and the brotli copy, then the entry.
   The one disposer of CacheEntry in the whole codebase. Accepts null. (The
   C-law doors are free functions taking the engine or entry pointer, because
   the C doors accept nullptr and a C3 `&self` receiver traps on null before
   the guard runs.) */
fn void dispose_the_cache_entry(CacheEntry* cache_entry)
{
	if (cache_entry == null) return;
	cache_entry.key.free(mem);
	cache_entry.raw.free(mem);
	cache_entry.brotli.free(mem);
	mem::free(cache_entry);
}

fn CachedBody* CacheEntry.view(&self)
{
	return mem::tnew(CachedBody, {
		.raw    = self.raw,
		.brotli = self.brotli,
	});
}

fn void InFlight.release(&self)
{
	self.waiters--;
	if (self.waiters == 0)
	{
		self.cond.destroy();
		mem::free(self);
	}
}

// -- Engine Lifecycle ---------------------------------------------------------

fn CacheEngine* create_the_cache_engine(sz max_entries, long ttl_sec)
{
	if (max_entries == 0 || ttl_sec < 1) return null;

	CacheEngine* c = mem::new(CacheEngine, {
		.max_entries = max_entries,
		.ttl_sec     = ttl_sec,
	});
	if (catch c.tomb_lock.init())
	{
		mem::free(c);
		return null;
	}
	c.tombs.init(mem);
	if (c.map.init(mem) == null)
	{
		c.tombs.free();
		c.tomb_lock.destroy();
		mem::free(c);
		return null;
	}
	return c;
}

/* Disposes the engine and every entry and in-flight record it still holds,
   tombstones included (their grace voids at dispose). Accepts null. Call it
   only when no worker is inside getOrFillTheCache and no request is still
   sending a borrowed view — the server disposes after its workers join. */
fn void dispose_the_cache_engine(CacheEngine* cache_engine)
{
	if (cache_engine == null) return;

	cache_engine.map.lock_all();
	foreach (&s : cache_engine.map.shards)
	{
		foreach (it : s.table.iter())
		{
			if (it.value.entry != null) dispose_the_cache_entry(it.value.entry);
			if (it.value.flight != null)
			{
				it.value.flight.cond.destroy();
				mem::free(it.value.flight);
			}
		}
	}
	cache_engine.map.unlock_all();
	cache_engine.map.free();

	cache_engine.tomb_lock.lock();
	foreach (e : cache_engine.tombs) dispose_the_cache_entry(e);
	cache_engine.tombs.free();
	cache_engine.tomb_lock.unlock();
	cache_engine.tomb_lock.destroy();

	mem::free(cache_engine);
}

// -- Internal Operations ------------------------------------------------------

fn void CacheEngine.retire(&self, CacheEntry* e)
{
	long now   = now_sec();
	e.retire_at = now + TOMBSTONE_GRACE_SEC;

	self.tomb_lock.lock();
	defer self.tomb_lock.unlock();

	self.tombs.push(e);
	if (now < self.next_sweep_sec) return;

	self.next_sweep_sec = now + 1;
	for (sz i = self.tombs.len(); i > 0; i--)
	{
		CacheEntry* t = self.tombs[i - 1];
		if (now >= t.retire_at)
		{
			dispose_the_cache_entry(t);
			self.tombs.remove_at(i - 1);
		}
	}
}

fn void CacheEngine.detach_entry(&self, CacheShard* s, CacheEntry* e)
{
	if (try slot = s.table.get(e.key))
	{
		slot.entry = null;
		if (slot.flight != null)
		{
			s.table.set(slot.flight.key, slot);
		}
			else
			{
				(void)s.table.remove(e.key);
			}
		}
		self.count.sub(1, RELAXED);
		self.retire(e);
	}

	fn CacheEntry* CacheEngine.lookup_fresh(&self, CacheShard* s, String key, long now)
	{
		if (try slot = s.table.get(key))
		{
			CacheEntry* e = slot.entry;
			if (e == null) return null;
			if (now < e.expires_at) return e;

			self.detach_entry(s, e);
		}
		return null;
	}

fn void CacheEngine.evict_one(&self)
{
	sz total = self.count.load(RELAXED);
	if (total == 0) return;

	sz start            = self.sweep_cursor % total;
	sz seen             = 0;
	sz last_idx          = 0;
	long now            = now_sec();
	CacheEntry* victim  = null;
	CacheShard* victim_s = null;

	for (int pass = 0; pass < 2 && seen < SWEEP_WINDOW; pass++)
	{
		sz idx = 0;
		foreach (&s : self.map.shards)
		{
			foreach (it : s.table.iter())
			{
				CacheEntry* e = it.value.entry;
				if (e == null) continue;

				bool in_win = pass == 0 ? (idx >= start) : (idx < start);
				if (in_win)
				{
					last_idx = idx;
					if (now >= e.expires_at)
					{
						self.sweep_cursor = (last_idx + 1) % total;
						self.detach_entry(s, e);
						return;
					}
					if (victim == null || e.expires_at < victim.expires_at)
					{
						victim  = e;
						victim_s = s;
					}
					if (++seen >= SWEEP_WINDOW) break;
				}
				idx++;
			}
			if (seen >= SWEEP_WINDOW) break;
		}
	}

	self.sweep_cursor = (last_idx + 1) % total;
	if (victim != null) self.detach_entry(victim_s, victim);
}

fn void CacheEngine.put_entry(&self, CacheShard* s, CacheEntry* e)
{
	e.expires_at = now_sec() + self.ttl_sec;
	Slot slot;
	if (try prev = s.table.get(e.key))
	{
		slot = prev;
		if (slot.entry != null)
		{
			self.retire(slot.entry);
		}
		else
		{
			self.count.add(1, RELAXED);
		}
	}
	else
	{
		self.count.add(1, RELAXED);
	}
	slot.entry = e;
	s.table.set(e.key, slot);
}

// -- Public API ---------------------------------------------------------------
// (The C-law doors are free functions taking the engine pointer: the C doors
// accept nullptr and a C3 `&self` receiver traps on null before the guard
// runs, so the method form cannot carry that contract.)

/*
 * The single-flight get-or-fill. Gives back the fresh cached value as a
 * borrowed view (a hit), or runs exactly one fill for the key (a miss: this
 * caller fills, concurrent callers wait and share the result), or null when
 * the fill failed or the arguments are impossible. On a miss the raw slice is
 * the fill's own pool String; on a hit the slices are engine memory kept
 * readable by the tombstone grace. Either way the view is good through the
 * request's send; the struct dies with the request pool.
 */
fn CachedBody* get_or_fill_the_cache(CacheEngine* cache_engine, String key_text, FillFn fill_function, void* fill_context)
{
	if (cache_engine == null || key_text.len == 0 || fill_function == null) return null;

	CacheShard* s = cache_engine.map.shard(key_text);
	long now      = now_sec();

	s.mutex.lock();

	// 1. Fast path: cache hit
	if (CacheEntry* hit = cache_engine.lookup_fresh(s, key_text, now))
	{
		CachedBody* v = hit.view();
		s.mutex.unlock();
		return v;
	}

	// 2. Single-flight: wait on existing fill
		if (try slot = s.table.get(key_text) && slot.flight != null)
		{
			InFlight* f = slot.flight;
			f.waiters++;
			bool wait_ok = true;
			while (!f.done)
			{
				if (catch f.cond.wait(&s.mutex))
				{
					wait_ok = false;
					break;
				}
			}

			CachedBody* v = null;
			if (wait_ok && f.ok)
			{
				if (CacheEntry* hit = cache_engine.lookup_fresh(s, key_text, now_sec())) v = hit.view();
			}
			f.release();
			s.mutex.unlock();
			return v;
		}

		// 3. Leader: register in-flight and fill outside lock
		InFlight* f = mem::new(InFlight, {
			.key     = key_text,
			.waiters = 1,
		});
		if (catch f.cond.init())
		{
			mem::free(f);
			s.mutex.unlock();
			return null;
		}

	Slot slot;
	if (try prev = s.table.get(key_text)) slot = prev;
	slot.flight = f;
	s.table.set(slot.entry != null ? slot.entry.key : f.key, slot);
	s.mutex.unlock();

	String raw        = fill_function(fill_context);
	CacheEntry* entry = create_the_cache_entry(key_text, raw);
	CachedBody* view  = entry != null ? entry.view() : null;

	if (entry != null)
	{
		if (cache_engine.count.load(RELAXED) < cache_engine.max_entries)
		{
			s.mutex.lock();
			cache_engine.put_entry(s, entry);
			s.mutex.unlock();
		}
		else
		{
			cache_engine.map.lock_all();
			while (cache_engine.count.load(RELAXED) >= cache_engine.max_entries) cache_engine.evict_one();
			cache_engine.put_entry(s, entry);
			cache_engine.map.unlock_all();
		}
	}

	s.mutex.lock();
	f.done = true;
	f.ok   = entry != null;
	if (try cur = s.table.get(key_text))
	{
		cur.flight = null;
		if (cur.entry != null)
		{
			s.table.set(cur.entry.key, cur);
		}
			else
			{
				(void)s.table.remove(key_text);
			}
		}
		(void)f.cond.broadcast();
		f.release();
		s.mutex.unlock();

	return view;
}

/* Drops one entry so the next read refills it. Write paths call this AFTER
   the store's own commit. Accepts a null engine or an empty key. */
fn void forget_the_cache_key(CacheEngine* cache_engine, String key_text)
{
	if (cache_engine == null || key_text.len == 0) return;

	CacheShard* s = cache_engine.map.shard(key_text);
	s.mutex.lock();
	defer s.mutex.unlock();

	if (try slot = s.table.get(key_text) && slot.entry != null)
	{
		cache_engine.detach_entry(s, slot.entry);
	}
}

/* Drops every entry so the next read of any key refills it — the whole-cache
   flush a write path answers after any committed change the entries were
   rendered from. The engine, its capacity, and its time to live survive;
   only the entries go. A fill that is already running may store its finished
   entry after the flush, which is fresh data by definition. Accepts null. */
fn void flush_the_whole_cache(CacheEngine* cache_engine)
{
	if (cache_engine == null) return;

	cache_engine.map.lock_all();
	defer cache_engine.map.unlock_all();

	foreach (&s : cache_engine.map.shards)
	{
		foreach (it : s.table.iter())
		{
			if (it.value.entry != null) cache_engine.retire(it.value.entry);
		}
		s.table.clear();
	}
	cache_engine.count.store(0, RELAXED);
}

/* Answers how many live (non-tombstoned) entries the engine holds; zero for
   a null engine (the cache-off boot). Metrics and health endpoints read it. */
fn long count_the_live_cache_entries(CacheEngine* cache_engine)
{
	return cache_engine == null ? 0 : (long)cache_engine.count.load(RELAXED);
}
