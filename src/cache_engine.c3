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
	long expiresAt;
	long retireAt;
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
	sz maxEntries;
	long ttlSec;
	Atomic{sz} count;
	sz sweepCursor;
	CacheMap map;
	Mutex tombLock;
	List{CacheEntry*} tombs;
	long nextSweepSec;
}

// -- Helpers ------------------------------------------------------------------

fn long nowSec() @inline => ((long)time::now()) / (long)time::SEC;

fn String createTheCacheKey(String[] parts) => string::tjoin(parts, "|");

fn CacheEntry* createTheCacheEntry(String key, String raw)
{
	if (raw.len == 0) return null;

	/* The entry owns its copies (the C twin's contract): the caller's key and
	   the fill's body are usually request-pool memory that dies at the
	   response send, while the entry lives for the TTL — the borrow ruling's
	   own exception (the source's lifetime is genuinely shorter). */
	String ownedKey = key.copy(mem);
	String ownedRaw = raw.copy(mem);

	String brotli;
	if (raw.len >= COMPRESS_MIN_BYTES)
	{
		sz brotliLen = 0;
		char* ptr = compressTheBytesWithBrotli(raw.ptr, raw.len, &brotliLen);
		if (ptr != null) brotli = (String)ptr[:brotliLen];
	}

	return mem::new(CacheEntry, {
		.key    = ownedKey,
		.raw    = ownedRaw,
		.brotli = brotli,
	});
}

/* Frees the owned key and raw copies and the brotli copy, then the entry.
   The one disposer of CacheEntry in the whole codebase. Accepts null. (The
   C-law doors are free functions taking the engine or entry pointer, because
   the C doors accept nullptr and a C3 `&self` receiver traps on null before
   the guard runs.) */
fn void disposeTheCacheEntry(CacheEntry* cacheEntry)
{
	if (cacheEntry == null) return;
	cacheEntry.key.free(mem);
	cacheEntry.raw.free(mem);
	cacheEntry.brotli.free(mem);
	mem::free(cacheEntry);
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

fn CacheEngine* createTheCacheEngine(sz maxEntries, long ttlSec)
{
	if (maxEntries == 0 || ttlSec < 1) return null;

	CacheEngine* c = mem::new(CacheEngine, {
		.maxEntries = maxEntries,
		.ttlSec     = ttlSec,
	});
	c.tombLock.init()!!;
	c.tombs.init(mem);
	c.map.init(mem);
	return c;
}

/* Disposes the engine and every entry and in-flight record it still holds,
   tombstones included (their grace voids at dispose). Accepts null. Call it
   only when no worker is inside getOrFillTheCache and no request is still
   sending a borrowed view — the server disposes after its workers join. */
fn void disposeTheCacheEngine(CacheEngine* cacheEngine)
{
	if (cacheEngine == null) return;

	cacheEngine.map.lockAll();
	foreach (&s : cacheEngine.map.shards)
	{
		foreach (it : s.table.iter())
		{
			if (it.value.entry != null) disposeTheCacheEntry(it.value.entry);
			if (it.value.flight != null)
			{
				it.value.flight.cond.destroy();
				mem::free(it.value.flight);
			}
		}
	}
	cacheEngine.map.unlockAll();
	cacheEngine.map.free();

	cacheEngine.tombLock.lock();
	foreach (e : cacheEngine.tombs) disposeTheCacheEntry(e);
	cacheEngine.tombs.free();
	cacheEngine.tombLock.unlock();
	cacheEngine.tombLock.destroy();

	mem::free(cacheEngine);
}

// -- Internal Operations ------------------------------------------------------

fn void CacheEngine.retire(&self, CacheEntry* e)
{
	long now   = nowSec();
	e.retireAt = now + TOMBSTONE_GRACE_SEC;

	self.tombLock.lock();
	defer self.tombLock.unlock();

	self.tombs.push(e);
	if (now < self.nextSweepSec) return;

	self.nextSweepSec = now + 1;
	for (sz i = self.tombs.len(); i > 0; i--)
	{
		CacheEntry* t = self.tombs[i - 1];
		if (now >= t.retireAt)
		{
			disposeTheCacheEntry(t);
			self.tombs.remove_at(i - 1);
		}
	}
}

fn void CacheEngine.detachEntry(&self, CacheShard* s, CacheEntry* e)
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
			s.table.remove(e.key)!!;
		}
	}
	self.count.sub(1, RELAXED);
	self.retire(e);
}

fn CacheEntry* CacheEngine.lookupFresh(&self, CacheShard* s, String key, long now)
{
	Slot? slot = s.table.get(key);
	if (@catch(slot) || slot!!.entry == null) return null;

	CacheEntry* e = slot!!.entry;
	if (now < e.expiresAt) return e;

	self.detachEntry(s, e);
	return null;
}

fn void CacheEngine.evictOne(&self)
{
	sz total = self.count.load(RELAXED);
	if (total == 0) return;

	sz start            = self.sweepCursor % total;
	sz seen             = 0;
	sz lastIdx          = 0;
	long now            = nowSec();
	CacheEntry* victim  = null;
	CacheShard* victimS = null;

	for (int pass = 0; pass < 2 && seen < SWEEP_WINDOW; pass++)
	{
		sz idx = 0;
		foreach (&s : self.map.shards)
		{
			foreach (it : s.table.iter())
			{
				CacheEntry* e = it.value.entry;
				if (e == null) continue;

				bool inWin = pass == 0 ? (idx >= start) : (idx < start);
				if (inWin)
				{
					lastIdx = idx;
					if (now >= e.expiresAt)
					{
						self.sweepCursor = (lastIdx + 1) % total;
						self.detachEntry(s, e);
						return;
					}
					if (victim == null || e.expiresAt < victim.expiresAt)
					{
						victim  = e;
						victimS = s;
					}
					if (++seen >= SWEEP_WINDOW) break;
				}
				idx++;
			}
			if (seen >= SWEEP_WINDOW) break;
		}
	}

	self.sweepCursor = (lastIdx + 1) % total;
	if (victim != null) self.detachEntry(victimS, victim);
}

fn void CacheEngine.putEntry(&self, CacheShard* s, CacheEntry* e)
{
	e.expiresAt = nowSec() + self.ttlSec;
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
fn CachedBody* getOrFillTheCache(CacheEngine* cacheEngine, String keyText, FillFn fillFunction, void* fillContext)
{
	if (cacheEngine == null || keyText.len == 0 || fillFunction == null) return null;

	CacheShard* s = cacheEngine.map.shard(keyText);
	long now      = nowSec();

	s.mutex.lock();

	// 1. Fast path: cache hit
	if (CacheEntry* hit = cacheEngine.lookupFresh(s, keyText, now))
	{
		CachedBody* v = hit.view();
		s.mutex.unlock();
		return v;
	}

	// 2. Single-flight: wait on existing fill
	if (try slot = s.table.get(keyText) && slot.flight != null)
	{
		InFlight* f = slot.flight;
		f.waiters++;
		while (!f.done) f.cond.wait(&s.mutex)!!;

		CachedBody* v = null;
		if (f.ok)
		{
			if (CacheEntry* hit = cacheEngine.lookupFresh(s, keyText, nowSec())) v = hit.view();
		}
		f.release();
		s.mutex.unlock();
		return v;
	}

	// 3. Leader: register in-flight and fill outside lock
	InFlight* f = mem::new(InFlight, {
		.key     = keyText,
		.waiters = 1,
	});
	f.cond.init()!!;

	Slot slot;
	if (try prev = s.table.get(keyText)) slot = prev;
	slot.flight = f;
	s.table.set(slot.entry != null ? slot.entry.key : f.key, slot);
	s.mutex.unlock();

	String raw        = fillFunction(fillContext);
	CacheEntry* entry = createTheCacheEntry(keyText, raw);
	CachedBody* view  = entry != null ? entry.view() : null;

	if (entry != null)
	{
		if (cacheEngine.count.load(RELAXED) < cacheEngine.maxEntries)
		{
			s.mutex.lock();
			cacheEngine.putEntry(s, entry);
			s.mutex.unlock();
		}
		else
		{
			cacheEngine.map.lockAll();
			while (cacheEngine.count.load(RELAXED) >= cacheEngine.maxEntries) cacheEngine.evictOne();
			cacheEngine.putEntry(s, entry);
			cacheEngine.map.unlockAll();
		}
	}

	s.mutex.lock();
	f.done = true;
	f.ok   = entry != null;
	if (try cur = s.table.get(keyText))
	{
		cur.flight = null;
		if (cur.entry != null)
		{
			s.table.set(cur.entry.key, cur);
		}
		else
		{
			s.table.remove(keyText)!!;
		}
	}
	f.cond.broadcast()!!;
	f.release();
	s.mutex.unlock();

	return view;
}

/* Drops one entry so the next read refills it. Write paths call this AFTER
   the store's own commit. Accepts a null engine or an empty key. */
fn void forgetTheCacheKey(CacheEngine* cacheEngine, String keyText)
{
	if (cacheEngine == null || keyText.len == 0) return;

	CacheShard* s = cacheEngine.map.shard(keyText);
	s.mutex.lock();
	defer s.mutex.unlock();

	if (try slot = s.table.get(keyText) && slot.entry != null)
	{
		cacheEngine.detachEntry(s, slot.entry);
	}
}

/* Drops every entry so the next read of any key refills it — the whole-cache
   flush a write path answers after any committed change the entries were
   rendered from. The engine, its capacity, and its time to live survive;
   only the entries go. A fill that is already running may store its finished
   entry after the flush, which is fresh data by definition. Accepts null. */
fn void flushTheWholeCache(CacheEngine* cacheEngine)
{
	if (cacheEngine == null) return;

	cacheEngine.map.lockAll();
	defer cacheEngine.map.unlockAll();

	foreach (&s : cacheEngine.map.shards)
	{
		foreach (it : s.table.iter())
		{
			if (it.value.entry != null) cacheEngine.retire(it.value.entry);
		}
		s.table.clear();
	}
	cacheEngine.count.store(0, RELAXED);
}

/* Answers how many live (non-tombstoned) entries the engine holds; zero for
   a null engine (the cache-off boot). Metrics and health endpoints read it. */
fn long countTheLiveCacheEntries(CacheEngine* cacheEngine)
{
	return cacheEngine == null ? 0 : (long)cacheEngine.count.load(RELAXED);
}
