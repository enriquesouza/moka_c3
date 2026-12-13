module moka;

import std::collections::list;
import std::atomic;
import std::thread;
import std::time;
import std::time::clock;
import std::core::mem;
import std::core::mem::alloc;

const sz COMPRESS_MIN_BYTES    = 1024;
const int SHARD_COUNT          = 128;
const sz SWEEP_WINDOW          = 64;
const Duration TOMBSTONE_GRACE = 5 * time::SEC;
const long MAX_TTL_SECONDS     = long::max / 1_000_000_000;

struct CachedBody
{
	String raw;
	String brotli;
	CacheEntry* entry;
}

alias FillFn = fn String(void* ctx);

struct CacheEntry
{
	String key;
	String raw;
	String brotli;
	Clock expires_at;
	Clock retire_at;
	CacheEngine* owner;
	Atomic{sz} readers;
	bool tomb_listed;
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
	Duration ttl;
	sz max_bytes;
	Atomic{sz} count;
	Atomic{sz} byte_count;
	Atomic{long} generation;
	sz sweep_cursor;
	CacheMap map;
	Mutex tomb_lock;
	List{CacheEntry*} tombs;
	Clock next_sweep_at;
}

fn String create_the_cache_key(String[] parts) => string::tjoin(parts, "|");

excuse EMPTY_CACHE_BODY;

fn CacheEntry*? create_the_cache_entry(String key, String raw)
{
	if (raw.len == 0)
	{
		return EMPTY_CACHE_BODY~;
	}

	String owned_key = key.copy(mem);
	String owned_raw = raw.copy(mem);

	String brotli;
	if (raw.len >= COMPRESS_MIN_BYTES)
	{
		if (try compressed = compress_the_bytes_with_brotli(mem, (char[])raw))
		{
			brotli = (String)compressed;
		}
	}

	return mem::new(CacheEntry, {
		.key    = owned_key,
		.raw    = owned_raw,
		.brotli = brotli,
	});
}

fn void dispose_the_cache_entry(CacheEntry* cache_entry)
{
	if (cache_entry == null)
	{
		return;
	}
	cache_entry.key.free(mem);
	cache_entry.raw.free(mem);
	cache_entry.brotli.free(mem);
	mem::free(cache_entry);
}

fn sz CacheEntry.buffer_byte_count(&self) @inline => self.raw.len + self.brotli.len;

fn CachedBody* CacheEntry.acquire_the_view(&self, Allocator allocator)
{
	self.readers.add(1, RELAXED);
	return alloc::new(allocator, CachedBody, {
		.raw    = self.raw,
		.brotli = self.brotli,
		.entry  = self,
	});
}

fn void release_the_cache_body(CachedBody* body)
{
	if (body == null)
	{
		return;
	}
	CacheEntry* owned_entry = body.entry;
	if (owned_entry == null)
	{
		return;
	}
	body.entry = null;

	CacheEngine* owner = owned_entry.owner;
	if (owner == null)
	{
		sz current = owned_entry.readers.load(ACQUIRE);
		while (current > 0)
		{
			if (owned_entry.readers.compare_exchange(&current, current - 1, ACQUIRE_RELEASE, ACQUIRE))
			{
				return;
			}
		}
		return;
	}

	sz current = owned_entry.readers.load(ACQUIRE);
	while (current > 1)
	{
		if (owned_entry.readers.compare_exchange(&current, current - 1, ACQUIRE_RELEASE, ACQUIRE))
		{
			return;
		}
	}
	if (current <= 0)
	{
		return;
	}

	owner.tomb_lock.lock();
	defer owner.tomb_lock.unlock();

	current = owned_entry.readers.load(ACQUIRE);
	if (current <= 0)
	{
		return;
	}
	sz previous_reader_count = owned_entry.readers.sub(1, ACQUIRE_RELEASE);
	if (previous_reader_count != 1 || !owned_entry.tomb_listed)
	{
		return;
	}
	owner.tombs.remove_last_item(owned_entry);
	owned_entry.tomb_listed = false;
	dispose_the_cache_entry(owned_entry);
}

fn Clock add_duration_saturating(Clock base, Duration span) @private
{
	NanoDuration nano = span.to_nano();
	if (nano <= time::NANO_DURATION_ZERO)
	{
		return base;
	}
	ulong delta = (ulong)nano;
	if ((ulong)base > ulong::max - delta)
	{
		return (Clock)ulong::max;
	}
	return (Clock)((ulong)base + delta);
}

fn void InFlight.release(&self)
{
	self.waiters--;
	if (self.waiters == 0)
	{
		self.key.free(mem);
		self.cond.destroy();
		mem::free(self);
	}
}

fn CacheEngine*? create_the_cache_engine_with_limits(sz max_entries, Duration ttl, sz max_bytes) @private
{
	CacheEngine* c = mem::new(CacheEngine, {
		.max_entries = max_entries,
		.ttl         = ttl,
		.max_bytes   = max_bytes,
	});
	if (catch err = c.tomb_lock.init())
	{
		mem::free(c);
		return err~;
	}
	c.tombs.init(mem);
	if (catch err = c.map.init(mem))
	{
		c.tombs.free();
		c.tomb_lock.destroy();
		mem::free(c);
		return err~;
	}
	return c;
}

fn CacheEngine* create_the_cache_engine(sz max_entries, long ttl_sec)
{
	if (max_entries <= 0 || ttl_sec < 1 || ttl_sec > MAX_TTL_SECONDS)
	{
		return null;
	}
	CacheEngine*? engine = create_the_cache_engine_with_limits(max_entries, time::sec(ttl_sec), 0);
	if (catch engine)
	{
		return null;
	}
	return engine;
}

fn CacheEngine* create_the_cache_engine_with_byte_budget(sz maximum_entry_count, long ttl_seconds, sz maximum_byte_count)
{
	if (maximum_entry_count <= 0 || ttl_seconds < 1 || ttl_seconds > MAX_TTL_SECONDS || maximum_byte_count <= 0)
	{
		return null;
	}
	CacheEngine*? engine = create_the_cache_engine_with_limits(maximum_entry_count, time::sec(ttl_seconds), maximum_byte_count);
	if (catch engine)
	{
		return null;
	}
	return engine;
}

fn void dispose_the_cache_engine(CacheEngine* cache_engine)
{
	if (cache_engine == null)
	{
		return;
	}

	cache_engine.map.lock_all();
	foreach (&s : cache_engine.map.shards)
	{
		foreach (it : s.table.iter())
		{
			if (it.value.entry != null)
			{
				dispose_the_cache_entry(it.value.entry);
			}
			if (it.value.flight != null)
			{
				it.value.flight.key.free(mem);
				it.value.flight.cond.destroy();
				mem::free(it.value.flight);
			}
		}
	}
	cache_engine.map.unlock_all();
	cache_engine.map.free();

	cache_engine.tomb_lock.lock();
	foreach (e : cache_engine.tombs)
	{
		dispose_the_cache_entry(e);
	}
	cache_engine.tombs.free();
	cache_engine.tomb_lock.unlock();
	cache_engine.tomb_lock.destroy();

	mem::free(cache_engine);
}

fn void CacheEngine.retire(&self, CacheEntry* e)
{
	Clock now   = clock::now();
	e.retire_at = add_duration_saturating(now, TOMBSTONE_GRACE);

	self.tomb_lock.lock();
	defer self.tomb_lock.unlock();

	e.tomb_listed = true;
	self.tombs.push(e);
	if (now < self.next_sweep_at)
	{
		return;
	}

	self.next_sweep_at = add_duration_saturating(now, time::sec(1));
	foreach_r (i, t : self.tombs)
	{
		if (now >= t.retire_at && t.readers.load(ACQUIRE) == 0)
		{
			t.tomb_listed = false;
			dispose_the_cache_entry(t);
			self.tombs.remove_at(i);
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
		self.count.sub(1, RELAXED);
		self.byte_count.sub(e.buffer_byte_count(), RELAXED);
		self.retire(e);
	}
}

fn CacheEntry* CacheEngine.lookup_fresh(&self, CacheShard* s, String key, Clock now)
{
	if (try slot = s.table.get(key))
	{
		CacheEntry* e = slot.entry;
		if (e == null)
		{
			return null;
		}
		if (now < e.expires_at)
		{
			return e;
		}

		self.detach_entry(s, e);
	}
	return null;
}

fn void CacheEngine.evict_one(&self)
{
	sz total = self.count.load(RELAXED);
	if (total <= 0)
	{
		return;
	}

	sz start            = self.sweep_cursor % total;
	if (start < 0)
	{
		start += total;
	}
	sz seen             = 0;
	sz last_idx          = 0;
	Clock now           = clock::now();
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
				if (e == null)
				{
					continue;
				}

				bool in_win;
				if (pass == 0)
				{
					in_win = idx >= start;
				}
				else
				{
					in_win = idx < start;
				}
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
					if (++seen >= SWEEP_WINDOW)
					{
						break;
					}
				}
				idx++;
			}
			if (seen >= SWEEP_WINDOW)
			{
				break;
			}
		}
	}

	self.sweep_cursor = (last_idx + 1) % total;
	if (victim != null)
	{
		self.detach_entry(victim_s, victim);
	}
}

fn bool CacheEngine.exceeds_the_byte_budget(&self, CacheEntry* e)
{
	if (self.max_bytes <= 0)
	{
		return false;
	}
	if (e.raw.len < 0 || e.brotli.len < 0)
	{
		return true;
	}
	if (e.raw.len > self.max_bytes)
	{
		return true;
	}
	return e.brotli.len > self.max_bytes - e.raw.len;
}

fn bool CacheEngine.needs_the_eviction_for(&self, CacheEntry* e)
{
	if (self.count.load(RELAXED) >= self.max_entries)
	{
		return true;
	}
	if (self.max_bytes <= 0)
	{
		return false;
	}
	if (self.exceeds_the_byte_budget(e))
	{
		return true;
	}
	sz entry_bytes = e.raw.len + e.brotli.len;
	return self.byte_count.load(RELAXED) > self.max_bytes - entry_bytes;
}

fn void CacheEngine.put_entry(&self, CacheShard* s, CacheEntry* e)
{
	e.expires_at = add_duration_saturating(clock::now(), self.ttl);
	Slot slot = {};
	if (try prev = s.table.get(e.key))
	{
		slot = prev;
		if (slot.entry != null)
		{
			self.byte_count.sub(slot.entry.buffer_byte_count(), RELAXED);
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
	self.byte_count.add(e.buffer_byte_count(), RELAXED);
	slot.entry = e;
	s.table.set(e.key, slot);
}

fn CachedBody* get_or_fill_the_cache(CacheEngine* cache_engine, String key_text, FillFn fill_function, void* fill_context)
{
	if (cache_engine == null || key_text.len == 0 || fill_function == null)
	{
		return null;
	}

	CacheShard* s = cache_engine.map.shard(key_text);
	Clock now     = clock::now();

	InFlight* f = null;
	long fill_generation = 0;

	s.mutex.@in_lock()
	{
		if (CacheEntry* hit = cache_engine.lookup_fresh(s, key_text, now))
		{
			return hit.acquire_the_view(tmem);
		}

		if (try slot = s.table.get(key_text) && slot.flight != null)
		{
			f = slot.flight;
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
				if (CacheEntry* hit = cache_engine.lookup_fresh(s, key_text, clock::now()))
				{
					v = hit.acquire_the_view(tmem);
				}
			}
			f.release();
			return v;
		}

		f = mem::new(InFlight, {
			.key     = key_text.copy(mem),
			.waiters = 1,
		});
		if (catch f.cond.init())
		{
			f.key.free(mem);
			mem::free(f);
			return null;
		}

		Slot slot = {};
		if (try prev = s.table.get(f.key))
		{
			slot = prev;
		}
		String slot_key = f.key;
		if (slot.entry != null)
		{
			slot_key = slot.entry.key;
		}
		slot.flight = f;
		s.table.set(slot_key, slot);
		fill_generation = cache_engine.generation.load(RELAXED);
	};

	String raw = fill_function(fill_context);
	CachedBody* view = null;
	bool entry_created = false;

	if (try entry = create_the_cache_entry(key_text, raw))
	{
		entry_created = true;
		entry.owner = cache_engine;
		s.mutex.@in_lock()
		{
			view = entry.acquire_the_view(tmem);
		};

		if (cache_engine.exceeds_the_byte_budget(entry))
		{
			cache_engine.retire(entry);
		}
		else
		{
			cache_engine.map.lock_all();
			if (cache_engine.generation.load(RELAXED) != fill_generation)
			{
				cache_engine.retire(entry);
			}
			else
			{
				while (cache_engine.needs_the_eviction_for(entry))
				{
					sz before = cache_engine.count.load(RELAXED);
					cache_engine.evict_one();
					if (cache_engine.count.load(RELAXED) >= before)
					{
						break;
					}
				}
				cache_engine.put_entry(s, entry);
			}
			cache_engine.map.unlock_all();
		}
	}

	s.mutex.@in_lock()
	{
		f.done = true;
		f.ok   = entry_created;
		if (try cur = s.table.get(f.key) && cur.flight == f)
		{
			cur.flight = null;
			if (cur.entry != null)
			{
				s.table.set(cur.entry.key, cur);
			}
			else
			{
				(void)s.table.remove(f.key);
			}
		}
		(void)f.cond.broadcast();
		f.release();
	};

	return view;
}

fn void forget_the_cache_key(CacheEngine* cache_engine, String key_text)
{
	if (cache_engine == null || key_text.len == 0)
	{
		return;
	}

	CacheShard* s = cache_engine.map.shard(key_text);
	s.mutex.lock();
	defer s.mutex.unlock();

	cache_engine.generation.add(1, RELAXED);
	if (try slot = s.table.get(key_text) && slot.entry != null)
	{
		cache_engine.detach_entry(s, slot.entry);
	}
}

fn void flush_the_whole_cache(CacheEngine* cache_engine)
{
	if (cache_engine == null)
	{
		return;
	}

	cache_engine.map.lock_all();
	defer cache_engine.map.unlock_all();

	cache_engine.generation.add(1, RELAXED);
	foreach (&s : cache_engine.map.shards)
	{
		foreach (it : s.table.iter())
		{
			if (it.value.entry != null)
			{
				cache_engine.retire(it.value.entry);
			}
		}
		s.table.clear();
	}
	cache_engine.count.store(0, RELAXED);
	cache_engine.byte_count.store(0, RELAXED);
}

fn long count_the_live_cache_entries(CacheEngine* cache_engine)
{
	if (cache_engine == null)
	{
		return 0;
	}
	return (long)cache_engine.count.load(RELAXED);
}
