// moka::collections::dashmap — the ONE sharded concurrent map.
//
// The cache engine rides one DashMap{String, Slot, 16}: SHARD_COUNT shards,
// each a std map::HashMap{Key, Value} behind its own Mutex. Sharding by key hash
// spreads contention; lockAll/unlockAll serve the whole-table walks (dispose,
// flush, the bounded sweep) that must exclude every per-shard mutator. The
// per-shard doors stay on the Shard itself (mutex + table) so callers keep
// one lock across a get-then-set critical section — the moka-style
// single-flight discipline the C twin pinned (hit check + in-flight check
// share one shard critical section; fills never under the lock).
//
// C#-lens: foreach everywhere; the std HashMap answers get/set/remove/clear;
// this module adds ONLY the sharding and the bulk locks.
//
// Layout note: this library ships one flat module, `moka` — engine,
// compression and this map all live in it, so the engine reaches the map
// without an import. The doc name above just tells where it came from.

module moka;

import std::thread;
import std::collections::map;

// One shard: its own lock and its own table — the unit of contention.
struct Shard <Key, Value>
{
	Mutex mutex;
	map::HashMap{Key, Value} table;
}

// The sharded map. Shards are an inline fixed array (SHARD_COUNT is a
// compile-time generic), so creation only initializes each shard.
struct DashMap <Key, Value, SHARD_COUNT>
{
	Shard{Key, Value}[SHARD_COUNT] shards;
	Allocator allocator;
}

fn DashMap* DashMap.init(&self, Allocator allocator)
{
	self.allocator = allocator;
	foreach (i, &shard : self.shards)
	{
		if (catch shard.mutex.init())
		{
			for (sz j = 0; j < i; j++)
			{
				self.shards[j].table.free();
				self.shards[j].mutex.destroy();
			}
			return null;
		}
		shard.table.init(allocator);
	}
	return self;
}

fn void DashMap.free(&self)
{
	foreach (&shard : self.shards)
	{
		shard.table.free();
		shard.mutex.destroy();
	}
}

// The shard a key lives in — hash-modulo, the C twin's g_str_hash % 16 shape.
fn Shard{Key, Value}* DashMap.shard(&self, Key key)
{
	return &self.shards[(sz)(key.hash() % SHARD_COUNT)];
}

// The whole-table walkers' gate: exclude every per-shard mutator at once.
fn void DashMap.lock_all(&self)
{
	foreach (&shard : self.shards)
	{
		shard.mutex.lock();
	}
}

fn void DashMap.unlock_all(&self)
{
	foreach (&shard : self.shards)
	{
		shard.mutex.unlock();
	}
}
