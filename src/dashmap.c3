module moka;

import std::thread;
import std::collections::map;

struct Shard <Key, Value>
{
	Mutex mutex;
	map::HashMap{Key, Value} table;
}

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

fn Shard{Key, Value}* DashMap.shard(&self, Key key)
{
	return &self.shards[(sz)(key.hash() % SHARD_COUNT)];
}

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
