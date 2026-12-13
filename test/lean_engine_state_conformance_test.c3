module moka;

import std::core;
import std::core::mem;
import std::core::mem::alloc;
import std::time;
import std::time::clock;
import std::atomic;
import std::thread;

struct LeanStateLookupVec
{
    bool has_target;
    bool has_extra;
    ulong now_ticks;
    ulong expires_at_ticks;
    sz target_bytes;
    sz extra_bytes;
    bool expected_found;
    sz expected_count;
    sz expected_byte_count;
    sz expected_tombs;
}

const LeanStateLookupVec[12] LEAN_STATE_LOOKUP_VECTORS = {
    { false, false, 1000UL, 0UL, 0L, 0L, false, 0L, 0L, 0L },
    { false, true, 1000UL, 0UL, 0L, 120L, false, 1L, 120L, 0L },
    { true, false, 999UL, 1000UL, 80L, 0L, true, 1L, 80L, 0L },
    { true, true, 999UL, 1000UL, 80L, 120L, true, 2L, 200L, 0L },
    { true, false, 1000UL, 1000UL, 80L, 0L, false, 0L, 0L, 1L },
    { true, true, 1000UL, 1000UL, 80L, 120L, false, 1L, 120L, 1L },
    { true, false, 1001UL, 1000UL, 80L, 0L, false, 0L, 0L, 1L },
    { true, true, 1001UL, 1000UL, 80L, 120L, false, 1L, 120L, 1L },
    { true, false, 5000UL, 0UL, 250L, 0L, false, 0L, 0L, 1L },
    { true, true, 5000UL, 0UL, 250L, 300L, false, 1L, 300L, 1L },
    { true, false, 1000UL, 18446744073709551615UL, 150L, 0L, true, 1L, 150L, 0L },
    { true, true, 18446744073709551615UL, 18446744073709551615UL, 150L, 200L, false, 1L, 200L, 1L },
};

fn String lean_state_make_body(Allocator alloc, sz len, char ch)
{
    char[] buf = alloc::alloc_array(alloc, char, len);
    mem::set(buf.ptr, ch, len);
    return (String)buf;
}

fn void lean_state_test_lookup_fresh() @test
{
    foreach (i, vec : LEAN_STATE_LOOKUP_VECTORS)
    {
        @pool()
        {
            CacheEngine* engine = create_the_cache_engine_with_byte_budget(8, 60, 4096);
            assert(engine != null, "lookup state engine creation failed at %d", i);
            if (vec.has_target)
            {
                String body = lean_state_make_body(tmem, vec.target_bytes, 't');
                CacheEntry*? ce = create_the_cache_entry("lf|target", body);
                assert(@ok(ce), "target entry create failed at %d", i);
                CacheEntry* entry = ce!!;
                entry.owner = engine;
                engine.put_entry(engine.map.shard("lf|target"), entry);
                entry.expires_at = (Clock)vec.expires_at_ticks;
            }
            if (vec.has_extra)
            {
                String body = lean_state_make_body(tmem, vec.extra_bytes, 'e');
                CacheEntry*? ce = create_the_cache_entry("lf|extra", body);
                assert(@ok(ce), "extra entry create failed at %d", i);
                CacheEntry* entry = ce!!;
                entry.owner = engine;
                engine.put_entry(engine.map.shard("lf|extra"), entry);
                entry.expires_at = (Clock)ulong::max;
            }
            CacheEntry* got = engine.lookup_fresh(engine.map.shard("lf|target"), "lf|target", (Clock)vec.now_ticks);
            assert((got != null) == vec.expected_found, "lookup_fresh hit mismatch at %d", i);
            assert(engine.count.load(RELAXED) == vec.expected_count, "lookup_fresh count mismatch at %d", i);
            assert(engine.byte_count.load(RELAXED) == vec.expected_byte_count, "lookup_fresh byte_count mismatch at %d", i);
            assert(engine.tombs.len() == vec.expected_tombs, "lookup_fresh tombs mismatch at %d", i);
            dispose_the_cache_engine(engine);
        };
    }
}

fn void lean_state_test_sharded_and_inflight_eviction() @test
{
    sz[3] totals = { 129, 135, 140 };
    sz[4] cursors = { 0, 70, 128, -1 };
    foreach (total : totals)
    {
        foreach (cur : cursors)
        {
            CacheEngine* engine = create_the_cache_engine_with_byte_budget(256, 60, 1000000);
            assert(engine != null, "sharded evict engine creation failed");
            Clock base_now = clock::now();
            for (sz k = 0; k < total; k++)
            {
                @pool()
                {
                    String key = string::format(tmem, "sh_k_%d", k);
                    CacheEntry*? ce = create_the_cache_entry(key, "sharded-body");
                    assert(@ok(ce), "sharded entry creation failed");
                    CacheEntry* e = ce!!;
                    e.owner = engine;
                    engine.put_entry(engine.map.shard(key), e);
                    if (k == 130)
                    {
                        e.expires_at = (Clock)0;
                    }
                    else
                    {
                        e.expires_at = add_duration_saturating(base_now, time::sec(1000 + (long)((total - k) * 5)));
                    }
                };
            }
            String flight_key = "sh_inflight_only";
            InFlight* inflight = mem::new(InFlight, { .key = flight_key.copy(mem), .waiters = 1 });
            inflight.cond.init()!!;
            CacheShard* fshard = engine.map.shard(flight_key);
            fshard.table.set(inflight.key, { .entry = null, .flight = inflight });

            CacheEntry*[256] ordered;
            sz ordered_len = 0;
            foreach (&s : engine.map.shards)
            {
                foreach (it : s.table.iter())
                {
                    if (it.value.entry != null)
                    {
                        ordered[ordered_len] = it.value.entry;
                        ordered_len += 1;
                    }
                }
            }
            assert(ordered_len == total, "ordered live entry count must match total");
            sz start = cur % total;
            if (start < 0)
            {
                start += total;
            }
            sz seen = 0;
            sz last_idx = 0;
            CacheEntry* expected_victim = null;
            Clock eval_now = clock::now();
            for (int pass = 0; pass < 2 && seen < SWEEP_WINDOW; pass++)
            {
                for (sz idx = 0; idx < ordered_len && seen < SWEEP_WINDOW; idx++)
                {
                    bool in_win = false;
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
                        CacheEntry* cand = ordered[idx];
                        if (eval_now >= cand.expires_at)
                        {
                            expected_victim = cand;
                            seen = SWEEP_WINDOW;
                            break;
                        }
                        if (expected_victim == null || cand.expires_at < expected_victim.expires_at)
                        {
                            expected_victim = cand;
                        }
                        seen += 1;
                    }
                }
            }
            sz expected_next_cursor = (last_idx + 1) % total;
            sz bytes_before = engine.byte_count.load(RELAXED);
            sz victim_bytes = expected_victim.buffer_byte_count();
            String victim_key = expected_victim.key.copy(mem);
            defer victim_key.free(mem);

            engine.sweep_cursor = cur;
            engine.evict_one();

            assert(engine.count.load(RELAXED) == total - 1, "sharded evict_one must decrement count by 1");
            assert(engine.byte_count.load(RELAXED) == bytes_before - victim_bytes, "sharded evict_one must decrement byte_count by victim bytes");
            assert(engine.sweep_cursor == expected_next_cursor, "sharded evict_one next_cursor mismatch");
            CacheShard* vshard = engine.map.shard(victim_key);
            assert(!@ok(vshard.table.get(victim_key)), "evicted victim must be detached from its shard");
            assert(@ok(fshard.table.get(flight_key)), "InFlight-only slot must not be removed by evict_one");
            dispose_the_cache_engine(engine);
        }
    }
}

struct LeanStaleGate
{
    thread::Mutex mutex;
    thread::ConditionVariable cond;
    bool started;
    bool proceed;
    String body;
}

fn String lean_stale_fill(void* ctx)
{
    LeanStaleGate* g = (LeanStaleGate*)ctx;
    g.mutex.lock();
    g.started = true;
    g.cond.broadcast()!!;
    while (!g.proceed)
    {
        g.cond.wait(&g.mutex)!!;
    }
    g.mutex.unlock();
    return g.body;
}

struct LeanStaleCtx
{
    CacheEngine* engine;
    String key;
    LeanStaleGate* gate;
    bool ok;
}

fn int lean_stale_leader(void* arg)
{
    LeanStaleCtx* ctx = (LeanStaleCtx*)arg;
    @pool_init(mem, 1_000_000)
    {
        CachedBody* b = get_or_fill_the_cache(ctx.engine, ctx.key, &lean_stale_fill, (void*)ctx.gate);
        ctx.ok = (b != null && b.raw == ctx.gate.body);
        release_the_cache_body(b);
    };
    return 0;
}

fn String lean_simple_fill(void* ctx)
{
    String* s = (String*)ctx;
    return *s;
}

fn void lean_state_test_generation_and_multi_eviction_budget() @test
{
    @pool()
    {
        CacheEngine* engine = create_the_cache_engine_with_byte_budget(2, 60, 100);
        assert(engine != null, "gen budget engine create failed");
        String body_live = lean_state_make_body(tmem, 40, 'a');
        CachedBody* live1 = get_or_fill_the_cache(engine, "gen|live1", &lean_simple_fill, (void*)&body_live);
        CachedBody* live2 = get_or_fill_the_cache(engine, "gen|live2", &lean_simple_fill, (void*)&body_live);
        release_the_cache_body(live1);
        release_the_cache_body(live2);
        assert(count_the_live_cache_entries(engine) == 2, "engine must hold 2 live entries before stale fill");

        LeanStaleGate gate = {};
        gate.mutex.init()!!;
        gate.cond.init()!!;
        gate.body = lean_state_make_body(tmem, 40, 's');
        LeanStaleCtx ctx = { .engine = engine, .key = "gen|stale", .gate = &gate };
        thread::Thread t;
        t.create(&lean_stale_leader, (void*)&ctx)!!;
        gate.mutex.lock();
        while (!gate.started)
        {
            gate.cond.wait(&gate.mutex)!!;
        }
        gate.mutex.unlock();

        forget_the_cache_key(engine, "gen|other");
        gate.mutex.lock();
        gate.proceed = true;
        gate.cond.broadcast()!!;
        gate.mutex.unlock();
        t.join()!!;
        gate.mutex.destroy();
        gate.cond.destroy();

        assert(ctx.ok, "stale leader must still answer its caller");
        assert(count_the_live_cache_entries(engine) == 2, "stale fill must not evict live entries");
        assert(engine.byte_count.load(RELAXED) == 80, "stale fill must preserve live byte count");
        assert(!@ok(engine.map.shard("gen|stale").table.get("gen|stale")), "stale fill must not insert");

        String body_big = lean_state_make_body(tmem, 90, 'b');
        CachedBody* big = get_or_fill_the_cache(engine, "gen|big", &lean_simple_fill, (void*)&body_big);
        release_the_cache_body(big);
        assert(engine.count.load(RELAXED) <= 2, "multi-eviction must preserve max_entries");
        assert(engine.byte_count.load(RELAXED) <= 100, "multi-eviction must preserve max_bytes");
        assert(engine.count.load(RELAXED) == 1 && engine.byte_count.load(RELAXED) == 90, "multi-eviction must evict both 40B entries for 90B entry");
        dispose_the_cache_engine(engine);
    };
}

fn void lean_state_test_double_release_and_tomb_safety() @test
{
    @pool()
    {
        CacheEngine* engine = create_the_cache_engine(8, 60);
        assert(engine != null, "double release engine create failed");
        String body = "double-release-body";
        CachedBody* view = get_or_fill_the_cache(engine, "dr|key", &lean_simple_fill, (void*)&body);
        assert(view != null && view.entry != null, "view must exist");
        CacheEntry* owned = view.entry;
        assert(owned.readers.load(RELAXED) == 1, "initial reader count must be 1");
        release_the_cache_body(view);
        assert(owned.readers.load(RELAXED) == 0, "first release must set readers to 0");
        release_the_cache_body(view);
        assert(owned.readers.load(RELAXED) == 0, "second release of same view must not underflow readers");
        assert(count_the_live_cache_entries(engine) == 1, "live entry must remain cached");

        CachedBody* view2 = get_or_fill_the_cache(engine, "dr|key", &lean_simple_fill, (void*)&body);
        assert(view2 != null && view2.entry == owned, "second lookup must hit");
        forget_the_cache_key(engine, "dr|key");
        assert(engine.tombs.len() == 1, "retired entry with live reader must sit in tombs");
        release_the_cache_body(view2);
        assert(engine.tombs.len() == 0, "last release of retired entry must free it");
        release_the_cache_body(view2);
        assert(engine.tombs.len() == 0, "double release of retired view must be a safe no-op");
        dispose_the_cache_engine(engine);
    };
}
