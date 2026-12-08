// moka/cache_engine_test — the ONE cache engine suite. It ports the C twin's
// test_cache_engine.c whole: get-or-fill single-flight (8 threads race one
// missing key, the fill runs exactly once, every thread receives the body),
// TTL expiry refill, cap eviction (expired first, else the oldest by expiry
// time), forgetTheCacheKey, two engines side by side (response 60 s /
// epoch 30 s), createTheCacheKey, createTheCacheEntry lifetime, and the
// compression policy (a body of at least 1024 bytes gets a brotli copy, a
// smaller one does not — the brotli copy is decoded with the brotli DECODER
// as the check).
//
// The fill sleeps briefly inside the 8-thread race to widen the in-flight
// window; thread failures are counted in atomics and asserted on the main
// thread after the join (test asserts panic, so they never run on a worker
// thread).
//
// C3 shape notes against the C twin: the munit suite became @test probes in
// the module itself; the request arena became the @pool scope every probe
// opens (the engine tnew's the CachedBody view inside it), and the fill
// seam answers its rendered String directly (FillFn = fn String(void*)) —
// the body the engine stores is that String, so every fill below hands back
// either a static literal or pool memory that outlives the engine's dispose
// inside the same pool scope. The C's pthreads became std::thread (the start
// gate is the same rendezvous, macOS has no pthread_barrier). The nil-part
// and negative-count arms of createTheCacheKey are gone because C3 slices
// can be neither null nor negative; the C twin's random-bytes helper became
// the /dev/urandom read shared with compression_test.c3.

module moka;

import std::core;
import std::thread;
import std::atomic;
import std::core::mem::alloc;
import std::core::mem;

const int RACE_THREAD_COUNT = 8;
const long RACE_FILL_SLEEP_MILLISECONDS = 150;
const sz POLICY_COMPRESSIBLE_BYTE_COUNT = 4096;
const sz POLICY_SMALL_BODY_BYTE_COUNT = 1023;
const sz POLICY_RANDOM_BODY_BYTE_COUNT = 8192;

// -- shared helpers ----------------------------------------------------------

alias TheTestRunCount = Atomic{sz};

/* One fill that counts its runs and always answers the same body text. */
struct CountingFill
{
    TheTestRunCount run_count;
    String body_text;
}

fn void prepare_the_counting_fill(CountingFill* counting_fill, String body_text)
{
    counting_fill.run_count.store(0, RELAXED);
    counting_fill.body_text = body_text;
}

fn String fill_with_the_counted_body(void* fill_context)
{
    CountingFill* counting_fill = (CountingFill*)fill_context;
    counting_fill.run_count.add(1, RELAXED);
    return counting_fill.body_text;
}

fn void check_the_cached_body_text(CachedBody* cached_body, String expected_body_text)
{
    assert(cached_body != null, "the cache body must answer");
    assert(cached_body.raw.len == expected_body_text.len, "the body byte count must match");
    assert(cached_body.raw == expected_body_text, "the body bytes must match");
}

// -- creation ----------------------------------------------------------------

fn void probe_the_engine_creation_refuses_impossible_values() @test
{
    assert(create_the_cache_engine(0, 60) == null, "zero capacity is refused");
    assert(create_the_cache_engine(4, 0) == null, "zero time to live is refused");
    assert(create_the_cache_engine(4, -1) == null, "a negative time to live is refused");
    CacheEngine* working_engine = create_the_cache_engine(4, 60);
    assert(working_engine != null, "the working engine must create");
    dispose_the_cache_engine(working_engine);
    dispose_the_cache_engine(null);
}

// -- get or fill, the single-thread story ---------------------------------------

fn void probe_the_get_or_fill_runs_the_fill_once_and_then_hits() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 60);
        assert(cache_engine != null, "the engine must create");

        CountingFill counting_fill = {};
        prepare_the_counting_fill(&counting_fill, "the-first-body");

        CachedBody* filled_body = get_or_fill_the_cache(cache_engine, "story|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(filled_body, "the-first-body");
        assert(counting_fill.run_count.load(RELAXED) == 1, "the miss must run the fill once");

        CachedBody* hit_body = get_or_fill_the_cache(cache_engine, "story|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(hit_body, "the-first-body");
        assert(counting_fill.run_count.load(RELAXED) == 1, "the hit must not run the fill again");

        dispose_the_cache_engine(cache_engine);
    };
}

fn void probe_an_empty_fill_is_never_stored() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 60);
        assert(cache_engine != null, "the engine must create");

        CountingFill counting_fill = {};
        prepare_the_counting_fill(&counting_fill, "");

        /* The fill below "succeeds" with an empty body; the engine must
           refuse to store it and answer null both times, refilling every
           call. */
        CachedBody* first_body = get_or_fill_the_cache(cache_engine, "empty|key", &fill_with_the_counted_body, (void*)&counting_fill);
        assert(first_body == null, "an empty fill must answer null");
        CachedBody* second_body = get_or_fill_the_cache(cache_engine, "empty|key", &fill_with_the_counted_body, (void*)&counting_fill);
        assert(second_body == null, "the refilled empty fill must answer null too");
        assert(counting_fill.run_count.load(RELAXED) == 2, "both calls must run the fill");

        dispose_the_cache_engine(cache_engine);
    };
}

// -- the eight-thread single-flight race -------------------------------------------

/* A rendezvous gate: every worker waits here until the whole flock stands
   ready, so the race starts from one line (macOS has no pthread_barrier). */
struct StartGate
{
    thread::Mutex mutex;
    thread::ConditionVariable condition;
    int waiter_count;
    int total_count;
}

fn void prepare_the_start_gate(StartGate* start_gate, int total_count)
{
    start_gate.mutex.init()!!;
    start_gate.condition.init()!!;
    start_gate.waiter_count = 0;
    start_gate.total_count = total_count;
}

fn void wait_at_the_start_gate(StartGate* start_gate)
{
    start_gate.mutex.lock();
    start_gate.waiter_count += 1;
    if (start_gate.waiter_count == start_gate.total_count)
    {
        start_gate.condition.broadcast()!!;
    }
    while (start_gate.waiter_count < start_gate.total_count)
    {
        start_gate.condition.wait(&start_gate.mutex)!!;
    }
    start_gate.mutex.unlock();
}

fn void dispose_the_start_gate(StartGate* start_gate)
{
    start_gate.mutex.destroy();
    start_gate.condition.destroy();
}

struct RaceShared
{
    CacheEngine* cache_engine;
    String key_text;
    String body_text;
    StartGate* start_gate;
    TheTestRunCount fill_run_count;
    TheTestRunCount failure_count;
}

fn String fill_the_race_body(void* fill_context)
{
    RaceShared* shared = (RaceShared*)fill_context;
    shared.fill_run_count.add(1, RELAXED);
    thread::sleep_ms(RACE_FILL_SLEEP_MILLISECONDS)!!; /* widen the in-flight window */
    return shared.body_text;
}

fn int run_the_race_worker(void* argument)
{
    RaceShared* shared = (RaceShared*)argument;
    wait_at_the_start_gate(shared.start_gate);
    /* A spawned thread carries no temp allocator until it opens one: the
       worker's request pool is explicit here, where a live request would
       already sit inside its own @pool. */
    @pool_init(mem, 1_000_000)
    {
        CachedBody* cached_body = get_or_fill_the_cache(shared.cache_engine, shared.key_text, &fill_the_race_body, (void*)shared);
        if (cached_body == null || cached_body.raw != shared.body_text)
        {
            shared.failure_count.add(1, RELAXED);
        }
    };
    return 0;
}

fn void probe_eight_threads_race_and_the_fill_runs_once() @test
{
    CacheEngine* cache_engine = create_the_cache_engine(64, 60);
    assert(cache_engine != null, "the engine must create");

    RaceShared shared = {};
    shared.cache_engine = cache_engine;
    shared.key_text = "race|one-missing-key";
    shared.body_text = "the-shared-race-body";
    shared.fill_run_count.store(0, RELAXED);
    shared.failure_count.store(0, RELAXED);
    StartGate start_gate;
    prepare_the_start_gate(&start_gate, RACE_THREAD_COUNT);
    shared.start_gate = &start_gate;

    thread::Thread[RACE_THREAD_COUNT] workers;
    foreach (&worker : workers)
    {
        worker.create(&run_the_race_worker, (void*)&shared)!!;
    }
    foreach (&worker : workers)
    {
        worker.join()!!;
    }
    assert(shared.fill_run_count.load(RELAXED) == 1, "the slow fill must run exactly once for the whole flock");
    assert(shared.failure_count.load(RELAXED) == 0, "every worker must receive the shared body");

    dispose_the_start_gate(&start_gate);
    dispose_the_cache_engine(cache_engine);
}

// -- the flush race ---------------------------------------------------------------

const int FLUSH_RACE_ROUNDS = 6;
const long FLUSH_RACE_FLUSH_DELAY_MILLISECONDS = 40;
const int FLUSH_RACE_CALLS_PER_FILLER = 2;

struct FlushRaceShared
{
    CacheEngine* cache_engine;
    String key_text;
    String body_text;
    TheTestRunCount fill_run_count;
    TheTestRunCount body_failure_count;
}

fn String fill_the_flush_race_body(void* fill_context)
{
    FlushRaceShared* shared = (FlushRaceShared*)fill_context;
    shared.fill_run_count.add(1, RELAXED);
    thread::sleep_ms(RACE_FILL_SLEEP_MILLISECONDS)!!;
    return shared.body_text;
}

fn int run_the_flush_race_filler(void* argument)
{
    FlushRaceShared* shared = (FlushRaceShared*)argument;
    @pool_init(mem, 1_000_000)
    {
        for (int call_index = 0; call_index < FLUSH_RACE_CALLS_PER_FILLER; call_index++)
        {
            CachedBody* cached_body = get_or_fill_the_cache(shared.cache_engine, shared.key_text, &fill_the_flush_race_body, (void*)shared);
            if (cached_body != null && cached_body.raw != shared.body_text)
            {
                shared.body_failure_count.add(1, RELAXED);
            }
        }
    };
    return 0;
}

fn int run_the_flush_race_flusher(void* argument)
{
    FlushRaceShared* shared = (FlushRaceShared*)argument;
    for (int round_index = 0; round_index < FLUSH_RACE_ROUNDS; round_index++)
    {
        thread::sleep_ms(FLUSH_RACE_FLUSH_DELAY_MILLISECONDS)!!;
        flush_the_whole_cache(shared.cache_engine);
    }
    return 0;
}

fn void probe_a_flush_during_a_fill_keeps_the_engine_coherent() @test
{
    CacheEngine* cache_engine = create_the_cache_engine(64, 60);
    assert(cache_engine != null, "the engine must create");

    FlushRaceShared shared = {};
    shared.cache_engine = cache_engine;
    shared.key_text = "flush|race|key";
    shared.body_text = "the-shared-flush-race-body";
    shared.fill_run_count.store(0, RELAXED);
    shared.body_failure_count.store(0, RELAXED);

    thread::Thread flusher;
    flusher.create(&run_the_flush_race_flusher, (void*)&shared)!!;

    thread::Thread[RACE_THREAD_COUNT] fillers;
    foreach (&filler : fillers)
    {
        filler.create(&run_the_flush_race_filler, (void*)&shared)!!;
    }
    flusher.join()!!;
    foreach (&filler : fillers)
    {
        filler.join()!!;
    }

    assert(shared.body_failure_count.load(RELAXED) == 0, "no caller may receive a wrong body during a flush race");
    assert(shared.fill_run_count.load(RELAXED) >= 1, "the fill must run at least once across the flush race");

    CountingFill after_race_fill = {};
    prepare_the_counting_fill(&after_race_fill, "the-post-race-body");
    check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "flush|race|key", &fill_with_the_counted_body, (void*)&after_race_fill), "the-post-race-body");
    check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "flush|race|key", &fill_with_the_counted_body, (void*)&after_race_fill), "the-post-race-body");
    assert(after_race_fill.run_count.load(RELAXED) == 1, "the post race engine must fill once then hit");

    dispose_the_cache_engine(cache_engine);
}

fn void probe_a_flush_empties_the_count_until_a_refill() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 60);
        assert(cache_engine != null, "the engine must create");

        CountingFill counting_fill = {};
        prepare_the_counting_fill(&counting_fill, "the-flushed-body");

        get_or_fill_the_cache(cache_engine, "flush|count|key", &fill_with_the_counted_body, (void*)&counting_fill);
        assert(count_the_live_cache_entries(cache_engine) == 1, "the filled entry must count as live");

        flush_the_whole_cache(cache_engine);
        assert(count_the_live_cache_entries(cache_engine) == 0, "the flush must empty the live count");

        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "flush|count|key", &fill_with_the_counted_body, (void*)&counting_fill), "the-flushed-body");
        assert(counting_fill.run_count.load(RELAXED) == 2, "the flushed key must refill");
        assert(count_the_live_cache_entries(cache_engine) == 1, "the refilled entry must count as live again");

        flush_the_whole_cache(null);

        dispose_the_cache_engine(cache_engine);
    };
}

// -- time to live ---------------------------------------------------------------

fn void probe_ttl_expiry_refills_the_entry() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 1); /* one-second time to live */
        assert(cache_engine != null, "the engine must create");

        CountingFill counting_fill = {};
        prepare_the_counting_fill(&counting_fill, "the-ttl-body");

        CachedBody* filled_body = get_or_fill_the_cache(cache_engine, "ttl|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(filled_body, "the-ttl-body");
        CachedBody* fresh_hit = get_or_fill_the_cache(cache_engine, "ttl|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(fresh_hit, "the-ttl-body");
        assert(counting_fill.run_count.load(RELAXED) == 1, "the fresh entry must hit");

        thread::sleep_ms(1300)!!; /* the entry is now past its one-second life */

        CachedBody* refilled_body = get_or_fill_the_cache(cache_engine, "ttl|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(refilled_body, "the-ttl-body");
        assert(counting_fill.run_count.load(RELAXED) == 2, "the expired entry must refill");

        dispose_the_cache_engine(cache_engine);
    };
}

// -- the capacity rule -----------------------------------------------------------

fn void probe_the_cap_evicts_the_oldest_entry_when_nothing_is_expired() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(2, 60);
        assert(cache_engine != null, "the engine must create");

        CountingFill first_fill = {};
        CountingFill second_fill = {};
        CountingFill third_fill = {};
        prepare_the_counting_fill(&first_fill, "body-a");
        prepare_the_counting_fill(&second_fill, "body-b");
        prepare_the_counting_fill(&third_fill, "body-c");

        /* Fill "a", rest one second, fill "b": distinct expiry times, so the
           oldest entry is unambiguous even inside wall-clock seconds. */
        get_or_fill_the_cache(cache_engine, "cap|a", &fill_with_the_counted_body, (void*)&first_fill);
        thread::sleep_ms(1100)!!;
        get_or_fill_the_cache(cache_engine, "cap|b", &fill_with_the_counted_body, (void*)&second_fill);
        thread::sleep_ms(1100)!!;
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "cap|a", &fill_with_the_counted_body, (void*)&first_fill), "body-a");
        assert(first_fill.run_count.load(RELAXED) == 1, "a live entry must hit");

        /* The table is at its cap of two; inserting "c" must evict "a", whose
           expiry time is the smallest. */
        get_or_fill_the_cache(cache_engine, "cap|c", &fill_with_the_counted_body, (void*)&third_fill);
        assert(third_fill.run_count.load(RELAXED) == 1, "the third fill must run at the cap");
        thread::sleep_ms(1100)!!;
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "cap|a", &fill_with_the_counted_body, (void*)&first_fill), "body-a");
        assert(first_fill.run_count.load(RELAXED) == 2, "a was evicted and refilled");

        /* Refilling "a" at the cap must in turn evict "b", the new oldest. */
        thread::sleep_ms(1100)!!;
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "cap|b", &fill_with_the_counted_body, (void*)&second_fill), "body-b");
        assert(second_fill.run_count.load(RELAXED) == 2, "b was evicted and refilled");

        /* The freshest entries answer from the cache. */
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "cap|a", &fill_with_the_counted_body, (void*)&first_fill), "body-a");
        assert(first_fill.run_count.load(RELAXED) == 2, "a must stay cached");
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "cap|c", &fill_with_the_counted_body, (void*)&third_fill), "body-c");
        assert(third_fill.run_count.load(RELAXED) == 2, "c went with b's refill");

        dispose_the_cache_engine(cache_engine);
    };
}

fn void probe_the_cap_sweeps_an_expired_entry_before_a_fresh_one() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(2, 1); /* one-second time to live */
        assert(cache_engine != null, "the engine must create");

        CountingFill first_fill = {};
        CountingFill second_fill = {};
        CountingFill third_fill = {};
        prepare_the_counting_fill(&first_fill, "body-a");
        prepare_the_counting_fill(&second_fill, "body-b");
        prepare_the_counting_fill(&third_fill, "body-c");

        get_or_fill_the_cache(cache_engine, "sweep|a", &fill_with_the_counted_body, (void*)&first_fill);
        thread::sleep_ms(1300)!!; /* "a" is expired now, and nothing else exists yet */
        get_or_fill_the_cache(cache_engine, "sweep|b", &fill_with_the_counted_body, (void*)&second_fill);

        /* At the cap with one expired ("a") and one fresh ("b") entry: the
           expired one must be the victim, and the fresh one must survive. */
        get_or_fill_the_cache(cache_engine, "sweep|c", &fill_with_the_counted_body, (void*)&third_fill);
        assert(third_fill.run_count.load(RELAXED) == 1, "the third fill must run at the cap");
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "sweep|b", &fill_with_the_counted_body, (void*)&second_fill), "body-b");
        assert(second_fill.run_count.load(RELAXED) == 1, "fresh b survived");
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "sweep|c", &fill_with_the_counted_body, (void*)&third_fill), "body-c");
        assert(third_fill.run_count.load(RELAXED) == 1, "fresh c survived");
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "sweep|a", &fill_with_the_counted_body, (void*)&first_fill), "body-a");
        assert(first_fill.run_count.load(RELAXED) == 2, "expired a was swept");

        dispose_the_cache_engine(cache_engine);
    };
}

// -- invalidation ------------------------------------------------------------------

fn void probe_forgetting_the_key_forces_a_refill() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 60);
        assert(cache_engine != null, "the engine must create");

        CountingFill counting_fill = {};
        prepare_the_counting_fill(&counting_fill, "the-forgettable-body");

        get_or_fill_the_cache(cache_engine, "forget|key", &fill_with_the_counted_body, (void*)&counting_fill);
        get_or_fill_the_cache(cache_engine, "forget|key", &fill_with_the_counted_body, (void*)&counting_fill);
        assert(counting_fill.run_count.load(RELAXED) == 1, "the second read must hit");

        forget_the_cache_key(cache_engine, "forget|key");
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "forget|key", &fill_with_the_counted_body, (void*)&counting_fill),
                "the-forgettable-body");
        assert(counting_fill.run_count.load(RELAXED) == 2, "the forgotten key must refill");

        /* Null engines and empty keys are accepted and do nothing. */
        forget_the_cache_key(null, "forget|key");
        forget_the_cache_key(cache_engine, "");

        dispose_the_cache_engine(cache_engine);
    };
}

// -- two engines side by side ---------------------------------------------------------

fn void probe_two_engines_stay_side_by_side() @test
{
    @pool()
    {
        CacheEngine* response_engine = create_the_cache_engine(4096, 60);
        CacheEngine* epoch_engine = create_the_cache_engine(16384, 30);
        assert(response_engine != null, "the response engine must create");
        assert(epoch_engine != null, "the epoch engine must create");

        CountingFill response_fill = {};
        CountingFill epoch_fill = {};
        prepare_the_counting_fill(&response_fill, "the-response-body");
        prepare_the_counting_fill(&epoch_fill, "the-epoch-body");

        /* The same key in both engines: each fills and answers its own body. */
        check_the_cached_body_text(get_or_fill_the_cache(response_engine, "shared|key", &fill_with_the_counted_body, (void*)&response_fill),
                "the-response-body");
        check_the_cached_body_text(get_or_fill_the_cache(epoch_engine, "shared|key", &fill_with_the_counted_body, (void*)&epoch_fill),
                "the-epoch-body");
        assert(response_fill.run_count.load(RELAXED) == 1, "the response engine must fill its key");
        assert(epoch_fill.run_count.load(RELAXED) == 1, "the epoch engine must fill its key");

        check_the_cached_body_text(get_or_fill_the_cache(response_engine, "shared|key", &fill_with_the_counted_body, (void*)&response_fill),
                "the-response-body");
        check_the_cached_body_text(get_or_fill_the_cache(epoch_engine, "shared|key", &fill_with_the_counted_body, (void*)&epoch_fill),
                "the-epoch-body");
        assert(response_fill.run_count.load(RELAXED) == 1, "the response engine must hit");
        assert(epoch_fill.run_count.load(RELAXED) == 1, "the epoch engine must hit");

        dispose_the_cache_engine(response_engine);
        dispose_the_cache_engine(epoch_engine);
    };
}

// -- cache keys and entries -------------------------------------------------------------

fn void probe_the_cache_key_joins_its_parts() @test
{
    @pool()
    {
        String[3] three_part_texts = { "places", "nearby", "42" };
        String three_part_key_text = create_the_cache_key(&three_part_texts);
        assert(three_part_key_text == "places|nearby|42", "three parts join with the '|' separator");

        String[1] one_part_texts = { "solo" };
        assert(create_the_cache_key(&one_part_texts) == "solo", "one part joins bare");
        String[] no_parts = {};
        assert(create_the_cache_key(no_parts) == "", "no parts join to the empty key");
    };
}

fn void probe_the_cache_entry_creation_and_disposal() @test
{
    CacheEntry* cache_entry = create_the_cache_entry("entry|key", "abc");
    assert(cache_entry != null, "the entry must create");
    dispose_the_cache_entry(cache_entry);

    assert(create_the_cache_entry("entry|key", "") == null, "an empty body is refused");
    dispose_the_cache_entry(null);
}

fn void probe_a_pool_born_key_never_dangles_in_the_map() @test
{
    CacheEngine* cache_engine = create_the_cache_engine(8, 1);
    assert(cache_engine != null, "the engine must create");

    @pool()
    {
        String[] pool_key_parts = { "pool", "born", "42" };
        String pool_key_text = create_the_cache_key(pool_key_parts);
        char* pool_body_bytes = (char*)mem::tmalloc(2048);
        mem::set(pool_body_bytes, 'p', 2048);
        CountingFill pool_fill = {};
        prepare_the_counting_fill(&pool_fill, (String)pool_body_bytes[:2048]);

        CachedBody* filled_body = get_or_fill_the_cache(cache_engine, pool_key_text, &fill_with_the_counted_body, (void*)&pool_fill);
        check_the_cached_body_text(filled_body, (String)pool_body_bytes[:2048]);
        assert(pool_fill.run_count.load(RELAXED) == 1, "the pool born miss must fill once");
    };

    thread::sleep_ms(1300)!!;

    CountingFill outside_fill = {};
    prepare_the_counting_fill(&outside_fill, "the-outside-body");

    CachedBody* refilled_body = get_or_fill_the_cache(cache_engine, "pool|born|42", &fill_with_the_counted_body, (void*)&outside_fill);
    check_the_cached_body_text(refilled_body, "the-outside-body");
    assert(outside_fill.run_count.load(RELAXED) == 1, "the expired entry must refill after its key's pool died");

    CachedBody* hit_body = get_or_fill_the_cache(cache_engine, "pool|born|42", &fill_with_the_counted_body, (void*)&outside_fill);
    check_the_cached_body_text(hit_body, "the-outside-body");
    assert(outside_fill.run_count.load(RELAXED) == 1, "the refilled entry must hit without a new fill");

    forget_the_cache_key(cache_engine, "pool|born|42");
    CachedBody* second_refill = get_or_fill_the_cache(cache_engine, "pool|born|42", &fill_with_the_counted_body, (void*)&outside_fill);
    check_the_cached_body_text(second_refill, "the-outside-body");
    assert(outside_fill.run_count.load(RELAXED) == 2, "the forgotten key must refill again over map keys born in a dead pool");

    dispose_the_cache_engine(cache_engine);
}

// -- the compression policy ------------------------------------------------------------

fn void check_the_brotli_copy_round_trips(CachedBody* cached_body)
{
    assert(cached_body.brotli.len > 0, "the brotli copy must exist");
    assert(cached_body.brotli.len < cached_body.raw.len, "the brotli copy must be strictly smaller");
    char* decompressed_bytes = (char*)alloc::malloc(mem, cached_body.raw.len);
    CULongLong decompressed_byte_count = (CULongLong)cached_body.raw.len;
    CInt decode_result = brotli_decoder_decompress((CULongLong)cached_body.brotli.len, (void*)cached_body.brotli.ptr,
            &decompressed_byte_count, (void*)decompressed_bytes);
    assert(decode_result == BROTLI_DECODER_RESULT_SUCCESS, "the brotli copy must decode");
    assert((sz)decompressed_byte_count == cached_body.raw.len, "the decoded length must match the raw length");
    assert(mem::equals(decompressed_bytes, (void*)cached_body.raw.ptr, cached_body.raw.len), "the decoded bytes must match the raw bytes");
    alloc::free(mem, decompressed_bytes);
}

fn void probe_the_compression_policy_on_big_and_small_bodies() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 60);
        assert(cache_engine != null, "the engine must create");

        /* A compressible body of exactly the policy threshold or more gets a
           brotli copy; the copy decodes back to the raw bytes. */
        char* compressible_bytes = (char*)mem::tmalloc(POLICY_COMPRESSIBLE_BYTE_COUNT);
        mem::set(compressible_bytes, 'x', POLICY_COMPRESSIBLE_BYTE_COUNT);
        CacheEntry* compressible_entry = create_the_cache_entry("policy|big", (String)compressible_bytes[:POLICY_COMPRESSIBLE_BYTE_COUNT]);
        assert(compressible_entry != null, "the compressible entry must create");
        dispose_the_cache_entry(compressible_entry);

        /* The policy check runs through the engine, whose cached body carries
           the brotli copy a caller would actually receive. */
        CountingFill big_fill = {};
        prepare_the_counting_fill(&big_fill, (String)compressible_bytes[:POLICY_COMPRESSIBLE_BYTE_COUNT]);
        CachedBody* big_body = get_or_fill_the_cache(cache_engine, "policy|big", &fill_with_the_counted_body, (void*)&big_fill);
        assert(big_body != null, "the big body must fill");
        check_the_brotli_copy_round_trips(big_body);

        /* One byte under the threshold: no brotli copy, the raw bytes alone. */
        char* small_body_bytes = (char*)mem::tmalloc(POLICY_SMALL_BODY_BYTE_COUNT);
        mem::set(small_body_bytes, 'x', POLICY_SMALL_BODY_BYTE_COUNT);
        CountingFill small_fill = {};
        prepare_the_counting_fill(&small_fill, (String)small_body_bytes[:POLICY_SMALL_BODY_BYTE_COUNT]);
        CachedBody* small_body = get_or_fill_the_cache(cache_engine, "policy|small", &fill_with_the_counted_body, (void*)&small_fill);
        assert(small_body != null, "the small body must fill");
        assert(small_body.brotli.len == 0, "a body under the threshold must carry no brotli bytes");
        assert(small_body.raw.len == POLICY_SMALL_BODY_BYTE_COUNT, "the small body must keep its raw length");

        /* Incompressible bytes above the threshold: the compressed form is not
           smaller, so no brotli copy is kept. */
        char* random_bytes = (char*)mem::tmalloc(POLICY_RANDOM_BODY_BYTE_COUNT);
        assert(fill_with_the_random_bytes(random_bytes, POLICY_RANDOM_BODY_BYTE_COUNT), "the random body must fill from urandom");
        CountingFill random_fill = {};
        prepare_the_counting_fill(&random_fill, (String)random_bytes[:POLICY_RANDOM_BODY_BYTE_COUNT]);
        CachedBody* random_body = get_or_fill_the_cache(cache_engine, "policy|random", &fill_with_the_counted_body, (void*)&random_fill);
        assert(random_body != null, "the random body must fill");
        assert(random_body.brotli.len == 0, "an incompressible body must carry no brotli bytes");

        dispose_the_cache_engine(cache_engine);
    };
}
