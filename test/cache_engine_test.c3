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
//
// Beyond the port: every handed view counts one reader on its owner entry,
// the sweep never frees a tomb with a live reader and the last
// release_the_cache_body frees it; forget/flush advance a generation so a
// fill overtaken by invalidation answers its caller but never enters the
// engine; and the byte-budget engine evicts by bytes as well as by count.

module moka;

import std::core;
import std::thread;
import std::atomic;
import std::core::mem::alloc;
import std::core::mem;
import std::time::clock;

const int RACE_THREAD_COUNT = 8;
const long RACE_FILL_SLEEP_MILLISECONDS = 150;
const sz POLICY_COMPRESSIBLE_BYTE_COUNT = 4096;
const sz POLICY_SMALL_BODY_BYTE_COUNT = 1023;
const sz POLICY_RANDOM_BODY_BYTE_COUNT = 8192;
const sz BUDGET_BODY_BYTE_COUNT = 1000;
const sz BUDGET_TOTAL_BYTE_COUNT = 2048;
const sz BUDGET_OVERSIZE_BYTE_COUNT = 4096;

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
    CacheEntry*? cache_entry = create_the_cache_entry("entry|key", "abc");
    assert(@ok(cache_entry), "the entry must create");
    if (try entry = cache_entry)
    {
        dispose_the_cache_entry(entry);
    }

    assert(@catch(create_the_cache_entry("entry|key", "")) == EMPTY_CACHE_BODY, "an empty body is refused");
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
        CacheEntry*? compressible_entry = create_the_cache_entry("policy|big", (String)compressible_bytes[:POLICY_COMPRESSIBLE_BYTE_COUNT]);
        assert(@ok(compressible_entry), "the compressible entry must create");
        if (try entry = compressible_entry)
        {
            dispose_the_cache_entry(entry);
        }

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

// -- borrowed readers ----------------------------------------------------------

fn void probe_a_live_reader_keeps_the_retired_entry_until_the_release() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 60);
        assert(cache_engine != null, "the engine must create");

        CountingFill borrowed_fill = {};
        CountingFill decoy_fill = {};
        prepare_the_counting_fill(&borrowed_fill, "the-borrowed-body");
        prepare_the_counting_fill(&decoy_fill, "the-decoy-body");

        CachedBody* borrowed_body = get_or_fill_the_cache(cache_engine, "reader|key", &fill_with_the_counted_body, (void*)&borrowed_fill);
        check_the_cached_body_text(borrowed_body, "the-borrowed-body");
        assert(borrowed_body.entry.readers.load(RELAXED) == 1, "the handed view must hold one reader");

        CachedBody* decoy_body = get_or_fill_the_cache(cache_engine, "reader|decoy", &fill_with_the_counted_body, (void*)&decoy_fill);
        check_the_cached_body_text(decoy_body, "the-decoy-body");

        forget_the_cache_key(cache_engine, "reader|key");
        assert(count_the_live_cache_entries(cache_engine) == 1, "the forget must drop only the forgotten entry");
        assert(cache_engine.tombs.len() == 1, "the retired entry must wait in the tombs while a reader lives");

        /* Pull the retired entry past its grace and force a sweep through
           another retire: the live reader must keep it in the tombs. */
        borrowed_body.entry.retire_at = (Clock)0;
        cache_engine.next_sweep_at = (Clock)0;
        forget_the_cache_key(cache_engine, "reader|decoy");
        assert(cache_engine.tombs.len() == 2, "the sweep must not free a tomb with a live reader");
        check_the_cached_body_text(borrowed_body, "the-borrowed-body");

        release_the_cache_body(borrowed_body);
        assert(cache_engine.tombs.len() == 1, "the last release must free the retired entry");

        dispose_the_cache_engine(cache_engine);
    };
}

fn void probe_the_release_door_tolerates_null_and_a_live_entry() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine(8, 60);
        assert(cache_engine != null, "the engine must create");

        release_the_cache_body(null);

        CountingFill counting_fill = {};
        prepare_the_counting_fill(&counting_fill, "the-shared-live-body");

        CachedBody* first_view = get_or_fill_the_cache(cache_engine, "live|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(first_view, "the-shared-live-body");
        assert(first_view.entry.readers.load(RELAXED) == 1, "the first view must hold one reader");

        CachedBody* second_view = get_or_fill_the_cache(cache_engine, "live|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(second_view, "the-shared-live-body");
        assert(first_view.entry.readers.load(RELAXED) == 2, "the second view must hold a second reader");
        assert(second_view.entry == first_view.entry, "both views must name the same owner entry");

        release_the_cache_body(first_view);
        assert(second_view.entry.readers.load(RELAXED) == 1, "the release must drop exactly one reader");
        assert(count_the_live_cache_entries(cache_engine) == 1, "a released live entry must stay cached");

        release_the_cache_body(second_view);
        assert(count_the_live_cache_entries(cache_engine) == 1, "the last release of a live entry must keep it cached");

        CachedBody* hit_view = get_or_fill_the_cache(cache_engine, "live|key", &fill_with_the_counted_body, (void*)&counting_fill);
        check_the_cached_body_text(hit_view, "the-shared-live-body");
        assert(counting_fill.run_count.load(RELAXED) == 1, "the released entry must still answer without a refill");

        dispose_the_cache_engine(cache_engine);
    };
}

// -- invalidation against a fill in flight ----------------------------------------

struct GatedFill
{
    thread::Mutex gate_mutex;
    thread::ConditionVariable gate_condition;
    bool started;
    bool may_finish;
    TheTestRunCount run_count;
    String body_text;
}

fn String fill_behind_the_gate(void* fill_context)
{
    GatedFill* gated_fill = (GatedFill*)fill_context;
    gated_fill.gate_mutex.lock();
    gated_fill.started = true;
    gated_fill.gate_condition.broadcast()!!;
    while (!gated_fill.may_finish)
    {
        gated_fill.gate_condition.wait(&gated_fill.gate_mutex)!!;
    }
    gated_fill.gate_mutex.unlock();
    gated_fill.run_count.add(1, RELAXED);
    return gated_fill.body_text;
}

struct InvalidationShared
{
    CacheEngine* cache_engine;
    String key_text;
    GatedFill* gated_fill;
    TheTestRunCount leader_failure_count;
}

fn int run_the_invalidation_leader(void* argument)
{
    InvalidationShared* shared = (InvalidationShared*)argument;
    @pool_init(mem, 1_000_000)
    {
        CachedBody* leader_body = get_or_fill_the_cache(shared.cache_engine, shared.key_text, &fill_behind_the_gate,
                (void*)shared.gated_fill);
        if (leader_body == null || leader_body.raw != shared.gated_fill.body_text)
        {
            shared.leader_failure_count.add(1, RELAXED);
        }
        release_the_cache_body(leader_body);
    };
    return 0;
}

fn void probe_a_forget_during_a_fill_keeps_the_result_out() @test
{
    CacheEngine* cache_engine = create_the_cache_engine(8, 60);
    assert(cache_engine != null, "the engine must create");

    GatedFill gated_fill = {};
    gated_fill.gate_mutex.init()!!;
    gated_fill.gate_condition.init()!!;
    gated_fill.started = false;
    gated_fill.may_finish = false;
    gated_fill.run_count.store(0, RELAXED);
    gated_fill.body_text = "the-overtaken-body";

    InvalidationShared shared = {};
    shared.cache_engine = cache_engine;
    shared.key_text = "invalidation|key";
    shared.gated_fill = &gated_fill;
    shared.leader_failure_count.store(0, RELAXED);

    thread::Thread leader;
    leader.create(&run_the_invalidation_leader, (void*)&shared)!!;

    gated_fill.gate_mutex.lock();
    while (!gated_fill.started)
    {
        gated_fill.gate_condition.wait(&gated_fill.gate_mutex)!!;
    }
    gated_fill.gate_mutex.unlock();

    forget_the_cache_key(cache_engine, shared.key_text);

    gated_fill.gate_mutex.lock();
    gated_fill.may_finish = true;
    gated_fill.gate_condition.broadcast()!!;
    gated_fill.gate_mutex.unlock();

    leader.join()!!;
    gated_fill.gate_mutex.destroy();
    gated_fill.gate_condition.destroy();

    assert(shared.leader_failure_count.load(RELAXED) == 0, "the overtaken leader must still answer its own body");
    assert(count_the_live_cache_entries(cache_engine) == 0, "a fill overtaken by the forget must not enter the engine");

    CountingFill refill_fill = {};
    prepare_the_counting_fill(&refill_fill, "the-overtaken-body");
    check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "invalidation|key", &fill_with_the_counted_body, (void*)&refill_fill),
            "the-overtaken-body");
    assert(refill_fill.run_count.load(RELAXED) == 1, "the overtaken key must refill after the forget");
    assert(count_the_live_cache_entries(cache_engine) == 1, "the refilled entry must be live");

    dispose_the_cache_engine(cache_engine);
}

// -- the byte budget ---------------------------------------------------------------

fn String make_the_pooled_body_text(sz body_byte_count, char fill_byte)
{
    char* body_bytes = (char*)mem::tmalloc(body_byte_count);
    mem::set(body_bytes, fill_byte, body_byte_count);
    return (String)body_bytes[:body_byte_count];
}

fn void probe_the_byte_budget_creation_refuses_impossible_values() @test
{
    assert(create_the_cache_engine_with_byte_budget(0, 60, 4096) == null, "zero capacity is refused");
    assert(create_the_cache_engine_with_byte_budget(4, 0, 4096) == null, "zero time to live is refused");
    assert(create_the_cache_engine_with_byte_budget(4, -1, 4096) == null, "a negative time to live is refused");
    assert(create_the_cache_engine_with_byte_budget(4, 60, 0) == null, "a zero byte budget is refused");
    CacheEngine* budget_engine = create_the_cache_engine_with_byte_budget(4, 60, 4096);
    assert(budget_engine != null, "the budget engine must create");
    dispose_the_cache_engine(budget_engine);
    dispose_the_cache_engine(null);
}

fn void probe_the_byte_budget_evicts_the_oldest_entry_to_fit() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine_with_byte_budget(64, 60, BUDGET_TOTAL_BYTE_COUNT);
        assert(cache_engine != null, "the budget engine must create");

        String body_a = make_the_pooled_body_text(BUDGET_BODY_BYTE_COUNT, 'a');
        String body_b = make_the_pooled_body_text(BUDGET_BODY_BYTE_COUNT, 'b');
        String body_c = make_the_pooled_body_text(BUDGET_BODY_BYTE_COUNT, 'c');
        CountingFill first_fill = {};
        CountingFill second_fill = {};
        CountingFill third_fill = {};
        prepare_the_counting_fill(&first_fill, body_a);
        prepare_the_counting_fill(&second_fill, body_b);
        prepare_the_counting_fill(&third_fill, body_c);

        CachedBody* first_body = get_or_fill_the_cache(cache_engine, "budget|a", &fill_with_the_counted_body, (void*)&first_fill);
        assert(cache_engine.byte_count.load(RELAXED) == BUDGET_BODY_BYTE_COUNT, "the first entry must charge its bytes");
        thread::sleep_ms(1100)!!;
        CachedBody* second_body = get_or_fill_the_cache(cache_engine, "budget|b", &fill_with_the_counted_body, (void*)&second_fill);
        assert(cache_engine.byte_count.load(RELAXED) == 2 * BUDGET_BODY_BYTE_COUNT, "the second entry must charge its bytes");
        release_the_cache_body(first_body);
        release_the_cache_body(second_body);

        /* A third full-size entry cannot fit the 2048-byte budget: the oldest
           entry ("a", the smallest expiry time) must be evicted to fit it. */
        CachedBody* third_body = get_or_fill_the_cache(cache_engine, "budget|c", &fill_with_the_counted_body, (void*)&third_fill);
        check_the_cached_body_text(third_body, body_c);
        assert(cache_engine.count.load(RELAXED) == 2, "inserting c at the byte cap must evict one entry");
        assert(cache_engine.byte_count.load(RELAXED) == 2 * BUDGET_BODY_BYTE_COUNT, "the byte count must return to the budget");

        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "budget|b", &fill_with_the_counted_body, (void*)&second_fill), body_b);
        assert(second_fill.run_count.load(RELAXED) == 1, "b must survive c's insertion");
        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "budget|c", &fill_with_the_counted_body, (void*)&third_fill), body_c);
        assert(third_fill.run_count.load(RELAXED) == 1, "c must be cached after the eviction");

        check_the_cached_body_text(get_or_fill_the_cache(cache_engine, "budget|a", &fill_with_the_counted_body, (void*)&first_fill), body_a);
        assert(first_fill.run_count.load(RELAXED) == 2, "a was evicted to fit c and refilled");

        release_the_cache_body(third_body);
        dispose_the_cache_engine(cache_engine);
    };
}

fn void probe_an_entry_bigger_than_the_whole_budget_is_never_stored() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine_with_byte_budget(64, 60, BUDGET_TOTAL_BYTE_COUNT);
        assert(cache_engine != null, "the budget engine must create");

        String oversized_body_text = make_the_pooled_body_text(BUDGET_OVERSIZE_BYTE_COUNT, 'o');
        CountingFill oversized_fill = {};
        prepare_the_counting_fill(&oversized_fill, oversized_body_text);

        CachedBody* answered_body = get_or_fill_the_cache(cache_engine, "budget|oversize", &fill_with_the_counted_body,
                (void*)&oversized_fill);
        check_the_cached_body_text(answered_body, oversized_body_text);
        assert(count_the_live_cache_entries(cache_engine) == 0, "an oversized entry must not enter the engine");
        assert(cache_engine.byte_count.load(RELAXED) == 0, "an oversized entry must charge no bytes");

        release_the_cache_body(answered_body);
        assert(cache_engine.tombs.len() == 0, "the release of an oversized entry must free it");

        CachedBody* second_answer = get_or_fill_the_cache(cache_engine, "budget|oversize", &fill_with_the_counted_body,
                (void*)&oversized_fill);
        check_the_cached_body_text(second_answer, oversized_body_text);
        assert(oversized_fill.run_count.load(RELAXED) == 2, "the oversized key must refill on every call");
        release_the_cache_body(second_answer);

        dispose_the_cache_engine(cache_engine);
    };
}

fn void probe_the_byte_count_tracks_the_forget_the_flush_and_the_refill() @test
{
    @pool()
    {
        CacheEngine* cache_engine = create_the_cache_engine_with_byte_budget(64, 60, 8192);
        assert(cache_engine != null, "the budget engine must create");

        String body_a = make_the_pooled_body_text(BUDGET_BODY_BYTE_COUNT, 'a');
        String body_b = make_the_pooled_body_text(BUDGET_BODY_BYTE_COUNT - 100, 'b');
        CountingFill fill_a = {};
        CountingFill fill_b = {};
        prepare_the_counting_fill(&fill_a, body_a);
        prepare_the_counting_fill(&fill_b, body_b);

        get_or_fill_the_cache(cache_engine, "bytes|a", &fill_with_the_counted_body, (void*)&fill_a);
        get_or_fill_the_cache(cache_engine, "bytes|b", &fill_with_the_counted_body, (void*)&fill_b);
        assert(cache_engine.byte_count.load(RELAXED) == 2 * BUDGET_BODY_BYTE_COUNT - 100, "both entries must charge their bytes");

        forget_the_cache_key(cache_engine, "bytes|a");
        assert(cache_engine.byte_count.load(RELAXED) == BUDGET_BODY_BYTE_COUNT - 100, "the forget must uncharge the forgotten bytes");
        assert(count_the_live_cache_entries(cache_engine) == 1, "the forget must drop one live entry");

        flush_the_whole_cache(cache_engine);
        assert(cache_engine.byte_count.load(RELAXED) == 0, "the flush must empty the byte count");
        assert(count_the_live_cache_entries(cache_engine) == 0, "the flush must empty the live count");

        get_or_fill_the_cache(cache_engine, "bytes|a", &fill_with_the_counted_body, (void*)&fill_a);
        assert(fill_a.run_count.load(RELAXED) == 2, "the flushed key must refill");
        assert(cache_engine.byte_count.load(RELAXED) == BUDGET_BODY_BYTE_COUNT, "the refill must charge its bytes again");

        /* A compressible entry charges its brotli twin too: more than its raw
           bytes alone, and the forget uncharges the whole footprint. */
        String body_big = make_the_pooled_body_text(POLICY_COMPRESSIBLE_BYTE_COUNT, 'x');
        CountingFill fill_big = {};
        prepare_the_counting_fill(&fill_big, body_big);
        get_or_fill_the_cache(cache_engine, "bytes|big", &fill_with_the_counted_body, (void*)&fill_big);
        assert(cache_engine.byte_count.load(RELAXED) > BUDGET_BODY_BYTE_COUNT + POLICY_COMPRESSIBLE_BYTE_COUNT,
                "the compressible entry must charge its brotli twin too");

        forget_the_cache_key(cache_engine, "bytes|big");
        assert(cache_engine.byte_count.load(RELAXED) == BUDGET_BODY_BYTE_COUNT, "the forget must uncharge the whole footprint");

        dispose_the_cache_engine(cache_engine);
    };
}
