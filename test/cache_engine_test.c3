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
    TheTestRunCount runCount;
    String bodyText;
}

fn void prepareTheCountingFill(CountingFill* countingFill, String bodyText)
{
    countingFill.runCount.store(0, RELAXED);
    countingFill.bodyText = bodyText;
}

fn String fillWithTheCountedBody(void* fillContext)
{
    CountingFill* countingFill = (CountingFill*)fillContext;
    countingFill.runCount.add(1, RELAXED);
    return countingFill.bodyText;
}

fn void checkTheCachedBodyText(CachedBody* cachedBody, String expectedBodyText)
{
    assert(cachedBody != null, "the cache body must answer");
    assert(cachedBody.raw.len == expectedBodyText.len, "the body byte count must match");
    assert(cachedBody.raw == expectedBodyText, "the body bytes must match");
}

// -- creation ----------------------------------------------------------------

fn void probeTheEngineCreationRefusesImpossibleValues() @test
{
    assert(createTheCacheEngine(0, 60) == null, "zero capacity is refused");
    assert(createTheCacheEngine(4, 0) == null, "zero time to live is refused");
    assert(createTheCacheEngine(4, -1) == null, "a negative time to live is refused");
    CacheEngine* workingEngine = createTheCacheEngine(4, 60);
    assert(workingEngine != null, "the working engine must create");
    disposeTheCacheEngine(workingEngine);
    disposeTheCacheEngine(null);
}

// -- get or fill, the single-thread story ---------------------------------------

fn void probeTheGetOrFillRunsTheFillOnceAndThenHits() @test
{
    @pool()
    {
        CacheEngine* cacheEngine = createTheCacheEngine(8, 60);
        assert(cacheEngine != null, "the engine must create");

        CountingFill countingFill = {};
        prepareTheCountingFill(&countingFill, "the-first-body");

        CachedBody* filledBody = getOrFillTheCache(cacheEngine, "story|key", &fillWithTheCountedBody, (void*)&countingFill);
        checkTheCachedBodyText(filledBody, "the-first-body");
        assert(countingFill.runCount.load(RELAXED) == 1, "the miss must run the fill once");

        CachedBody* hitBody = getOrFillTheCache(cacheEngine, "story|key", &fillWithTheCountedBody, (void*)&countingFill);
        checkTheCachedBodyText(hitBody, "the-first-body");
        assert(countingFill.runCount.load(RELAXED) == 1, "the hit must not run the fill again");

        disposeTheCacheEngine(cacheEngine);
    };
}

fn void probeAnEmptyFillIsNeverStored() @test
{
    @pool()
    {
        CacheEngine* cacheEngine = createTheCacheEngine(8, 60);
        assert(cacheEngine != null, "the engine must create");

        CountingFill countingFill = {};
        prepareTheCountingFill(&countingFill, "");

        /* The fill below "succeeds" with an empty body; the engine must
           refuse to store it and answer null both times, refilling every
           call. */
        CachedBody* firstBody = getOrFillTheCache(cacheEngine, "empty|key", &fillWithTheCountedBody, (void*)&countingFill);
        assert(firstBody == null, "an empty fill must answer null");
        CachedBody* secondBody = getOrFillTheCache(cacheEngine, "empty|key", &fillWithTheCountedBody, (void*)&countingFill);
        assert(secondBody == null, "the refilled empty fill must answer null too");
        assert(countingFill.runCount.load(RELAXED) == 2, "both calls must run the fill");

        disposeTheCacheEngine(cacheEngine);
    };
}

// -- the eight-thread single-flight race -------------------------------------------

/* A rendezvous gate: every worker waits here until the whole flock stands
   ready, so the race starts from one line (macOS has no pthread_barrier). */
struct StartGate
{
    thread::Mutex mutex;
    thread::ConditionVariable condition;
    int waiterCount;
    int totalCount;
}

fn void prepareTheStartGate(StartGate* startGate, int totalCount)
{
    startGate.mutex.init()!!;
    startGate.condition.init()!!;
    startGate.waiterCount = 0;
    startGate.totalCount = totalCount;
}

fn void waitAtTheStartGate(StartGate* startGate)
{
    startGate.mutex.lock();
    startGate.waiterCount += 1;
    if (startGate.waiterCount == startGate.totalCount)
    {
        startGate.condition.broadcast()!!;
    }
    while (startGate.waiterCount < startGate.totalCount)
    {
        startGate.condition.wait(&startGate.mutex)!!;
    }
    startGate.mutex.unlock();
}

fn void disposeTheStartGate(StartGate* startGate)
{
    startGate.mutex.destroy();
    startGate.condition.destroy();
}

struct RaceShared
{
    CacheEngine* cacheEngine;
    String keyText;
    String bodyText;
    StartGate* startGate;
    TheTestRunCount fillRunCount;
    TheTestRunCount failureCount;
}

fn String fillTheRaceBody(void* fillContext)
{
    RaceShared* shared = (RaceShared*)fillContext;
    shared.fillRunCount.add(1, RELAXED);
    thread::sleep_ms(RACE_FILL_SLEEP_MILLISECONDS)!!; /* widen the in-flight window */
    return shared.bodyText;
}

fn int runTheRaceWorker(void* argument)
{
    RaceShared* shared = (RaceShared*)argument;
    waitAtTheStartGate(shared.startGate);
    /* A spawned thread carries no temp allocator until it opens one: the
       worker's request pool is explicit here, where a live request would
       already sit inside its own @pool. */
    @pool_init(mem, 1_000_000)
    {
        CachedBody* cachedBody = getOrFillTheCache(shared.cacheEngine, shared.keyText, &fillTheRaceBody, (void*)shared);
        if (cachedBody == null || cachedBody.raw != shared.bodyText)
        {
            shared.failureCount.add(1, RELAXED);
        }
    };
    return 0;
}

fn void probeEightThreadsRaceAndTheFillRunsOnce() @test
{
    CacheEngine* cacheEngine = createTheCacheEngine(64, 60);
    assert(cacheEngine != null, "the engine must create");

    RaceShared shared = {};
    shared.cacheEngine = cacheEngine;
    shared.keyText = "race|one-missing-key";
    shared.bodyText = "the-shared-race-body";
    shared.fillRunCount.store(0, RELAXED);
    shared.failureCount.store(0, RELAXED);
    StartGate startGate;
    prepareTheStartGate(&startGate, RACE_THREAD_COUNT);
    shared.startGate = &startGate;

    thread::Thread[RACE_THREAD_COUNT] workers;
    foreach (&worker : workers)
    {
        worker.create(&runTheRaceWorker, (void*)&shared)!!;
    }
    foreach (&worker : workers)
    {
        worker.join()!!;
    }
    assert(shared.fillRunCount.load(RELAXED) == 1, "the slow fill must run exactly once for the whole flock");
    assert(shared.failureCount.load(RELAXED) == 0, "every worker must receive the shared body");

    disposeTheStartGate(&startGate);
    disposeTheCacheEngine(cacheEngine);
}

// -- time to live ---------------------------------------------------------------

fn void probeTtlExpiryRefillsTheEntry() @test
{
    @pool()
    {
        CacheEngine* cacheEngine = createTheCacheEngine(8, 1); /* one-second time to live */
        assert(cacheEngine != null, "the engine must create");

        CountingFill countingFill = {};
        prepareTheCountingFill(&countingFill, "the-ttl-body");

        CachedBody* filledBody = getOrFillTheCache(cacheEngine, "ttl|key", &fillWithTheCountedBody, (void*)&countingFill);
        checkTheCachedBodyText(filledBody, "the-ttl-body");
        CachedBody* freshHit = getOrFillTheCache(cacheEngine, "ttl|key", &fillWithTheCountedBody, (void*)&countingFill);
        checkTheCachedBodyText(freshHit, "the-ttl-body");
        assert(countingFill.runCount.load(RELAXED) == 1, "the fresh entry must hit");

        thread::sleep_ms(1300)!!; /* the entry is now past its one-second life */

        CachedBody* refilledBody = getOrFillTheCache(cacheEngine, "ttl|key", &fillWithTheCountedBody, (void*)&countingFill);
        checkTheCachedBodyText(refilledBody, "the-ttl-body");
        assert(countingFill.runCount.load(RELAXED) == 2, "the expired entry must refill");

        disposeTheCacheEngine(cacheEngine);
    };
}

// -- the capacity rule -----------------------------------------------------------

fn void probeTheCapEvictsTheOldestEntryWhenNothingIsExpired() @test
{
    @pool()
    {
        CacheEngine* cacheEngine = createTheCacheEngine(2, 60);
        assert(cacheEngine != null, "the engine must create");

        CountingFill firstFill = {};
        CountingFill secondFill = {};
        CountingFill thirdFill = {};
        prepareTheCountingFill(&firstFill, "body-a");
        prepareTheCountingFill(&secondFill, "body-b");
        prepareTheCountingFill(&thirdFill, "body-c");

        /* Fill "a", rest one second, fill "b": distinct expiry times, so the
           oldest entry is unambiguous even inside wall-clock seconds. */
        getOrFillTheCache(cacheEngine, "cap|a", &fillWithTheCountedBody, (void*)&firstFill);
        thread::sleep_ms(1100)!!;
        getOrFillTheCache(cacheEngine, "cap|b", &fillWithTheCountedBody, (void*)&secondFill);
        thread::sleep_ms(1100)!!;
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "cap|a", &fillWithTheCountedBody, (void*)&firstFill), "body-a");
        assert(firstFill.runCount.load(RELAXED) == 1, "a live entry must hit");

        /* The table is at its cap of two; inserting "c" must evict "a", whose
           expiry time is the smallest. */
        getOrFillTheCache(cacheEngine, "cap|c", &fillWithTheCountedBody, (void*)&thirdFill);
        assert(thirdFill.runCount.load(RELAXED) == 1, "the third fill must run at the cap");
        thread::sleep_ms(1100)!!;
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "cap|a", &fillWithTheCountedBody, (void*)&firstFill), "body-a");
        assert(firstFill.runCount.load(RELAXED) == 2, "a was evicted and refilled");

        /* Refilling "a" at the cap must in turn evict "b", the new oldest. */
        thread::sleep_ms(1100)!!;
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "cap|b", &fillWithTheCountedBody, (void*)&secondFill), "body-b");
        assert(secondFill.runCount.load(RELAXED) == 2, "b was evicted and refilled");

        /* The freshest entries answer from the cache. */
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "cap|a", &fillWithTheCountedBody, (void*)&firstFill), "body-a");
        assert(firstFill.runCount.load(RELAXED) == 2, "a must stay cached");
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "cap|c", &fillWithTheCountedBody, (void*)&thirdFill), "body-c");
        assert(thirdFill.runCount.load(RELAXED) == 2, "c went with b's refill");

        disposeTheCacheEngine(cacheEngine);
    };
}

fn void probeTheCapSweepsAnExpiredEntryBeforeAFreshOne() @test
{
    @pool()
    {
        CacheEngine* cacheEngine = createTheCacheEngine(2, 1); /* one-second time to live */
        assert(cacheEngine != null, "the engine must create");

        CountingFill firstFill = {};
        CountingFill secondFill = {};
        CountingFill thirdFill = {};
        prepareTheCountingFill(&firstFill, "body-a");
        prepareTheCountingFill(&secondFill, "body-b");
        prepareTheCountingFill(&thirdFill, "body-c");

        getOrFillTheCache(cacheEngine, "sweep|a", &fillWithTheCountedBody, (void*)&firstFill);
        thread::sleep_ms(1300)!!; /* "a" is expired now, and nothing else exists yet */
        getOrFillTheCache(cacheEngine, "sweep|b", &fillWithTheCountedBody, (void*)&secondFill);

        /* At the cap with one expired ("a") and one fresh ("b") entry: the
           expired one must be the victim, and the fresh one must survive. */
        getOrFillTheCache(cacheEngine, "sweep|c", &fillWithTheCountedBody, (void*)&thirdFill);
        assert(thirdFill.runCount.load(RELAXED) == 1, "the third fill must run at the cap");
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "sweep|b", &fillWithTheCountedBody, (void*)&secondFill), "body-b");
        assert(secondFill.runCount.load(RELAXED) == 1, "fresh b survived");
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "sweep|c", &fillWithTheCountedBody, (void*)&thirdFill), "body-c");
        assert(thirdFill.runCount.load(RELAXED) == 1, "fresh c survived");
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "sweep|a", &fillWithTheCountedBody, (void*)&firstFill), "body-a");
        assert(firstFill.runCount.load(RELAXED) == 2, "expired a was swept");

        disposeTheCacheEngine(cacheEngine);
    };
}

// -- invalidation ------------------------------------------------------------------

fn void probeForgettingTheKeyForcesARefill() @test
{
    @pool()
    {
        CacheEngine* cacheEngine = createTheCacheEngine(8, 60);
        assert(cacheEngine != null, "the engine must create");

        CountingFill countingFill = {};
        prepareTheCountingFill(&countingFill, "the-forgettable-body");

        getOrFillTheCache(cacheEngine, "forget|key", &fillWithTheCountedBody, (void*)&countingFill);
        getOrFillTheCache(cacheEngine, "forget|key", &fillWithTheCountedBody, (void*)&countingFill);
        assert(countingFill.runCount.load(RELAXED) == 1, "the second read must hit");

        forgetTheCacheKey(cacheEngine, "forget|key");
        checkTheCachedBodyText(getOrFillTheCache(cacheEngine, "forget|key", &fillWithTheCountedBody, (void*)&countingFill),
                "the-forgettable-body");
        assert(countingFill.runCount.load(RELAXED) == 2, "the forgotten key must refill");

        /* Null engines and empty keys are accepted and do nothing. */
        forgetTheCacheKey(null, "forget|key");
        forgetTheCacheKey(cacheEngine, "");

        disposeTheCacheEngine(cacheEngine);
    };
}

// -- two engines side by side ---------------------------------------------------------

fn void probeTwoEnginesStaySideBySide() @test
{
    @pool()
    {
        CacheEngine* responseEngine = createTheCacheEngine(4096, 60);
        CacheEngine* epochEngine = createTheCacheEngine(16384, 30);
        assert(responseEngine != null, "the response engine must create");
        assert(epochEngine != null, "the epoch engine must create");

        CountingFill responseFill = {};
        CountingFill epochFill = {};
        prepareTheCountingFill(&responseFill, "the-response-body");
        prepareTheCountingFill(&epochFill, "the-epoch-body");

        /* The same key in both engines: each fills and answers its own body. */
        checkTheCachedBodyText(getOrFillTheCache(responseEngine, "shared|key", &fillWithTheCountedBody, (void*)&responseFill),
                "the-response-body");
        checkTheCachedBodyText(getOrFillTheCache(epochEngine, "shared|key", &fillWithTheCountedBody, (void*)&epochFill),
                "the-epoch-body");
        assert(responseFill.runCount.load(RELAXED) == 1, "the response engine must fill its key");
        assert(epochFill.runCount.load(RELAXED) == 1, "the epoch engine must fill its key");

        checkTheCachedBodyText(getOrFillTheCache(responseEngine, "shared|key", &fillWithTheCountedBody, (void*)&responseFill),
                "the-response-body");
        checkTheCachedBodyText(getOrFillTheCache(epochEngine, "shared|key", &fillWithTheCountedBody, (void*)&epochFill),
                "the-epoch-body");
        assert(responseFill.runCount.load(RELAXED) == 1, "the response engine must hit");
        assert(epochFill.runCount.load(RELAXED) == 1, "the epoch engine must hit");

        disposeTheCacheEngine(responseEngine);
        disposeTheCacheEngine(epochEngine);
    };
}

// -- cache keys and entries -------------------------------------------------------------

fn void probeTheCacheKeyJoinsItsParts() @test
{
    @pool()
    {
        String[3] threePartTexts = { "places", "nearby", "42" };
        String threePartKeyText = createTheCacheKey(&threePartTexts);
        assert(threePartKeyText == "places|nearby|42", "three parts join with the '|' separator");

        String[1] onePartTexts = { "solo" };
        assert(createTheCacheKey(&onePartTexts) == "solo", "one part joins bare");
        String[] noParts = {};
        assert(createTheCacheKey(noParts) == "", "no parts join to the empty key");
    };
}

fn void probeTheCacheEntryCreationAndDisposal() @test
{
    CacheEntry* cacheEntry = createTheCacheEntry("entry|key", "abc");
    assert(cacheEntry != null, "the entry must create");
    disposeTheCacheEntry(cacheEntry);

    assert(createTheCacheEntry("entry|key", "") == null, "an empty body is refused");
    disposeTheCacheEntry(null);
}

// -- the compression policy ------------------------------------------------------------

fn void checkTheBrotliCopyRoundTrips(CachedBody* cachedBody)
{
    assert(cachedBody.brotli.len > 0, "the brotli copy must exist");
    assert(cachedBody.brotli.len < cachedBody.raw.len, "the brotli copy must be strictly smaller");
    char* decompressedBytes = (char*)alloc::malloc(mem, cachedBody.raw.len);
    CULongLong decompressedByteCount = (CULongLong)cachedBody.raw.len;
    CInt decodeResult = brotliDecoderDecompress((CULongLong)cachedBody.brotli.len, (void*)cachedBody.brotli.ptr,
            &decompressedByteCount, (void*)decompressedBytes);
    assert(decodeResult == BROTLI_DECODER_RESULT_SUCCESS, "the brotli copy must decode");
    assert((sz)decompressedByteCount == cachedBody.raw.len, "the decoded length must match the raw length");
    assert(mem::equals(decompressedBytes, (void*)cachedBody.raw.ptr, cachedBody.raw.len), "the decoded bytes must match the raw bytes");
    alloc::free(mem, decompressedBytes);
}

fn void probeTheCompressionPolicyOnBigAndSmallBodies() @test
{
    @pool()
    {
        CacheEngine* cacheEngine = createTheCacheEngine(8, 60);
        assert(cacheEngine != null, "the engine must create");

        /* A compressible body of exactly the policy threshold or more gets a
           brotli copy; the copy decodes back to the raw bytes. */
        char* compressibleBytes = (char*)mem::tmalloc(POLICY_COMPRESSIBLE_BYTE_COUNT);
        mem::set(compressibleBytes, 'x', POLICY_COMPRESSIBLE_BYTE_COUNT);
        CacheEntry* compressibleEntry = createTheCacheEntry("policy|big", (String)compressibleBytes[:POLICY_COMPRESSIBLE_BYTE_COUNT]);
        assert(compressibleEntry != null, "the compressible entry must create");
        disposeTheCacheEntry(compressibleEntry);

        /* The policy check runs through the engine, whose cached body carries
           the brotli copy a caller would actually receive. */
        CountingFill bigFill = {};
        prepareTheCountingFill(&bigFill, (String)compressibleBytes[:POLICY_COMPRESSIBLE_BYTE_COUNT]);
        CachedBody* bigBody = getOrFillTheCache(cacheEngine, "policy|big", &fillWithTheCountedBody, (void*)&bigFill);
        assert(bigBody != null, "the big body must fill");
        checkTheBrotliCopyRoundTrips(bigBody);

        /* One byte under the threshold: no brotli copy, the raw bytes alone. */
        char* smallBodyBytes = (char*)mem::tmalloc(POLICY_SMALL_BODY_BYTE_COUNT);
        mem::set(smallBodyBytes, 'x', POLICY_SMALL_BODY_BYTE_COUNT);
        CountingFill smallFill = {};
        prepareTheCountingFill(&smallFill, (String)smallBodyBytes[:POLICY_SMALL_BODY_BYTE_COUNT]);
        CachedBody* smallBody = getOrFillTheCache(cacheEngine, "policy|small", &fillWithTheCountedBody, (void*)&smallFill);
        assert(smallBody != null, "the small body must fill");
        assert(smallBody.brotli.len == 0, "a body under the threshold must carry no brotli bytes");
        assert(smallBody.raw.len == POLICY_SMALL_BODY_BYTE_COUNT, "the small body must keep its raw length");

        /* Incompressible bytes above the threshold: the compressed form is not
           smaller, so no brotli copy is kept. */
        char* randomBytes = (char*)mem::tmalloc(POLICY_RANDOM_BODY_BYTE_COUNT);
        assert(fillWithTheRandomBytes(randomBytes, POLICY_RANDOM_BODY_BYTE_COUNT), "the random body must fill from urandom");
        CountingFill randomFill = {};
        prepareTheCountingFill(&randomFill, (String)randomBytes[:POLICY_RANDOM_BODY_BYTE_COUNT]);
        CachedBody* randomBody = getOrFillTheCache(cacheEngine, "policy|random", &fillWithTheCountedBody, (void*)&randomFill);
        assert(randomBody != null, "the random body must fill");
        assert(randomBody.brotli.len == 0, "an incompressible body must carry no brotli bytes");

        disposeTheCacheEngine(cacheEngine);
    };
}
