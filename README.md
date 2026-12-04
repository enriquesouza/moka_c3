# moka_c3

**Moka-style TTL cache for C3** — a 16-shard single-flight cache with a time
to live, tombstone grace and brotli body twins. Compiled and tested with
c3c 0.8.x.

```
MokaC3 ── getOrFillTheCache(engine, "key", fill, ctx)
          1. hit?      → borrowed view, no lock taken beyond the shard read
          2. waiting?  → sleep on the leader's condvar, share the result
          3. leader?   → register in-flight, unlock, fill, compress once, store
```

## The port story

`moka_c3` is the C3 port of a C twin (`cache_engine.c`, `compression.c`,
`dashmap.c`), which itself followed the discipline of the Rust [moka] cache:
reads spread over shards, fills never run under the lock, eviction does
bounded work, and compression is paid once per fill — never per request.

What the engine does, mechanically:

- **16 shards.** One `DashMap{String, Slot, 16}`: each shard is a
  `std::collections::map::HashMap` behind its own `Mutex`. A key lands in
  `key.hash() % 16`. Contention spreads; a get-then-set critical section
  holds exactly one shard lock.
- **Single-flight fills, never under the lock.** On a miss, the caller that
  arrives first becomes the leader: it registers an `InFlight` record under
  the shard lock, then **unlocks and fills**. Concurrent callers for the same
  key increment `waiters` and sleep on the leader's condition variable. When
  the fill lands, the leader stores the entry, flips `done`, broadcasts, and
  every waiter wakes, re-looks-up, and shares the body. The fill runs
  exactly once (the test suite races 8 threads at one missing key with a
  150 ms slow fill to prove it).
- **Tombstone grace — 5 seconds.** An expired or replaced entry is not freed
  at its eviction point: it is retired into a tomb list with
  `retireAt = now + 5s`, and only a sweep one second later (at the
  earliest) actually frees it. Views borrowed from the cache stay readable
  through the request's send even if the entry was evicted in between.
- **Bounded sweep.** Eviction at the capacity cap scans at most
  `SWEEP_WINDOW = 64` live entries per call, rotating a cursor across the
  shards. An expired entry is the victim whenever one is in the window;
  otherwise the entry with the smallest `expiresAt` loses.
- **Brotli twins above `COMPRESS_MIN_BYTES` (1024).** A body of 1024 bytes
  or more is compressed **once, at fill time** — quality 5, window 22,
  pinned to the Rust ground truth — and the entry carries both bytes. The
  compressed form is kept only when it is strictly smaller; otherwise the
  raw bytes stand alone. Compressing per response would cap a one-core box
  at a fraction of its throughput; per-fill compression amortizes it away.
- **Flush, forget, count.** `forgetTheCacheKey` drops one entry (call it
  after your store's commit); `flushTheWholeCache` drops everything while
  the engine, its capacity and TTL survive (a fill already running may
  store its finished entry after the flush — fresh data by definition);
  `countTheLiveCacheEntries` answers the live count for metrics.

The `dashmap` module ships inside this library: it is the ONE sharded
concurrent map (`Shard`, `DashMap`) with per-key `shard()` selection and
`lockAll`/`unlockAll` for the whole-table walks (dispose, flush, the
capacity sweep).

## Desacoplamento — the owner law

The engine is **generic**: a `String` key to a `CachedBody{raw, brotli}`
byte cache with a TTL, single-flight fills, tombstones and a bounded sweep.
It carries **zero business strings** — no domain vocabulary anywhere in
`src/`. Callers build their own keys with `createTheCacheKey` and bring
their own fills (`FillFn = fn String(void*)`). It is an engine only; what
you cache is your business.

## The doors (public API)

The C-law doors are free functions taking the engine or entry pointer: the
C doors accept `nullptr`, and a C3 `&self` receiver traps on null before
any guard could run, so the method form cannot carry that contract. Every
door accepts a null engine where it makes sense and does nothing.

| Door | What it answers |
|---|---|
| `createTheCacheEngine(maxEntries, ttlSec)` | the engine, or null on impossible arguments |
| `disposeTheCacheEngine(engine)` | frees every entry, flight and tomb; accepts null |
| `getOrFillTheCache(engine, key, fillFn, ctx)` | the single-flight get-or-fill; a borrowed `CachedBody*` |
| `forgetTheCacheKey(engine, key)` | drops one key; next read refills |
| `flushTheWholeCache(engine)` | drops every entry; engine survives |
| `countTheLiveCacheEntries(engine)` | live entry count, 0 for null |
| `createTheCacheKey(parts[])` | joins key parts with `\|` |
| `createTheCacheEntry(key, raw)` | an owned entry (heap copies + brotli twin), or null for an empty body |
| `disposeTheCacheEntry(entry)` | the ONE disposer of `CacheEntry`; accepts null |
| `compressTheBytesWithBrotli(bytes, len, *outLen)` | heap-owned smaller bytes, or null (empty / failed / not smaller) |

Plus the map itself: `DashMap.init/free/shard/lockAll/unlockAll` on
`DashMap{Key, Value, SHARD_COUNT}`.

## Layout and module

```
moka_c3/
├── project.json
├── src/
│   ├── cache_engine.c3    module moka   — the engine
│   ├── compression.c3     module moka   — the ONE brotli home (FFI externs)
│   └── dashmap.c3         module moka   — the sharded concurrent map
└── test/
    ├── cache_engine_test.c3   module moka — 12 probes
    └── compression_test.c3    module moka —  4 probes
```

One deliberate choice: the library ships a **flat module, `moka`** — engine,
compression and dashmap all live in it, so the engine reaches the map without
an import and consumers `import moka;` once. (The original twin carried
`moka::collections::dashmap` as a nested module; the flat module is simpler
and is documented here rather than silently changed.)

## Build and test

Prerequisites: [c3c](https://github.com/c3lang/c3c) 0.8.x and brotli
(`brew install brotli` on macOS — the paths below are the Homebrew Apple
Silicon ones; adjust `project.json` if yours differ).

```sh
c3c build          # → build/moka_c3.c3l   (source-lib, the default target)
c3c build moka_c3_static   # → build/moka_c3_static.a
c3c test           # → 16 tests, including the 8-thread single-flight race
```

`project.json` links `brotlienc` + `brotlidec` from
`/opt/homebrew/opt/brotli/lib` with an rpath link-arg, so the test binary
and the static library run without `DYLD_LIBRARY_PATH`.

## Using it as a dependency

Copy `build/moka_c3.c3l` into your project's `lib/`, add `"moka_c3"` to your
`dependencies`, and link brotli the same way (`linked-libraries` +
`linker-search-paths` + rpath). Then:

```c3
import moka;

fn String renderTheSlowThing(void* ctx) { ... } // your fill

fn void example()
{
    @pool()
    {
        CacheEngine* cache = createTheCacheEngine(4096, 60);
        CachedBody* body = getOrFillTheCache(cache, "the|thing|42",
                &renderTheSlowThing, null);
        // body.raw and body.brotli are good through the request's send
        disposeTheCacheEngine(cache);
    };
}
```

The `CachedBody*` view is borrowed: on a hit the slices are engine memory
kept readable by the tombstone grace; on a miss they are the fill's own
memory. Either way the view is good through the request's send, and the
view struct itself dies with the request pool (it is `tnew`'d inside your
`@pool` scope).

## Tests

16 probes ported whole from the C twin's munit suites:

- engine creation refuses impossible values
- get-or-fill runs the fill once and then hits
- an empty fill is never stored
- **8 threads race one missing key — the fill runs exactly once, every
  thread receives the body** (a start-gate rendezvous + 150 ms fill)
- TTL expiry refills the entry
- the cap evicts the oldest entry when nothing is expired
- the cap sweeps an expired entry before a fresh one
- forgetting the key forces a refill
- two engines stay side by side
- the cache key joins its parts
- the cache entry creation and disposal
- the compression policy on big and small bodies (brotli twin above 1024,
  decoded back as the check)
- a compressible body round-trips through the brotli decoder
- nil and empty inputs give null
- incompressible input is refused
- the result is strictly smaller at the policy threshold

## License

MIT — see [LICENSE](LICENSE).

[moka]: https://github.com/moka-rs/moka
