# moka_c3

**Moka-style TTL cache for C3** — a 128-shard single-flight cache with a time
to live, tombstone grace and brotli body twins. Compiled and tested with
c3c 0.8.x.

```
MokaC3 ── get_or_fill_the_cache(engine, "key", fill, ctx)
          1. hit?      → borrowed view, one reader charged under the shard lock
          2. waiting?  → sleep on the leader's condvar, share the result
          3. leader?   → register in-flight, unlock, fill, compress once, store
                        only while the generation and the budget still take it
          then         release_the_cache_body(body) after the last read
```

## The port story

`moka_c3` is the C3 port of a C twin (`cache_engine.c`, `compression.c`,
`dashmap.c`), which itself followed the discipline of the Rust [moka] cache:
reads spread over shards, fills never run under the lock, eviction does
bounded work, and compression is paid once per fill — never per request.

What the engine does, mechanically:

- **128 shards.** One `DashMap{String, Slot, 128}`: each shard is a
  `std::collections::map::HashMap` behind its own `Mutex`. A key lands in
  `key.hash() % 128`. Contention spreads; a get-then-set critical section
  holds exactly one shard lock. One hot key always lands on one shard, so
  the shard count never spreads a single hot key: measured on an M3 Max,
  one key costs 41 ns per hit alone and 97 to 148 ns per hit with 16 to
  1024 threads hammering it, with 16, 128 and 512 shards alike (7 to 10
  million hits per second on that one lock).
- **Single-flight fills, never under the lock.** On a miss, the caller that
  arrives first becomes the leader: it registers an `InFlight` record under
  the shard lock, then **unlocks and fills**. Concurrent callers for the same
  key increment `waiters` and sleep on the leader's condition variable. When
  the fill lands, the leader stores the entry, flips `done`, broadcasts, and
  every waiter wakes, re-looks-up, and shares the body. The fill runs
  exactly once (the test suite races 8 threads at one missing key with a
  150 ms slow fill to prove it).
- **Tombstone grace with a reader count.** An expired or replaced entry is
  not freed at its eviction point: it is retired into a tomb list with
  `retireAt = now + 5s`, and only a sweep one second later (at the
  earliest) actually frees it — and never an entry a reader still holds.
  Every view `get_or_fill_the_cache` hands out (hits, waiters and the
  leader alike) charges one reader on its owner entry under the shard
  lock; the sweep skips tombs whose reader count is above zero, and the
  last `release_the_cache_body` on a retired entry frees it on the spot.
  The caller must call `release_the_cache_body` after its last read of the
  view — that, not the grace period, is what keeps the bytes alive.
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
- **Ephemeral bodies — the one case with nothing to cache.** A body that is
  composed per request (a per-request token inside it, like a boot
  payload) has no fill to pay for, so it cannot carry a brotli twin.
  `compress_the_ephemeral_body` compresses it per request, only when the
  caller accepts brotli, only from `EPHEMERAL_COMPRESS_MIN_BYTES` (2048)
  up, and only while the copy is strictly smaller; it answers the very
  slice given in every other case. It uses a cheaper profile than the
  cached twin — quality 1, window 20 — and writes the copy into the
  allocator the caller hands in (the request arena), so the copy dies with
  the request. Measured in process on an M3 Max, a 684,786-byte boot body
  costs 0.92 ms and comes back as 89,520 bytes; the same body costs
  2.36 ms at quality 4 (78,123 bytes) and 3.83 ms at the cached twin's
  quality 5 (73,781 bytes), which is why the per-request profile is the
  cheapest one: 2.6 times less CPU for 15 percent more bytes, and 3.6
  times more requests per second in a 512-connection saturation.
- **Byte budget on top of the entry cap.** `create_the_cache_engine_with_byte_budget`
  takes an entry cap, a TTL and a byte budget: an entry is stored only if
  `raw + brotli` fits what the budget still has, otherwise the oldest
  entries are evicted until it fits, and an entry bigger than the whole
  budget is never stored (it still answers the request that filled it).
  The byte count is charged at store time and uncharged at detach, at
  flush and on every replacement, across all 128 shards.
  `create_the_cache_engine(n, ttl)` stays byte-unlimited.
- **Flush, forget, generation.** `forget_the_cache_key` drops one entry
  (call it after your store's commit); `flush_the_whole_cache` drops
  everything while the engine, its capacity and TTL survive; both advance
  a generation, so a fill that started under an older generation still
  answers the caller that is waiting for it but never stores its finished
  entry — invalidation wins over a fill in flight.
  `count_the_live_cache_entries` answers the live count for metrics.

The `dashmap` module ships inside this library: it is the ONE sharded
concurrent map (`Shard`, `DashMap`) with per-key `shard()` selection and
`lock_all`/`unlock_all` for the whole-table walks (dispose, flush, the
capacity sweep).

## Decoupling — the owner law

The engine is **generic**: a `String` key to a reader-counted
`CachedBody{raw, brotli, entry}` byte cache with a TTL, single-flight
fills, tombstones and a bounded sweep.
It carries **zero business strings** — no domain vocabulary anywhere in
`src/`. Callers build their own keys with `create_the_cache_key` and bring
their own fills (`FillFn = fn String(void*)`). It is an engine only; what
you cache is your business.

## The doors (public API)

The C-law doors are free functions taking the engine or entry pointer: the
C doors accept `nullptr`, and a C3 `&self` receiver traps on null before
any guard could run, so the method form cannot carry that contract. Every
door accepts a null engine where it makes sense and does nothing.

| Door | What it answers |
|---|---|
| `create_the_cache_engine(max_entries, ttl_sec)` | the engine, or null on impossible arguments; no byte limit |
| `create_the_cache_engine_with_byte_budget(maximum_entry_count, ttl_seconds, maximum_byte_count)` | the engine with a byte budget on top of the entry cap, or null on impossible arguments (a zero byte budget included) |
| `dispose_the_cache_engine(cache_engine)` | frees every entry, flight and tomb; accepts null |
| `get_or_fill_the_cache(cache_engine, key_text, fill_fn, ctx)` | the single-flight get-or-fill; a borrowed, reader-counted `CachedBody*` |
| `release_the_cache_body(body)` | drops one reader on the body's owner entry; frees a retired entry when the last reader leaves; accepts null; the caller must not read `raw`/`brotli` afterwards |
| `forget_the_cache_key(cache_engine, key_text)` | drops one key and advances the generation; next read refills |
| `flush_the_whole_cache(cache_engine)` | drops every entry, advances the generation; engine survives |
| `count_the_live_cache_entries(cache_engine)` | live entry count, 0 for null |
| `create_the_cache_key(parts)` | joins key parts with `\|` |
| `create_the_cache_entry(key, raw)` | an owned entry (heap copies + brotli twin), or `EMPTY_CACHE_BODY~` for an empty body |
| `dispose_the_cache_entry(cache_entry)` | the ONE disposer of `CacheEntry`; accepts null |
| `compress_the_bytes_with_brotli(allocator, input_bytes)` | `char[]?` — allocator-owned smaller bytes, or `BROTLI_INVALID_INPUT` / `BROTLI_COMPRESSION_FAILED` / `BROTLI_NOT_SMALLER` |
| `compress_the_ephemeral_body(allocator, raw_bytes, wants_brotli)` | a `CompressedBody`: the brotli copy from that allocator when accepted and smaller, else the very slice given |

Plus the map itself: `DashMap.init/free/shard/lock_all/unlock_all` on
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
    ├── cache_engine_test.c3   module moka — 22 probes
    └── compression_test.c3    module moka —  9 probes
```

One deliberate choice: the library ships a **flat module, `moka`** — engine,
compression and dashmap all live in it, so the engine reaches the map without
an import and consumers `import moka;` once. (The original twin carried
`moka::collections::dashmap` as a nested module; the flat module is simpler
and is documented here rather than silently changed.)

## Build, dependencies, and test

Prerequisites: [c3c](https://github.com/c3lang/c3c) `0.8.x` and system `brotli`:

- **macOS (Homebrew)**: `brew install brotli`
- **Ubuntu / Debian**: `sudo apt install libbrotli-dev`
- **Fedora / RHEL**: `sudo dnf install brotli-devel`

```sh
c3c build                  # → build/moka_c3.c3l   (source-lib, the default target)
c3c build moka_c3_static   # → build/moka_c3_static.a
c3c test                   # → 39 tests (31 probes + 8 Lean conformance tests)
c3c benchmark bench        # → -O3 native benchmark suite
```

`project.json` configures `linker-search-paths` and `-Wl,-rpath` for `/opt/homebrew/opt/brotli/lib` (Homebrew Apple Silicon). On macOS Intel (`/usr/local/opt/brotli/lib`) or Linux (standard system linker paths), update or remove `linker-search-paths` and `link-args` in `project.json` accordingly.

## Benchmarks

Measured on Apple M3 Max (16 cores, macOS arm64), `c3c 0.8.6` (LLVM 23.1.2), `-O3` (`c3c benchmark bench --benchmark-csv-report`):

| Benchmark | Iterations | Avg Latency | StdDev | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `cache_hit_hot` | 50,000 | 49 ns | 16 ns | ~20.4M ops/s |
| `cache_hit_64_keys_cycling` | 50,000 | 41 ns | 13 ns | ~24.4M ops/s |
| `cache_miss_fill_1kb` | 2,000 | 17.19 us | 2.88 us | ~58.2k ops/s |
| `brotli_compress_4kb_json` | 2,000 | 21.64 us | 6.74 us | ~46.2k ops/s |
| `ephemeral_compress_4kb_json` | 5,000 | 6.27 us | 1.03 us | ~160k ops/s |

## Using it as a dependency

Copy `build/moka_c3.c3l` into your project's `lib/`, add `"moka_c3"` to your
`dependencies`, and link brotli the same way (`linked-libraries` +
`linker-search-paths` + rpath). Then:

```c3
import moka;

fn String render_the_slow_thing(void* ctx) { ... } // your fill

fn void example()
{
    @pool()
    {
        CacheEngine* cache = create_the_cache_engine_with_byte_budget(4096, 60, 512_000_000);
        CachedBody* body = get_or_fill_the_cache(cache, "the|thing|42",
                &render_the_slow_thing, null);
        // body.raw and body.brotli stay good until release_the_cache_body
        release_the_cache_body(body);
        dispose_the_cache_engine(cache);
    };
}
```

The `CachedBody*` view is borrowed and reader-counted: on a hit the slices
are engine memory, on a miss they are the fill's own memory, and either way
the view holds one reader on its owner entry, so the sweep never frees the
bytes under it. Call `release_the_cache_body(body)` after the last read —
at the end of the response's send, or at the end of the caller's own use —
and never touch `body.raw`/`body.brotli` afterwards. The view struct itself
dies with the request pool (it is `tnew`'d inside your `@pool` scope).

## Tests

31 probes: 20 ported whole from the C twin's munit suites, 4 for the
ephemeral door, and 7 for the borrowed-reader, invalidation-generation and
byte-budget contracts.

- a live reader keeps the retired entry until the release (the sweep never
  frees a tomb with a reader, the last `release_the_cache_body` frees it)
- the release door tolerates null and a live entry (views charge readers, a
  released live entry stays cached)
- a forget during a fill keeps the result out (the overtaken leader still
  answers its caller, the engine stays empty, the key refills)
- byte-budget creation refuses impossible values
- the byte budget evicts the oldest entry to fit
- an entry bigger than the whole budget is never stored
- the byte count tracks the forget, the flush and the refill
- an ephemeral body is brotli when the caller accepts it (decoded back as
  the check, and freed with the allocator it was asked from)
- an ephemeral body stays raw when the caller refuses brotli
- an ephemeral body stays raw below the 2048-byte minimum and is
  compressed at it
- an incompressible ephemeral body stays raw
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
