# moka_c3

High-throughput, 128-shard concurrent TTL cache for [C3](https://c3-lang.org) (`0.8.x`) with single-flight request coalescing, optional byte-budget eviction, reader-counted tombstone reclamation, pre-compressed Brotli body twins, and Lean 4 formal proofs ([`proofs/`](./proofs/README.md)).

```
get_or_fill_the_cache(engine, key, fill_fn, ctx)
  ├── cache hit   ─► borrow reader-counted CachedBody* under shard lock
  ├── in flight   ─► wait on leader's condition variable; share result
  └── cache miss  ─► unlock shard ─► run fill_fn once ─► Brotli-compress (>= 1 KiB) ─► store & broadcast
  always finish with release_the_cache_body(body)
```

- **128-shard concurrency (`DashMap`)**: Shards keyed by hash, each protected by its own mutex (`~41 ns` per hit across shards on Apple M3 Max).
- **Single-flight fills**: Fills never execute while holding a shard lock; concurrent misses on the same key run `fill_fn` once and share the result.
- **Safe reader-counted reclamation**: Retired entries wait in a tombstone grace queue (`5s`) and are never freed while any caller holds an active `CachedBody*` view.
- **Byte budget + capacity cap**: Optional total byte cap (`raw + brotli`) across all shards in addition to entry limits and TTL expiration.
- **Pre-compressed Brotli twins**: Entries `>= 1024` bytes automatically store a Brotli copy (quality `5`) when smaller, plus an ephemeral quality-`1` encoder for uncached per-request payloads.

---

## Download & Install

### 1. System Dependency (`brotli`)

- **macOS (Homebrew)**: `brew install brotli`
- **Ubuntu / Debian**: `sudo apt install libbrotli-dev`
- **Fedora / RHEL**: `sudo dnf install brotli-devel`

### 2. Option A — Add to your C3 project (prebuilt `.c3l` package)

Download [`moka_c3.c3l`](https://github.com/enriquesouza/moka_c3/releases/download/v0.1.0/moka_c3.c3l) into your project's `lib/` folder:

```sh
mkdir -p lib
curl -fSL https://github.com/enriquesouza/moka_c3/releases/download/v0.1.0/moka_c3.c3l -o lib/moka_c3.c3l
```

Add `moka_c3` and the Brotli C libraries (`brotlienc`, `brotlidec`) to your application's `project.json`:

```json
{
  "dependency-search-paths": [ "lib" ],
  "dependencies": [ "moka_c3" ],
  "linked-libraries": [ "brotlienc", "brotlidec" ],
  "linker-search-paths": [ "/opt/homebrew/opt/brotli/lib" ],
  "link-args": [ "-Wl,-rpath,/opt/homebrew/opt/brotli/lib" ]
}
```

> On macOS Intel use `/usr/local/opt/brotli/lib`. On Linux, Brotli is usually on standard system library paths so `linker-search-paths` and `link-args` can be omitted.

### 2. Option B — Build from source

```sh
git clone https://github.com/enriquesouza/moka_c3
cd moka_c3

c3c build                  # Outputs build/moka_c3.c3l (default target)
c3c build moka_c3_static   # Outputs build/moka_c3_static.a
c3c test                   # Runs all 39 probes & Lean conformance tests
c3c benchmark bench        # Runs -O3 native benchmarks
```

---

## Quick Start

```c3
module example;

import moka;
import std::io;

fn String render_catalog(void* ctx)
{
	(void)ctx;
	// In production, return a static literal or allocator-managed String that
	// lives as long as your fill needs; the cache copies raw bytes on store.
	return "{\"status\":\"ok\",\"items\":[1,2,3]}";
}

fn void main()
{
	// Max 4,096 entries, 60-second TTL, 64 MiB byte budget
	CacheEngine* cache = moka::create_the_cache_engine_with_byte_budget(4096, 60, 64 * 1024 * 1024);
	if (cache == null)
	{
		return;
	}
	defer moka::dispose_the_cache_engine(cache);

	@pool()
	{
		String key = moka::create_the_cache_key({ "catalog", "v1", "en" });
		CachedBody* body = moka::get_or_fill_the_cache(cache, key, &render_catalog, null);
		if (body != null)
		{
			io::printfn("raw=%d bytes, brotli=%d bytes", body.raw.len, body.brotli.len);
			// Always release the borrowed view when finished reading body.raw / body.brotli
			moka::release_the_cache_body(body);
		}
	};
}
```

> **Ownership note:** Call `get_or_fill_the_cache` inside an `@pool()` scope (`CachedBody` is allocated on `tmem`) and **always** call `release_the_cache_body(body)` after you finish reading `body.raw` or `body.brotli`. Never read the view after releasing it.

---

## Implementation Examples

### 1. Invalidation on write (`forget` vs `flush`)

`forget_the_cache_key` and `flush_the_whole_cache` advance an internal generation counter so any fill that was already running before the invalidation completes for its waiting callers **without** writing stale data back into the cache:

```c3
// Evict a single item after updating it in the database
String key = moka::create_the_cache_key({ "item", "42" });
moka::forget_the_cache_key(cache, key);

// Clear every cached entry while keeping the engine alive
moka::flush_the_whole_cache(cache);

// Inspect current entry count (for metrics/health endpoints)
long live_entries = moka::count_the_live_cache_entries(cache);
```

### 2. Ephemeral per-request Brotli compression

For uncached responses (such as user-specific payloads), compress per request with Brotli quality `1` / window `20` only when the client accepts `br`, the body is at least `2048` bytes, and compression actually shrinks it:

```c3
import moka;

fn void build_response(String dynamic_json, bool client_accepts_brotli)
{
	@pool()
	{
		CompressedBody body = moka::compress_the_ephemeral_body(tmem, dynamic_json, client_accepts_brotli);
		if (body.is_brotli)
		{
			// Send body.bytes with `Content-Encoding: br`
		}
		else
		{
			// Send body.bytes uncompressed
		}
	};
}
```

To force one-shot compression with quality `5`, call `char[]? compressed = moka::compress_the_bytes_with_brotli(tmem, raw_bytes);` (raises `BROTLI_NOT_SMALLER` if compression does not save bytes).

### 3. Using `DashMap` directly

`DashMap` provides a standalone sharded lock-striped hash map (`moka::dashmap`):

```c3
import moka;

DashMap{String, long, 128} counters;
if (@ok(counters.init(mem)))
{
	defer counters.free();
	Shard{String, long}* shard = counters.shard("requests");
	shard.mutex.lock();
	shard.table["requests"] = 1;
	shard.mutex.unlock();
}
```

---

## API Reference

| Function | Description |
| --- | --- |
| `create_the_cache_engine(max_entries, ttl_sec)` | Creates a TTL + capacity cache (`null` on invalid args) |
| `create_the_cache_engine_with_byte_budget(max_entries, ttl_sec, max_bytes)` | Adds a global byte budget (`raw + brotli`) across all shards |
| `dispose_the_cache_engine(engine)` | Frees all entries, in-flight records, and tombstones (null-safe) |
| `get_or_fill_the_cache(engine, key, fill_fn, ctx)` | Single-flight lookup/fill returning a reader-counted `CachedBody*` |
| `release_the_cache_body(body)` | Decrements reader count and frees retired entry when last reader exits |
| `forget_the_cache_key(engine, key)` | Removes `key` and advances generation so stale fills don't store |
| `flush_the_whole_cache(engine)` | Clears all entries and advances generation; engine remains usable |
| `count_the_live_cache_entries(engine)` | Returns current live entry count (`0` for `null`) |
| `create_the_cache_key(parts)` | Joins key components with `"\|"` in `tmem` |
| `compress_the_ephemeral_body(alloc, raw, wants_brotli)` | Fast per-request Brotli compression (quality 1, `>= 2048` bytes) |
| `compress_the_bytes_with_brotli(alloc, bytes)` | Standard Brotli compression (quality 5); fails with `BROTLI_NOT_SMALLER` if larger |

---

## Benchmarks

Measured on Apple M3 Max (16 cores, macOS arm64), `c3c 0.8.6` (LLVM 23.1.2), `-O3` (`c3c benchmark bench --benchmark-csv-report`):

| Benchmark | Iterations | Avg Latency | StdDev | Throughput |
| --- | ---: | ---: | ---: | ---: |
| `cache_hit_hot` | 50,000 | 49 ns | 16 ns | ~20.4M ops/s |
| `cache_hit_64_keys_cycling` | 50,000 | 41 ns | 13 ns | ~24.4M ops/s |
| `cache_miss_fill_1kb` | 2,000 | 17.19 us | 2.88 us | ~58.2k ops/s |
| `brotli_compress_4kb_json` | 2,000 | 21.64 us | 6.74 us | ~46.2k ops/s |
| `ephemeral_compress_4kb_json` | 5,000 | 6.27 us | 1.03 us | ~160k ops/s |

---

## Formal Verification

TTL expiration, byte-budget accounting, bounded clock eviction, generation invalidation, single-flight coalescing, and tombstone safety invariants are formally proven in Lean 4 (`v4.36.0`, core Lean only, `0 sorry` / `0 axiom`) with **75 public (98 total) theorems** and **1,238 conformance vectors** in [`proofs/`](./proofs/README.md):

```sh
cd proofs && lake build && lake exe gen_vectors
```

---

## License

MIT — see [LICENSE](./LICENSE).
