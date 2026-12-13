# Formal Verification of `moka_c3` (`MokaSpec`, Lean 4 `v4.36.0`)

Because C3 has no Aeneas translator, `MokaSpec` verifies `moka_c3` using core Lean 4 (`v4.36.0`, zero Mathlib, zero `sorry`) in four steps:

1. Each rule and state transition gets a hand-written, executable **Lean model** matching the C3 code.
2. A **declarative spec** states what the rule or invariant must satisfy, and **theorems** (`0 sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `partial`) prove the model meets it.
3. Each module generates **conformance vectors** (curated adversarial cases, boundary sweeps, and bounded exhaustive enumeration) into `../test/lean_*_conformance_test.c3`.
4. `c3c test` runs those vectors and state-transition checks against the real C3 functions compiled with `libbrotli`.

## Modules

| Module | Functions Modeled | Theorems (`^theorem\|^lemma`) | Vectors | Key Guarantees |
|---|---|---|---|---|
| [MokaSpec/Emit.lean](MokaSpec/Emit.lean) | C3 literal emitter | 0 | 0 | Byte-exact C3 string, bool, and `long` (`szMin`) escaping |
| [MokaSpec/Policies.lean](MokaSpec/Policies.lean) | `create_the_cache_key`, `exceeds_the_byte_budget`, `needs_the_eviction_for`, `create_the_cache_engine`, `create_the_cache_engine_with_byte_budget`, `add_duration_saturating`, `lookup_fresh` expiry predicate, `compress_the_bytes_with_brotli`, `create_the_cache_entry`, `compress_the_ephemeral_body`, `evict_one` | 50 | 1226 | Key usability (`parts.length ≥ 2 → len ≥ 1`), empty-key kernel characterization, domain separation for pipe-free parts; overflow-free `sz` budget predicates for all `0 ≤ raw, brotli, maxBytes ≤ szMax`; constructor bounds & saturating `Clock` monotonicity (no wrap); cached (`>=1024`, q=5, w=22, no leak on `realloc` fail) and ephemeral (`>=2048`, q=1, w=20, zero-alloc slice identity, round-trip soundness); deterministic first-match 64-entry circular CLOCK eviction and sharded `InFlight`-skipping equivalence |
| [MokaSpec/EngineState.lean](MokaSpec/EngineState.lean) | `CacheState` (`lookup_fresh`, `detach_entry`, `evict_one`, eviction `while` loop, `put_entry`, `get_or_fill_the_cache` insert/generation gate, `forget_the_cache_key`, `flush_the_whole_cache`), `EntryLifecycle` (`acquire_the_view`, `retire`, `release_the_cache_body`, tombstone sweep) | 25 | 12 (+ sharded/race probes) | `evict_one` strictly decrements `count` by 1 and `byte_count` by victim bytes; eviction loop terminates in `≤ count` steps; `count ≤ max_entries` and `(max_bytes = 0 ∨ byte_count ≤ max_bytes)` hold across all transitions; stale fills neither evict nor insert; `release_the_cache_body` is idempotent on double release (no reader underflow), `dispose_the_cache_entry` runs only at `readers == 0` with single-free `tomb_listed` ownership, and `retire_at` never wraps `Clock` |
| **Total** | — | **75** | **1238** | — |

## C3 Bugs Found & Fixed

1. **`CacheEngine.needs_the_eviction_for` & `exceeds_the_byte_budget` signed 64-bit `sz` overflow** ([src/cache_engine.c3](../src/cache_engine.c3)): `byte_count + e.buffer_byte_count() > max_bytes` and `raw.len + brotli.len` could overflow `sz` when `max_bytes > sz::max / 2` or `raw.len + brotli.len > sz::max` (e.g., `max_bytes = sz::max, byte_count = sz::max, raw_len = 1, brotli_len = 0`), wrapping negative and bypassing eviction/budget checks. Fixed using overflow-safe subtraction (`brotli.len > max_bytes - raw.len` and `byte_count > max_bytes - entry_bytes`).
2. **Unbounded `ttl_sec` & signed `Clock` addition overflow** ([src/cache_engine.c3](../src/cache_engine.c3)): `create_the_cache_engine` and `create_the_cache_engine_with_byte_budget` did not cap `ttl_sec` (`ttl_sec > long::max / 1_000_000` panicked in `time::sec(@require)` or wrapped negative, and `> long::max / 1_000_000_000` saturated `Duration.to_nano()`), and `clock::now() + span` used signed `NanoDuration` addition that could overflow/wrap `Clock`. Fixed by enforcing `1 <= ttl_sec <= MAX_TTL_SECONDS` (`long::max / 1_000_000_000`), checking `<= 0` for capacities/budgets, and adding `add_duration_saturating` (`ulong` saturation at `ulong::max`) in `put_entry` and `retire`.
3. **Unlocked TOCTOU budget check & stale-fill eviction in `get_or_fill_the_cache`** ([src/cache_engine.c3](../src/cache_engine.c3)): `needs_the_eviction_for` was checked without `map.lock_all()`, allowing concurrent shard fills to overshoot `max_entries`/`max_bytes`, and `evict_one()` ran before checking `generation == fill_generation`. Fixed by acquiring `map.lock_all()` before checking generation and running the eviction loop + `put_entry`.
4. **`release_the_cache_body` double-release underflow & sweep UAF race** ([src/cache_engine.c3](../src/cache_engine.c3)): `readers.sub(1)` ran outside `tomb_lock` before inspecting `owned_entry.tomb_listed` (racing with `retire` sweep freeing `owned_entry` once `readers == 0`), and calling `release_the_cache_body(body)` twice could underflow `readers`. Fixed by clearing `body.entry = null`, using `compare_exchange` while `readers > 1`, and taking `owner.tomb_lock` before decrementing the last reader `1 -> 0`.
5. **`evict_one` signed cursor / count guards** ([src/cache_engine.c3](../src/cache_engine.c3)): guarded `total <= 0` and normalized negative `sweep_cursor % total` so `start` is always in `[0, total)`.
6. **Narrowing `CULongLong` to `sz` cast in compression** ([src/compression.c3](../src/compression.c3)): `compress_the_bytes_with_brotli` and `compress_the_ephemeral_body` now reject `maximum_compressed_byte_count > (CULongLong)sz::max` before casting to `sz` for allocation.

## Open Questions / Documented Contracts

- `create_the_cache_key` joins parts with unescaped `|` (`0x7c`), matching the documented API and unit tests, so callers must ensure parts do not contain `|` (and distinguish `[]` from `[""]`) if injectivity is required.
- Inside a multi-eviction `while (needs_the_eviction_for)` loop, each `evict_one()` updates `sweep_cursor = (last_idx + 1) % total` using pre-detach `total`, so dense re-indexing can skip one shifted entry on the immediately following iteration.

## Reproducible Commands

From the repository root, with `lake` from an [elan](https://github.com/leanprover/elan) install on the `PATH`:

```bash
cd proofs
lake build
lake exe gen_vectors
grep -rnE '\b(sorry|admit|axiom|native_decide)\b' MokaSpec
grep -c '^theorem\|^lemma' MokaSpec/*.lean
cd .. && c3c test
```

`lake exe gen_vectors` rewrites `../test/lean_*_conformance_test.c3`; a second run leaves them unchanged.
