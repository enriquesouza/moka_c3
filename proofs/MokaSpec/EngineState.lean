import MokaSpec.Emit
import MokaSpec.Policies

namespace MokaSpec.EngineState

open MokaSpec.Emit
open MokaSpec.Policies

/-!
  State-transition models, memory-safety lifecycle, and conformance tests for `moka_c3`:
  1. Cache capacity / byte-budget invariants across `lookup_fresh`, `detach_entry`,
     `evict_one`, eviction loop termination, `put_entry`, `get_or_fill_the_cache`,
     `forget_the_cache_key`, and `flush_the_whole_cache`.
  2. Tombstone grace, `tomb_listed` single-free ownership, non-negative reader
     reference counts, and saturating `retire_at` clock safety.
  3. Multi-shard (>128 entries), shard-collision, `InFlight`-only slot skipping,
     `lookup_fresh` side-effect vectors, generation invalidation, and double-release tests.
-/

-- ============================================================================
-- 1. List helpers for state transitions
-- ============================================================================

def listRemoveAt {α : Type} : List α → Nat → List α
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, n + 1 => x :: listRemoveAt xs n

def listSetAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetAt xs n v

theorem listRemoveAt_length {α : Type} (xs : List α) (idx : Nat) (h : idx < xs.length) :
    (listRemoveAt xs idx).length + 1 = xs.length := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => simp [listRemoveAt]
    | succ n =>
      simp only [listRemoveAt, List.length_cons] at h ⊢
      have := ih n (by omega)
      omega

theorem listRemoveAt_sum {α : Type} (f : α → Nat) (xs : List α) (idx : Nat)
    (h : idx < xs.length) :
    ∃ x, xs[idx]? = some x ∧
      ((listRemoveAt xs idx).map f).sum + f x = (xs.map f).sum := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      refine ⟨x, rfl, ?_⟩
      simp [listRemoveAt]
      omega
    | succ n =>
      simp only [List.length_cons] at h
      obtain ⟨y, hy, hsum⟩ := ih n (by omega)
      refine ⟨y, ?_, ?_⟩
      · simpa using hy
      · simp only [listRemoveAt, List.map_cons, List.sum_cons]
        omega

theorem listSetAt_length {α : Type} (xs : List α) (idx : Nat) (v : α) (h : idx < xs.length) :
    (listSetAt xs idx v).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero => simp [listSetAt]
    | succ n =>
      simp only [listSetAt, List.length_cons] at h ⊢
      rw [ih n (by omega)]

theorem listSetAt_sum {α : Type} (f : α → Nat) (xs : List α) (idx : Nat) (v : α)
    (h : idx < xs.length) :
    ∃ old, xs[idx]? = some old ∧
      ((listSetAt xs idx v).map f).sum + f old = (xs.map f).sum + f v := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons x xs ih =>
    cases idx with
    | zero =>
      refine ⟨x, rfl, ?_⟩
      simp [listSetAt]
      omega
    | succ n =>
      simp only [List.length_cons] at h
      obtain ⟨old, hold, hsum⟩ := ih n (by omega)
      refine ⟨old, ?_, ?_⟩
      · simpa using hold
      · simp only [listSetAt, List.map_cons, List.sum_cons]
        omega

-- ============================================================================
-- 2. Cache state machine & capacity/byte-budget invariants
-- ============================================================================

structure CacheEntryRecord where
  key : List UInt8
  bytes : Nat
  expiresAt : Nat
  deriving Repr, DecidableEq

structure CacheState where
  entries : List CacheEntryRecord
  maxEntries : Nat
  maxBytes : Nat
  generation : Nat
  sweepCursor : Nat
  retiredCount : Nat
  deriving Repr, DecidableEq

def CacheState.count (st : CacheState) : Nat := st.entries.length

def CacheState.byteCount (st : CacheState) : Nat := (st.entries.map (·.bytes)).sum

def CacheState.budgetValid (st : CacheState) : Prop :=
  st.maxEntries ≥ 1 ∧
  st.entries.length ≤ st.maxEntries ∧
  (st.maxBytes = 0 ∨ st.byteCount ≤ st.maxBytes)

def CacheState.needsEviction (st : CacheState) (entryBytes : Nat) : Bool :=
  (st.entries.length ≥ st.maxEntries) ||
  (st.maxBytes > 0 && st.byteCount + entryBytes > st.maxBytes)

def findKeyIdx (key : List UInt8) : List CacheEntryRecord → Nat → Option (Nat × CacheEntryRecord)
  | [], _ => none
  | e :: es, i => if e.key == key then some (i, e) else findKeyIdx key es (i + 1)

theorem findKeyIdx_bounds (key : List UInt8) (es : List CacheEntryRecord) (base idx : Nat)
    (e : CacheEntryRecord) (h : findKeyIdx key es base = some (idx, e)) :
    base ≤ idx ∧ idx < base + es.length ∧ es[idx - base]? = some e := by
  induction es generalizing base with
  | nil => simp [findKeyIdx] at h
  | cons x xs ih =>
    simp only [findKeyIdx] at h
    by_cases heq : x.key == key
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := ih (base + 1) h
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_⟩
      rw [hsub]
      simpa using h3

def CacheState.detachAt (st : CacheState) (idx : Nat) : CacheState :=
  if idx < st.entries.length then
    { st with entries := listRemoveAt st.entries idx, retiredCount := st.retiredCount + 1 }
  else
    st

theorem CacheState.detachAt_decrements (st : CacheState) (idx : Nat)
    (h : idx < st.entries.length) :
    ∃ v, st.entries[idx]? = some v ∧
      (st.detachAt idx).count + 1 = st.count ∧
      (st.detachAt idx).byteCount + v.bytes = st.byteCount ∧
      (st.budgetValid → (st.detachAt idx).budgetValid) := by
  obtain ⟨v, hv, hsum⟩ := listRemoveAt_sum (·.bytes) st.entries idx h
  have hlen := listRemoveAt_length st.entries idx h
  refine ⟨v, hv, ?_, ?_, ?_⟩
  · simp [CacheState.detachAt, CacheState.count, h, hlen]
  · simp [CacheState.detachAt, CacheState.byteCount, h, hsum]
  · intro ⟨hmax, hcnt, hbytes⟩
    unfold CacheState.budgetValid
    simp only [CacheState.detachAt, h, ↓reduceIte]
    refine ⟨hmax, by omega, ?_⟩
    rcases hbytes with h0 | hle
    · left; exact h0
    · right
      unfold CacheState.byteCount at hle ⊢
      dsimp only
      omega

def CacheState.lookupFresh (st : CacheState) (key : List UInt8) (now : Nat) :
    Option CacheEntryRecord × CacheState :=
  match findKeyIdx key st.entries 0 with
  | none => (none, st)
  | some (idx, e) =>
    if now < e.expiresAt then (some e, st)
    else (none, st.detachAt idx)

theorem CacheState.lookupFresh_spec (st : CacheState) (key : List UInt8) (now : Nat) :
    let (res, st') := st.lookupFresh key now
    (st.budgetValid → st'.budgetValid) ∧
    (∀ e, res = some e → st' = st ∧ now < e.expiresAt) ∧
    (res = none →
      (findKeyIdx key st.entries 0 = none ∧ st' = st) ∨
      (∃ idx e, findKeyIdx key st.entries 0 = some (idx, e) ∧ now ≥ e.expiresAt ∧
        st'.count + 1 = st.count ∧ st'.byteCount + e.bytes = st.byteCount ∧
        st'.retiredCount = st.retiredCount + 1)) := by
  unfold CacheState.lookupFresh
  cases hf : findKeyIdx key st.entries 0 with
  | none =>
    simp only
    exact ⟨fun hv => hv, fun e he => by simp at he, fun _ => Or.inl ⟨trivial, trivial⟩⟩
  | some p =>
    rcases p with ⟨idx, e⟩
    have hb := findKeyIdx_bounds key st.entries 0 idx e hf
    dsimp only at hb ⊢
    by_cases hfresh : now < e.expiresAt
    · simp only [hfresh, ↓reduceIte]
      exact ⟨fun hv => hv, fun e' he' => ⟨trivial, by cases he'; exact hfresh⟩, fun h => by simp at h⟩
    · simp only [hfresh, ↓reduceIte]
      have hlt : idx < st.entries.length := by simpa using hb.2.1
      have hdet := st.detachAt_decrements idx hlt
      obtain ⟨v, hv, hcnt, hbc, hbv⟩ := hdet
      have hve : v = e := by
        have hidx : st.entries[idx - 0]? = some e := hb.2.2
        simp only [Nat.sub_zero] at hidx
        rw [hv] at hidx
        exact Option.some.inj hidx
      subst hve
      refine ⟨hbv, fun e' h => by simp at h, fun _ => Or.inr ⟨idx, v, rfl, by omega, hcnt, hbc, ?_⟩⟩
      simp [CacheState.detachAt, hlt]

def CacheState.evictOne (st : CacheState) (now : Nat) : CacheState :=
  let res := evictOneModel (st.entries.map (·.expiresAt)) st.sweepCursor now
  match res.victimIdx with
  | none => { st with sweepCursor := res.nextCursor }
  | some idx =>
    let det := st.detachAt idx
    { det with sweepCursor := res.nextCursor }

private theorem detachAt_maxEntries (st : CacheState) (idx : Nat) :
    (st.detachAt idx).maxEntries = st.maxEntries := by
  unfold CacheState.detachAt; split <;> rfl

private theorem detachAt_maxBytes (st : CacheState) (idx : Nat) :
    (st.detachAt idx).maxBytes = st.maxBytes := by
  unfold CacheState.detachAt; split <;> rfl

private theorem evictOne_maxEntries (st : CacheState) (now : Nat) :
    (st.evictOne now).maxEntries = st.maxEntries := by
  unfold CacheState.evictOne
  dsimp only
  cases (evictOneModel (st.entries.map (·.expiresAt)) st.sweepCursor now).victimIdx with
  | none => rfl
  | some idx => exact detachAt_maxEntries st idx

private theorem evictOne_maxBytes (st : CacheState) (now : Nat) :
    (st.evictOne now).maxBytes = st.maxBytes := by
  unfold CacheState.evictOne
  dsimp only
  cases (evictOneModel (st.entries.map (·.expiresAt)) st.sweepCursor now).victimIdx with
  | none => rfl
  | some idx => exact detachAt_maxBytes st idx

theorem CacheState.evictOne_decrements (st : CacheState) (now : Nat)
    (hne : st.entries ≠ []) :
    (st.evictOne now).count + 1 = st.count ∧
    (∃ v ∈ st.entries, (st.evictOne now).byteCount + v.bytes = st.byteCount) ∧
    (st.budgetValid → (st.evictOne now).budgetValid) := by
  unfold CacheState.evictOne
  have hneMap : st.entries.map (·.expiresAt) ≠ [] := by
    intro h
    cases hst : st.entries with
    | nil => exact hne hst
    | cons _ _ => simp [hst] at h
  cases hvic : (evictOneModel (st.entries.map (·.expiresAt)) st.sweepCursor now).victimIdx with
  | none =>
    exfalso
    have hiff := (evictOneModel_none_iff (st.entries.map (·.expiresAt)) st.sweepCursor now).mp hvic
    exact hneMap hiff
  | some idx =>
    simp only [hvic]
    have hbounds := evictOneModel_bounds hvic
    have hlt : idx < st.entries.length := by simpa using hbounds.1
    obtain ⟨v, hv, hcnt, hbc, hbv⟩ := st.detachAt_decrements idx hlt
    have hvmem : v ∈ st.entries := List.mem_of_getElem? hv
    refine ⟨?_, ⟨v, hvmem, ?_⟩, ?_⟩
    · simpa [CacheState.count] using hcnt
    · simpa [CacheState.byteCount] using hbc
    · intro hb
      have hbv' := hbv hb
      unfold CacheState.budgetValid at hbv' ⊢
      exact hbv'

def CacheState.evictLoop (st : CacheState) (entryBytes now : Nat) : Nat → CacheState
  | 0 => st
  | fuel + 1 =>
    if st.needsEviction entryBytes then
      (st.evictOne now).evictLoop entryBytes now fuel
    else
      st

theorem CacheState.evictLoop_terminates_and_fits
    (st : CacheState) (entryBytes now fuel : Nat)
    (hmax : st.maxEntries ≥ 1)
    (hfit : st.maxBytes = 0 ∨ entryBytes ≤ st.maxBytes)
    (hfuel : fuel ≥ st.entries.length) :
    let res := st.evictLoop entryBytes now fuel
    res.needsEviction entryBytes = false ∧
    (st.budgetValid → res.budgetValid) := by
  induction fuel generalizing st with
  | zero =>
    have hnil : st.entries = [] := by
      cases hst : st.entries with
      | nil => rfl
      | cons _ _ => simp [hst] at hfuel
    have hno : st.needsEviction entryBytes = false := by
      unfold CacheState.needsEviction CacheState.byteCount
      rw [hnil]
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add]
      have hnotMax : ¬ (0 ≥ st.maxEntries) := by omega
      simp only [hnotMax, decide_false, Bool.false_or]
      rcases hfit with h0 | hle
      · simp [h0]
      · by_cases hpos : st.maxBytes > 0
        · simp [hpos]; omega
        · simp [hpos]
    simp [CacheState.evictLoop, hno]
  | succ f ih =>
    unfold CacheState.evictLoop
    by_cases hneeds : st.needsEviction entryBytes = true
    · simp only [hneeds, ↓reduceIte]
      have hne : st.entries ≠ [] := by
        intro hnil
        unfold CacheState.needsEviction CacheState.byteCount at hneeds
        rw [hnil] at hneeds
        simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at hneeds
        rcases hfit with h0 | hle
        · simp [h0] at hneeds; omega
        · by_cases hpos : st.maxBytes > 0 <;> simp [hpos] at hneeds <;> omega
      have hev := st.evictOne_decrements now hne
      have hmax' : (st.evictOne now).maxEntries ≥ 1 := by
        rw [evictOne_maxEntries]; exact hmax
      have hfit' : (st.evictOne now).maxBytes = 0 ∨ entryBytes ≤ (st.evictOne now).maxBytes := by
        rw [evictOne_maxBytes]; exact hfit
      have hfuel' : f ≥ (st.evictOne now).entries.length := by
        have hcnt := hev.1
        unfold CacheState.count at hcnt
        omega
      have hrec := ih (st.evictOne now) hmax' hfit' hfuel'
      exact ⟨hrec.1, fun hb => hrec.2 (hev.2.2 hb)⟩
    · have hfalse : st.needsEviction entryBytes = false := by
        cases h : st.needsEviction entryBytes <;> simp_all
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun hb => hb⟩

theorem CacheState.evictLoop_extra_fuel_invariant
    (st : CacheState) (entryBytes now fuel : Nat)
    (hmax : st.maxEntries ≥ 1)
    (hfit : st.maxBytes = 0 ∨ entryBytes ≤ st.maxBytes)
    (hfuel : fuel ≥ st.entries.length) :
    st.evictLoop entryBytes now (fuel + 1) = st.evictLoop entryBytes now fuel := by
  induction fuel generalizing st with
  | zero =>
    have hnil : st.entries = [] := by
      cases hst : st.entries with
      | nil => rfl
      | cons _ _ => simp [hst] at hfuel
    have hno : st.needsEviction entryBytes = false := by
      unfold CacheState.needsEviction CacheState.byteCount
      rw [hnil]
      simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add]
      have hnotMax : ¬ (0 ≥ st.maxEntries) := by omega
      simp only [hnotMax, decide_false, Bool.false_or]
      rcases hfit with h0 | hle
      · simp [h0]
      · by_cases hpos : st.maxBytes > 0
        · simp [hpos]; omega
        · simp [hpos]
    simp [CacheState.evictLoop, hno]
  | succ f ih =>
    by_cases hneeds : st.needsEviction entryBytes = true
    · have hne : st.entries ≠ [] := by
        intro hnil
        unfold CacheState.needsEviction CacheState.byteCount at hneeds
        rw [hnil] at hneeds
        simp only [List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add] at hneeds
        rcases hfit with h0 | hle
        · simp [h0] at hneeds; omega
        · by_cases hpos : st.maxBytes > 0 <;> simp [hpos] at hneeds <;> omega
      have hev := st.evictOne_decrements now hne
      have hcnt := hev.1
      unfold CacheState.count at hcnt
      have hmax' : (st.evictOne now).maxEntries ≥ 1 := by
        rw [evictOne_maxEntries]; exact hmax
      have hfit' : (st.evictOne now).maxBytes = 0 ∨ entryBytes ≤ (st.evictOne now).maxBytes := by
        rw [evictOne_maxBytes]; exact hfit
      have hrec := ih (st.evictOne now) hmax' hfit' (by omega)
      simp only [CacheState.evictLoop, hneeds, ↓reduceIte]
      exact hrec
    · have hfalse : st.needsEviction entryBytes = false := by
        cases h : st.needsEviction entryBytes <;> simp_all
      simp [CacheState.evictLoop, hfalse]

def CacheState.putEntry (st : CacheState) (e : CacheEntryRecord) : CacheState :=
  match findKeyIdx e.key st.entries 0 with
  | some (idx, _) =>
    { st with entries := listSetAt st.entries idx e, retiredCount := st.retiredCount + 1 }
  | none =>
    { st with entries := st.entries ++ [e] }

theorem CacheState.putEntry_preserves_budget (st : CacheState) (e : CacheEntryRecord)
    (hb : st.budgetValid)
    (hneeds : st.needsEviction e.bytes = false) :
    (st.putEntry e).budgetValid := by
  unfold CacheState.needsEviction at hneeds
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hneeds
  rcases hneeds with ⟨hcntLt, hbytesOr⟩
  rcases hb with ⟨hmax, hcntLe, _⟩
  unfold CacheState.putEntry CacheState.budgetValid
  cases hf : findKeyIdx e.key st.entries 0 with
  | none =>
    dsimp only
    refine ⟨hmax, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rcases hbytesOr with h0 | hle
      · left; omega
      · right
        simp only [CacheState.byteCount, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
        unfold CacheState.byteCount at hle
        omega
  | some p =>
    rcases p with ⟨idx, old⟩
    dsimp only
    have hbnd := findKeyIdx_bounds e.key st.entries 0 idx old hf
    have hlt : idx < st.entries.length := by simpa using hbnd.2.1
    have hlen := listSetAt_length st.entries idx e hlt
    obtain ⟨old', _, hsum⟩ := listSetAt_sum (·.bytes) st.entries idx e hlt
    refine ⟨hmax, ?_, ?_⟩
    · simp only [hlen]; exact hcntLe
    · rcases hbytesOr with h0 | hle
      · left; omega
      · right
        simp only [CacheState.byteCount] at hle ⊢
        omega

def CacheState.getOrFillInsert (st : CacheState) (fillGen : Nat)
    (e : CacheEntryRecord) (now : Nat) : CacheState :=
  if st.maxBytes > 0 && e.bytes > st.maxBytes then
    { st with retiredCount := st.retiredCount + 1 }
  else if fillGen ≠ st.generation then
    { st with retiredCount := st.retiredCount + 1 }
  else
    let afterEvict := st.evictLoop e.bytes now st.entries.length
    afterEvict.putEntry e

theorem CacheState.getOrFillInsert_stale_coherent
    (st : CacheState) (fillGen : Nat) (e : CacheEntryRecord) (now : Nat)
    (hstale : fillGen ≠ st.generation) :
    let st' := st.getOrFillInsert fillGen e now
    st'.entries = st.entries ∧
    st'.count = st.count ∧
    st'.byteCount = st.byteCount ∧
    st'.sweepCursor = st.sweepCursor ∧
    st'.generation = st.generation ∧
    st'.retiredCount = st.retiredCount + 1 := by
  unfold CacheState.getOrFillInsert
  by_cases hov : (st.maxBytes > 0 && e.bytes > st.maxBytes) = true
  · simp [hov, CacheState.count, CacheState.byteCount]
  · simp [hov, hstale, CacheState.count, CacheState.byteCount]

theorem CacheState.getOrFillInsert_oversized_noop
    (st : CacheState) (fillGen : Nat) (e : CacheEntryRecord) (now : Nat)
    (hpos : st.maxBytes > 0) (hov : e.bytes > st.maxBytes) :
    let st' := st.getOrFillInsert fillGen e now
    st'.entries = st.entries ∧
    st'.count = st.count ∧
    st'.byteCount = st.byteCount ∧
    st'.sweepCursor = st.sweepCursor ∧
    st'.retiredCount = st.retiredCount + 1 := by
  unfold CacheState.getOrFillInsert
  simp [hpos, hov, CacheState.count, CacheState.byteCount]

theorem CacheState.getOrFillInsert_preserves_budget
    (st : CacheState) (fillGen : Nat) (e : CacheEntryRecord) (now : Nat)
    (hb : st.budgetValid) :
    (st.getOrFillInsert fillGen e now).budgetValid := by
  unfold CacheState.getOrFillInsert
  by_cases hov : (st.maxBytes > 0 && e.bytes > st.maxBytes) = true
  · simp only [hov, ↓reduceIte]
    exact hb
  · simp only [hov, Bool.false_eq_true, ↓reduceIte]
    split
    · exact hb
    · next hgen =>
      have hfit : st.maxBytes = 0 ∨ e.bytes ≤ st.maxBytes := by
        by_cases h0 : st.maxBytes = 0
        · left; exact h0
        · right
          by_cases hle : e.bytes ≤ st.maxBytes
          · exact hle
          · exfalso
            have h1 : st.maxBytes > 0 := by omega
            have h2 : e.bytes > st.maxBytes := by omega
            have hboth : (st.maxBytes > 0 && e.bytes > st.maxBytes) = true := by
              simp [h1, h2]
            exact hov hboth
      have hloop := st.evictLoop_terminates_and_fits e.bytes now st.entries.length hb.1 hfit (Nat.le_refl _)
      exact (st.evictLoop e.bytes now st.entries.length).putEntry_preserves_budget e (hloop.2 hb) hloop.1

def CacheState.forget (st : CacheState) (key : List UInt8) : CacheState :=
  let st1 := { st with generation := st.generation + 1 }
  match findKeyIdx key st1.entries 0 with
  | none => st1
  | some (idx, _) => st1.detachAt idx

def CacheState.flush (st : CacheState) : CacheState :=
  { st with
    entries := []
    generation := st.generation + 1
    retiredCount := st.retiredCount + st.entries.length }

theorem CacheState.forget_advances_and_preserves (st : CacheState) (key : List UInt8)
    (hb : st.budgetValid) :
    (st.forget key).generation = st.generation + 1 ∧
    (st.forget key).budgetValid := by
  unfold CacheState.forget
  dsimp only
  cases hf : findKeyIdx key st.entries 0 with
  | none =>
    exact ⟨rfl, hb⟩
  | some p =>
    rcases p with ⟨idx, e⟩
    have hbnd := findKeyIdx_bounds key st.entries 0 idx e hf
    have hlt : idx < st.entries.length := by simpa using hbnd.2.1
    have hb1 : ({ st with generation := st.generation + 1 } : CacheState).budgetValid := hb
    obtain ⟨_, _, _, _, hbv⟩ := ({ st with generation := st.generation + 1 } : CacheState).detachAt_decrements idx hlt
    refine ⟨?_, hbv hb1⟩
    simp [CacheState.detachAt, hlt]

theorem CacheState.flush_clears_and_preserves (st : CacheState) (hb : st.budgetValid) :
    st.flush.generation = st.generation + 1 ∧
    st.flush.count = 0 ∧
    st.flush.byteCount = 0 ∧
    st.flush.retiredCount = st.retiredCount + st.count ∧
    st.flush.budgetValid := by
  unfold CacheState.budgetValid CacheState.byteCount at hb
  simp only [CacheState.flush, CacheState.count, CacheState.byteCount, CacheState.budgetValid,
    List.length_nil, List.map_nil, List.sum_nil]
  refine ⟨trivial, trivial, trivial, trivial, hb.1, by omega, ?_⟩
  rcases hb.2.2 with h0 | _
  · left; exact h0
  · right; omega

-- ============================================================================
-- 3. Tombstone & reader refcount memory-safety invariants
-- ============================================================================

def tombstoneGraceSec : Int := 5

structure EntryLifecycle where
  readers : Nat
  retired : Bool
  tombListed : Bool
  retireAt : Nat
  freed : Bool
  deriving Repr, DecidableEq

def EntryLifecycle.valid (e : EntryLifecycle) : Prop :=
  (e.freed = true → e.readers = 0 ∧ e.retired = true ∧ e.tombListed = false) ∧
  (e.tombListed = true → e.retired = true ∧ e.freed = false)

def acquireView (e : EntryLifecycle) : EntryLifecycle :=
  if e.retired || e.freed then e
  else { e with readers := e.readers + 1 }

def retireEntry (e : EntryLifecycle) (now : Nat) : EntryLifecycle :=
  if e.retired || e.freed then e
  else
    { e with
      retired := true
      tombListed := true
      retireAt := addDurationSaturatingModel now tombstoneGraceSec }

def releaseView (e : EntryLifecycle) (viewReleased : Bool) : EntryLifecycle × Bool :=
  if viewReleased || e.readers == 0 then
    (e, true)
  else
    let nextReaders := e.readers - 1
    if nextReaders == 0 && e.retired && e.tombListed then
      ({ e with readers := 0, tombListed := false, freed := true }, true)
    else
      ({ e with readers := nextReaders }, true)

def sweepTomb (e : EntryLifecycle) (now : Nat) : EntryLifecycle :=
  if e.retired && e.tombListed && !e.freed && e.readers == 0 && now ≥ e.retireAt then
    { e with tombListed := false, freed := true }
  else
    e

theorem lifecycle_init_valid :
    ({ readers := 0, retired := false, tombListed := false, retireAt := 0, freed := false } : EntryLifecycle).valid := by
  unfold EntryLifecycle.valid
  constructor <;> intro h <;> cases h

theorem lifecycle_acquire_valid {e : EntryLifecycle} (hv : e.valid) :
    (acquireView e).valid := by
  unfold acquireView
  cases hr : e.retired <;> cases hf : e.freed
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    unfold EntryLifecycle.valid at hv ⊢
    refine ⟨fun hc => by simp at hc, fun ht => ?_⟩
    exfalso
    have ht0 := (hv.2 ht).1
    rw [hr] at ht0
    contradiction
  · simp [hv]
  · simp [hv]
  · simp [hv]

theorem lifecycle_retire_valid {e : EntryLifecycle} (hv : e.valid) (now : Nat) :
    (retireEntry e now).valid := by
  unfold retireEntry
  cases hr : e.retired <;> cases hf : e.freed
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    unfold EntryLifecycle.valid
    constructor <;> intro harg
    · simp at harg
    · exact ⟨rfl, rfl⟩
  · simp [hv]
  · simp [hv]
  · simp [hv]

theorem lifecycle_release_valid {e : EntryLifecycle} (hv : e.valid) (viewReleased : Bool) :
    (releaseView e viewReleased).1.valid := by
  unfold releaseView
  by_cases hnoop : (viewReleased || (e.readers == 0)) = true
  · simp [hnoop, hv]
  · simp only [hnoop, Bool.false_eq_true, ↓reduceIte]
    by_cases hfree : ((e.readers - 1 == 0) && e.retired && e.tombListed) = true
    · simp only [hfree, ↓reduceIte]
      simp only [Bool.and_eq_true] at hfree
      unfold EntryLifecycle.valid
      simp [hfree.1.2]
    · simp only [hfree, Bool.false_eq_true, ↓reduceIte]
      unfold EntryLifecycle.valid at hv ⊢
      refine ⟨fun hf => ?_, fun ht => ?_⟩
      · have h0 := (hv.1 hf).1
        simp [h0] at hnoop
      · exact hv.2 ht

theorem lifecycle_sweep_valid {e : EntryLifecycle} (hv : e.valid) (now : Nat) :
    (sweepTomb e now).valid := by
  unfold sweepTomb
  by_cases h : (e.retired && e.tombListed && !e.freed && (e.readers == 0) && decide (now ≥ e.retireAt)) = true
  · simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    unfold EntryLifecycle.valid
    simp [h.1.1.1.1, h.1.2]
  · simp [h, hv]

theorem double_release_noop (e : EntryLifecycle) :
    releaseView e true = (e, true) := by
  simp [releaseView]

theorem dispose_only_when_zero_readers {e : EntryLifecycle} (hv : e.valid) (now : Nat) (vr : Bool) :
    ((releaseView e vr).1.freed = true → (releaseView e vr).1.readers = 0) ∧
    ((sweepTomb e now).freed = true → (sweepTomb e now).readers = 0) := by
  constructor
  · intro hf
    exact ((lifecycle_release_valid hv vr).1 hf).1
  · intro hf
    exact ((lifecycle_sweep_valid hv now).1 hf).1

theorem no_double_free {e : EntryLifecycle} (hv : e.valid) (hfreed : e.freed = true)
    (now : Nat) (vr : Bool) :
    releaseView e vr = (e, true) ∧ sweepTomb e now = e := by
  have ⟨hr, _, htl⟩ := hv.1 hfreed
  constructor
  · unfold releaseView
    simp [hr]
  · unfold sweepTomb
    simp [htl, hfreed]

theorem retire_at_no_wrap {now : Nat} (hmax : now ≤ u64Max) :
    now ≤ addDurationSaturatingModel now tombstoneGraceSec ∧
    addDurationSaturatingModel now tombstoneGraceSec ≤ u64Max ∧
    (now < u64Max → now < addDurationSaturatingModel now tombstoneGraceSec) := by
  have ht : ttlSafeRangeSpec tombstoneGraceSec := by
    unfold ttlSafeRangeSpec tombstoneGraceSec secToNano szMax
    omega
  have hle := addDurationSaturating_monotone hmax ht
  have hbd := addDurationSaturating_bounded now tombstoneGraceSec
  refine ⟨hle, hbd, fun hlt => ?_⟩
  unfold addDurationSaturatingModel tombstoneGraceSec
  dsimp only
  have h1 : wrapSigned64 (5 * secToMicro) = 5 * secToMicro :=
    wrapSigned64_eq_self (by unfold szMin secToMicro; omega) (by unfold szMax secToMicro; omega)
  have h2 : satSigned64 (5 * secToMicro * microToNano) = 5 * secToMicro * microToNano :=
    satSigned64_eq_self (by unfold szMin secToMicro microToNano; omega) (by unfold szMax secToMicro microToNano; omega)
  rw [h1, h2]
  unfold secToMicro microToNano
  simp
  omega

-- ============================================================================
-- 4. Lookup-fresh state vectors and C3 conformance test generator
-- ============================================================================

structure LookupStateVec where
  hasTarget : Bool
  hasExtra : Bool
  nowTicks : Nat
  expiresAtTicks : Nat
  targetBytes : Nat
  extraBytes : Nat
  expectedFound : Bool
  expectedCount : Nat
  expectedByteCount : Nat
  expectedTombs : Nat
  deriving Repr

def mkLookupStateVec (hasTarget hasExtra : Bool) (nowTicks expiresAtTicks targetBytes extraBytes : Nat) :
    LookupStateVec :=
  let targetList : List CacheEntryRecord :=
    if hasTarget then [{ key := bytesOf "lf|target", bytes := targetBytes, expiresAt := expiresAtTicks }] else []
  let extraList : List CacheEntryRecord :=
    if hasExtra then [{ key := bytesOf "lf|extra", bytes := extraBytes, expiresAt := nowTicks + 1000 }] else []
  let st : CacheState :=
    { entries := targetList ++ extraList
    , maxEntries := 8
    , maxBytes := 4096
    , generation := 0
    , sweepCursor := 0
    , retiredCount := 0 }
  let (res, st') := st.lookupFresh (bytesOf "lf|target") nowTicks
  { hasTarget := hasTarget
  , hasExtra := hasExtra
  , nowTicks := nowTicks
  , expiresAtTicks := expiresAtTicks
  , targetBytes := targetBytes
  , extraBytes := extraBytes
  , expectedFound := res.isSome
  , expectedCount := st'.count
  , expectedByteCount := st'.byteCount
  , expectedTombs := st'.retiredCount }

def lookupFreshVectors : List LookupStateVec :=
  [ mkLookupStateVec false false 1000 0 0 0
  , mkLookupStateVec false true 1000 0 0 120
  , mkLookupStateVec true false 999 1000 80 0
  , mkLookupStateVec true true 999 1000 80 120
  , mkLookupStateVec true false 1000 1000 80 0
  , mkLookupStateVec true true 1000 1000 80 120
  , mkLookupStateVec true false 1001 1000 80 0
  , mkLookupStateVec true true 1001 1000 80 120
  , mkLookupStateVec true false 5000 0 250 0
  , mkLookupStateVec true true 5000 0 250 300
  , mkLookupStateVec true false 1000 u64Max 150 0
  , mkLookupStateVec true true u64Max u64Max 150 200
  ]

def stateVectorCount : Nat := lookupFreshVectors.length

private def emitLines (lines : List String) : String :=
  String.intercalate "\n" lines

private def buildLookupVecs : String :=
  let rows := lookupFreshVectors.map fun v =>
    "    { " ++ c3Bool v.hasTarget ++ ", " ++ c3Bool v.hasExtra ++ ", " ++
    toString v.nowTicks ++ "UL, " ++ toString v.expiresAtTicks ++ "UL, " ++
    c3Long v.targetBytes ++ ", " ++ c3Long v.extraBytes ++ ", " ++
    c3Bool v.expectedFound ++ ", " ++ c3Long v.expectedCount ++ ", " ++
    c3Long v.expectedByteCount ++ ", " ++ c3Long v.expectedTombs ++ " },"
  emitLines
    (["const LeanStateLookupVec[" ++ toString lookupFreshVectors.length ++ "] LEAN_STATE_LOOKUP_VECTORS = {"] ++
      rows ++ ["};"])

def generatedC3Source : String :=
  let lookupArr := buildLookupVecs
  emitLines
    [ "module moka;"
    , ""
    , "import std::core;"
    , "import std::core::mem;"
    , "import std::core::mem::alloc;"
    , "import std::time;"
    , "import std::time::clock;"
    , "import std::atomic;"
    , "import std::thread;"
    , ""
    , "struct LeanStateLookupVec"
    , "{"
    , "    bool has_target;"
    , "    bool has_extra;"
    , "    ulong now_ticks;"
    , "    ulong expires_at_ticks;"
    , "    sz target_bytes;"
    , "    sz extra_bytes;"
    , "    bool expected_found;"
    , "    sz expected_count;"
    , "    sz expected_byte_count;"
    , "    sz expected_tombs;"
    , "}"
    , ""
    , lookupArr
    , ""
    , "fn String lean_state_make_body(Allocator alloc, sz len, char ch)"
    , "{"
    , "    char[] buf = alloc::alloc_array(alloc, char, len);"
    , "    mem::set(buf.ptr, ch, len);"
    , "    return (String)buf;"
    , "}"
    , ""
    , "fn void lean_state_test_lookup_fresh() @test"
    , "{"
    , "    foreach (i, vec : LEAN_STATE_LOOKUP_VECTORS)"
    , "    {"
    , "        @pool()"
    , "        {"
    , "            CacheEngine* engine = create_the_cache_engine_with_byte_budget(8, 60, 4096);"
    , "            assert(engine != null, \"lookup state engine creation failed at %d\", i);"
    , "            if (vec.has_target)"
    , "            {"
    , "                String body = lean_state_make_body(tmem, vec.target_bytes, 't');"
    , "                CacheEntry*? ce = create_the_cache_entry(\"lf|target\", body);"
    , "                assert(@ok(ce), \"target entry create failed at %d\", i);"
    , "                CacheEntry* entry = ce!!;"
    , "                entry.owner = engine;"
    , "                engine.put_entry(engine.map.shard(\"lf|target\"), entry);"
    , "                entry.expires_at = (Clock)vec.expires_at_ticks;"
    , "            }"
    , "            if (vec.has_extra)"
    , "            {"
    , "                String body = lean_state_make_body(tmem, vec.extra_bytes, 'e');"
    , "                CacheEntry*? ce = create_the_cache_entry(\"lf|extra\", body);"
    , "                assert(@ok(ce), \"extra entry create failed at %d\", i);"
    , "                CacheEntry* entry = ce!!;"
    , "                entry.owner = engine;"
    , "                engine.put_entry(engine.map.shard(\"lf|extra\"), entry);"
    , "                entry.expires_at = (Clock)ulong::max;"
    , "            }"
    , "            CacheEntry* got = engine.lookup_fresh(engine.map.shard(\"lf|target\"), \"lf|target\", (Clock)vec.now_ticks);"
    , "            assert((got != null) == vec.expected_found, \"lookup_fresh hit mismatch at %d\", i);"
    , "            assert(engine.count.load(RELAXED) == vec.expected_count, \"lookup_fresh count mismatch at %d\", i);"
    , "            assert(engine.byte_count.load(RELAXED) == vec.expected_byte_count, \"lookup_fresh byte_count mismatch at %d\", i);"
    , "            assert(engine.tombs.len() == vec.expected_tombs, \"lookup_fresh tombs mismatch at %d\", i);"
    , "            dispose_the_cache_engine(engine);"
    , "        };"
    , "    }"
    , "}"
    , ""
    , "fn void lean_state_test_sharded_and_inflight_eviction() @test"
    , "{"
    , "    sz[3] totals = { 129, 135, 140 };"
    , "    sz[4] cursors = { 0, 70, 128, -1 };"
    , "    foreach (total : totals)"
    , "    {"
    , "        foreach (cur : cursors)"
    , "        {"
    , "            CacheEngine* engine = create_the_cache_engine_with_byte_budget(256, 60, 1000000);"
    , "            assert(engine != null, \"sharded evict engine creation failed\");"
    , "            Clock base_now = clock::now();"
    , "            for (sz k = 0; k < total; k++)"
    , "            {"
    , "                @pool()"
    , "                {"
    , "                    String key = string::format(tmem, \"sh_k_%d\", k);"
    , "                    CacheEntry*? ce = create_the_cache_entry(key, \"sharded-body\");"
    , "                    assert(@ok(ce), \"sharded entry creation failed\");"
    , "                    CacheEntry* e = ce!!;"
    , "                    e.owner = engine;"
    , "                    engine.put_entry(engine.map.shard(key), e);"
    , "                    if (k == 130)"
    , "                    {"
    , "                        e.expires_at = (Clock)0;"
    , "                    }"
    , "                    else"
    , "                    {"
    , "                        e.expires_at = add_duration_saturating(base_now, time::sec(1000 + (long)((total - k) * 5)));"
    , "                    }"
    , "                };"
    , "            }"
    , "            String flight_key = \"sh_inflight_only\";"
    , "            InFlight* inflight = mem::new(InFlight, { .key = flight_key.copy(mem), .waiters = 1 });"
    , "            inflight.cond.init()!!;"
    , "            CacheShard* fshard = engine.map.shard(flight_key);"
    , "            fshard.table.set(inflight.key, { .entry = null, .flight = inflight });"
    , ""
    , "            CacheEntry*[256] ordered;"
    , "            sz ordered_len = 0;"
    , "            foreach (&s : engine.map.shards)"
    , "            {"
    , "                foreach (it : s.table.iter())"
    , "                {"
    , "                    if (it.value.entry != null)"
    , "                    {"
    , "                        ordered[ordered_len] = it.value.entry;"
    , "                        ordered_len += 1;"
    , "                    }"
    , "                }"
    , "            }"
    , "            assert(ordered_len == total, \"ordered live entry count must match total\");"
    , "            sz start = cur % total;"
    , "            if (start < 0)"
    , "            {"
    , "                start += total;"
    , "            }"
    , "            sz seen = 0;"
    , "            sz last_idx = 0;"
    , "            CacheEntry* expected_victim = null;"
    , "            Clock eval_now = clock::now();"
    , "            for (int pass = 0; pass < 2 && seen < SWEEP_WINDOW; pass++)"
    , "            {"
    , "                for (sz idx = 0; idx < ordered_len && seen < SWEEP_WINDOW; idx++)"
    , "                {"
    , "                    bool in_win = false;"
    , "                    if (pass == 0)"
    , "                    {"
    , "                        in_win = idx >= start;"
    , "                    }"
    , "                    else"
    , "                    {"
    , "                        in_win = idx < start;"
    , "                    }"
    , "                    if (in_win)"
    , "                    {"
    , "                        last_idx = idx;"
    , "                        CacheEntry* cand = ordered[idx];"
    , "                        if (eval_now >= cand.expires_at)"
    , "                        {"
    , "                            expected_victim = cand;"
    , "                            seen = SWEEP_WINDOW;"
    , "                            break;"
    , "                        }"
    , "                        if (expected_victim == null || cand.expires_at < expected_victim.expires_at)"
    , "                        {"
    , "                            expected_victim = cand;"
    , "                        }"
    , "                        seen += 1;"
    , "                    }"
    , "                }"
    , "            }"
    , "            sz expected_next_cursor = (last_idx + 1) % total;"
    , "            sz bytes_before = engine.byte_count.load(RELAXED);"
    , "            sz victim_bytes = expected_victim.buffer_byte_count();"
    , "            String victim_key = expected_victim.key.copy(mem);"
    , "            defer victim_key.free(mem);"
    , ""
    , "            engine.sweep_cursor = cur;"
    , "            engine.evict_one();"
    , ""
    , "            assert(engine.count.load(RELAXED) == total - 1, \"sharded evict_one must decrement count by 1\");"
    , "            assert(engine.byte_count.load(RELAXED) == bytes_before - victim_bytes, \"sharded evict_one must decrement byte_count by victim bytes\");"
    , "            assert(engine.sweep_cursor == expected_next_cursor, \"sharded evict_one next_cursor mismatch\");"
    , "            CacheShard* vshard = engine.map.shard(victim_key);"
    , "            assert(!@ok(vshard.table.get(victim_key)), \"evicted victim must be detached from its shard\");"
    , "            assert(@ok(fshard.table.get(flight_key)), \"InFlight-only slot must not be removed by evict_one\");"
    , "            dispose_the_cache_engine(engine);"
    , "        }"
    , "    }"
    , "}"
    , ""
    , "struct LeanStaleGate"
    , "{"
    , "    thread::Mutex mutex;"
    , "    thread::ConditionVariable cond;"
    , "    bool started;"
    , "    bool proceed;"
    , "    String body;"
    , "}"
    , ""
    , "fn String lean_stale_fill(void* ctx)"
    , "{"
    , "    LeanStaleGate* g = (LeanStaleGate*)ctx;"
    , "    g.mutex.lock();"
    , "    g.started = true;"
    , "    g.cond.broadcast()!!;"
    , "    while (!g.proceed)"
    , "    {"
    , "        g.cond.wait(&g.mutex)!!;"
    , "    }"
    , "    g.mutex.unlock();"
    , "    return g.body;"
    , "}"
    , ""
    , "struct LeanStaleCtx"
    , "{"
    , "    CacheEngine* engine;"
    , "    String key;"
    , "    LeanStaleGate* gate;"
    , "    bool ok;"
    , "}"
    , ""
    , "fn int lean_stale_leader(void* arg)"
    , "{"
    , "    LeanStaleCtx* ctx = (LeanStaleCtx*)arg;"
    , "    @pool_init(mem, 1_000_000)"
    , "    {"
    , "        CachedBody* b = get_or_fill_the_cache(ctx.engine, ctx.key, &lean_stale_fill, (void*)ctx.gate);"
    , "        ctx.ok = (b != null && b.raw == ctx.gate.body);"
    , "        release_the_cache_body(b);"
    , "    };"
    , "    return 0;"
    , "}"
    , ""
    , "fn String lean_simple_fill(void* ctx)"
    , "{"
    , "    String* s = (String*)ctx;"
    , "    return *s;"
    , "}"
    , ""
    , "fn void lean_state_test_generation_and_multi_eviction_budget() @test"
    , "{"
    , "    @pool()"
    , "    {"
    , "        CacheEngine* engine = create_the_cache_engine_with_byte_budget(2, 60, 100);"
    , "        assert(engine != null, \"gen budget engine create failed\");"
    , "        String body_live = lean_state_make_body(tmem, 40, 'a');"
    , "        CachedBody* live1 = get_or_fill_the_cache(engine, \"gen|live1\", &lean_simple_fill, (void*)&body_live);"
    , "        CachedBody* live2 = get_or_fill_the_cache(engine, \"gen|live2\", &lean_simple_fill, (void*)&body_live);"
    , "        release_the_cache_body(live1);"
    , "        release_the_cache_body(live2);"
    , "        assert(count_the_live_cache_entries(engine) == 2, \"engine must hold 2 live entries before stale fill\");"
    , ""
    , "        LeanStaleGate gate = {};"
    , "        gate.mutex.init()!!;"
    , "        gate.cond.init()!!;"
    , "        gate.body = lean_state_make_body(tmem, 40, 's');"
    , "        LeanStaleCtx ctx = { .engine = engine, .key = \"gen|stale\", .gate = &gate };"
    , "        thread::Thread t;"
    , "        t.create(&lean_stale_leader, (void*)&ctx)!!;"
    , "        gate.mutex.lock();"
    , "        while (!gate.started)"
    , "        {"
    , "            gate.cond.wait(&gate.mutex)!!;"
    , "        }"
    , "        gate.mutex.unlock();"
    , ""
    , "        forget_the_cache_key(engine, \"gen|other\");"
    , "        gate.mutex.lock();"
    , "        gate.proceed = true;"
    , "        gate.cond.broadcast()!!;"
    , "        gate.mutex.unlock();"
    , "        t.join()!!;"
    , "        gate.mutex.destroy();"
    , "        gate.cond.destroy();"
    , ""
    , "        assert(ctx.ok, \"stale leader must still answer its caller\");"
    , "        assert(count_the_live_cache_entries(engine) == 2, \"stale fill must not evict live entries\");"
    , "        assert(engine.byte_count.load(RELAXED) == 80, \"stale fill must preserve live byte count\");"
    , "        assert(!@ok(engine.map.shard(\"gen|stale\").table.get(\"gen|stale\")), \"stale fill must not insert\");"
    , ""
    , "        String body_big = lean_state_make_body(tmem, 90, 'b');"
    , "        CachedBody* big = get_or_fill_the_cache(engine, \"gen|big\", &lean_simple_fill, (void*)&body_big);"
    , "        release_the_cache_body(big);"
    , "        assert(engine.count.load(RELAXED) <= 2, \"multi-eviction must preserve max_entries\");"
    , "        assert(engine.byte_count.load(RELAXED) <= 100, \"multi-eviction must preserve max_bytes\");"
    , "        assert(engine.count.load(RELAXED) == 1 && engine.byte_count.load(RELAXED) == 90, \"multi-eviction must evict both 40B entries for 90B entry\");"
    , "        dispose_the_cache_engine(engine);"
    , "    };"
    , "}"
    , ""
    , "fn void lean_state_test_double_release_and_tomb_safety() @test"
    , "{"
    , "    @pool()"
    , "    {"
    , "        CacheEngine* engine = create_the_cache_engine(8, 60);"
    , "        assert(engine != null, \"double release engine create failed\");"
    , "        String body = \"double-release-body\";"
    , "        CachedBody* view = get_or_fill_the_cache(engine, \"dr|key\", &lean_simple_fill, (void*)&body);"
    , "        assert(view != null && view.entry != null, \"view must exist\");"
    , "        CacheEntry* owned = view.entry;"
    , "        assert(owned.readers.load(RELAXED) == 1, \"initial reader count must be 1\");"
    , "        release_the_cache_body(view);"
    , "        assert(owned.readers.load(RELAXED) == 0, \"first release must set readers to 0\");"
    , "        release_the_cache_body(view);"
    , "        assert(owned.readers.load(RELAXED) == 0, \"second release of same view must not underflow readers\");"
    , "        assert(count_the_live_cache_entries(engine) == 1, \"live entry must remain cached\");"
    , ""
    , "        CachedBody* view2 = get_or_fill_the_cache(engine, \"dr|key\", &lean_simple_fill, (void*)&body);"
    , "        assert(view2 != null && view2.entry == owned, \"second lookup must hit\");"
    , "        forget_the_cache_key(engine, \"dr|key\");"
    , "        assert(engine.tombs.len() == 1, \"retired entry with live reader must sit in tombs\");"
    , "        release_the_cache_body(view2);"
    , "        assert(engine.tombs.len() == 0, \"last release of retired entry must free it\");"
    , "        release_the_cache_body(view2);"
    , "        assert(engine.tombs.len() == 0, \"double release of retired view must be a safe no-op\");"
    , "        dispose_the_cache_engine(engine);"
    , "    };"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_engine_state_conformance_test.c3", generatedC3Source)]

end MokaSpec.EngineState
