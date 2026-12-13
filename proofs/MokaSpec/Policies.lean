import MokaSpec.Emit

namespace MokaSpec.Policies

open MokaSpec.Emit

/-!
  Formal model, declarative specification, proofs, conformance vectors, and
  C3 test generator for `moka_c3` policy logic:
  1. `create_the_cache_key` (`src/cache_engine.c3`)
  2. `exceeds_the_byte_budget` & `needs_the_eviction_for` (`src/cache_engine.c3`)
  3. TTL expiry & `lookup_fresh` / `create_the_cache_engine` (`src/cache_engine.c3`)
  4. `compress_the_ephemeral_body` thresholds (`src/compression.c3`)
  5. `evict_one` CLOCK sweep victim selection (`src/cache_engine.c3`)
-/

-- ============================================================================
-- Constants matching src/cache_engine.c3 and src/compression.c3
-- ============================================================================

def pipeByte : UInt8 := 0x7c
def compressMinBytes : Nat := 1024
def cachedBrotliQuality : Int := 5
def cachedBrotliWindow : Int := 22
def ephemeralCompressMinBytes : Nat := 2048
def ephemeralBrotliQuality : Int := 1
def ephemeralBrotliWindow : Int := 20
def shardCount : Nat := 128
def sweepWindow : Nat := 64

def szMax : Int := 9223372036854775807
def szMin : Int := -9223372036854775808
def u64Mod : Int := 18446744073709551616
def u64Max : Nat := 18446744073709551615
def secToMicro : Int := 1000000
def microToNano : Int := 1000
def secToNano : Nat := 1000000000

def maxTtlSeconds : Int := szMax / (secToNano : Int)

def wrapSigned64 (x : Int) : Int :=
  let r := x % u64Mod
  if r ≥ 9223372036854775808 then r - u64Mod else r

def satSigned64 (x : Int) : Int :=
  if x < szMin then szMin else if x > szMax then szMax else x

theorem wrapSigned64_eq_self {x : Int} (hlo : szMin ≤ x) (hhi : x ≤ szMax) :
    wrapSigned64 x = x := by
  unfold wrapSigned64 szMin szMax u64Mod at *
  dsimp only
  omega

theorem satSigned64_eq_self {x : Int} (hlo : szMin ≤ x) (hhi : x ≤ szMax) :
    satSigned64 x = x := by
  unfold satSigned64
  split
  · omega
  · split <;> omega

-- ============================================================================
-- 1. create_the_cache_key
-- ============================================================================

def createCacheKeyModel : List (List UInt8) → List UInt8
  | [] => []
  | [p] => p
  | p :: q :: rest => p ++ [pipeByte] ++ createCacheKeyModel (q :: rest)

def countByte (b : UInt8) : List UInt8 → Nat
  | [] => 0
  | x :: xs => (if x == b then 1 else 0) + countByte b xs

def createCacheKeySpec (parts : List (List UInt8)) : List UInt8 :=
  (parts.intersperse [pipeByte]).flatten

theorem createCacheKeyModel_eq_spec (parts : List (List UInt8)) :
    createCacheKeyModel parts = createCacheKeySpec parts := by
  unfold createCacheKeySpec
  match parts with
  | [] => rfl
  | [p] => simp [createCacheKeyModel]
  | p :: q :: rest =>
    have ih := createCacheKeyModel_eq_spec (q :: rest)
    unfold createCacheKeySpec at ih
    simp [createCacheKeyModel, List.intersperse, ih, List.append_assoc]

theorem createCacheKeyModel_length (parts : List (List UInt8)) :
    (createCacheKeyModel parts).length =
      (parts.map List.length).sum + (parts.length - 1) := by
  match parts with
  | [] => simp [createCacheKeyModel]
  | [p] => simp [createCacheKeyModel]
  | p :: q :: rest =>
    have ih := createCacheKeyModel_length (q :: rest)
    simp only [createCacheKeyModel, List.length_append, List.length_cons, List.length_nil,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem countByte_append (b : UInt8) (xs ys : List UInt8) :
    countByte b (xs ++ ys) = countByte b xs + countByte b ys := by
  induction xs with
  | nil => simp [countByte]
  | cons x xs ih =>
    simp [countByte, ih]
    omega

theorem createCacheKeyModel_pipe_count (parts : List (List UInt8)) :
    countByte pipeByte (createCacheKeyModel parts) =
      (parts.map (countByte pipeByte)).sum + (parts.length - 1) := by
  match parts with
  | [] => simp [createCacheKeyModel, countByte]
  | [p] => simp [createCacheKeyModel]
  | p :: q :: rest =>
    have ih := createCacheKeyModel_pipe_count (q :: rest)
    simp only [createCacheKeyModel, countByte_append, countByte, beq_self_eq_true, ↓reduceIte,
      List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem createCacheKeyModel_not_injective_with_pipe :
    ∃ a b : List (List UInt8),
      a ≠ b ∧ a.length = b.length ∧ createCacheKeyModel a = createCacheKeyModel b := by
  refine ⟨[[0x61, 0x7c, 0x62], [0x63]], [[0x61], [0x62, 0x7c, 0x63]], ?_, ?_, ?_⟩ <;> decide

theorem createCacheKeyModel_not_injective_empty_vs_singleton :
    ∃ a b : List (List UInt8), a ≠ b ∧ createCacheKeyModel a = createCacheKeyModel b := by
  refine ⟨[], [[]], ?_, ?_⟩ <;> decide

private theorem append_pipe_inj {a b ta tb : List UInt8}
    (ha : pipeByte ∉ a) (hb : pipeByte ∉ b)
    (heq : a ++ [pipeByte] ++ ta = b ++ [pipeByte] ++ tb) :
    a = b ∧ ta = tb := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      exact ⟨rfl, (List.cons.inj heq).2⟩
    | cons y bs =>
      simp only [List.nil_append, List.cons_append] at heq
      have hy : pipeByte = y := (List.cons.inj heq).1
      exfalso
      apply hb
      rw [hy]
      exact List.Mem.head bs
  | cons x xs ih =>
    cases b with
    | nil =>
      simp only [List.cons_append, List.nil_append] at heq
      have hx : x = pipeByte := (List.cons.inj heq).1
      exfalso
      apply ha
      rw [hx]
      exact List.Mem.head xs
    | cons y bs =>
      simp only [List.cons_append] at heq
      have hxy := List.cons.inj heq
      have ha' : pipeByte ∉ xs := fun h => ha (List.Mem.tail x h)
      have hb' : pipeByte ∉ bs := fun h => hb (List.Mem.tail y h)
      have hrec := ih ha' hb' hxy.2
      exact ⟨by rw [hxy.1, hrec.1], hrec.2⟩

theorem createCacheKeyModel_injective_when_pipe_free_nonempty
    {parts1 parts2 : List (List UInt8)}
    (hne1 : parts1 ≠ []) (hne2 : parts2 ≠ [])
    (hfree1 : ∀ p ∈ parts1, pipeByte ∉ p)
    (hfree2 : ∀ p ∈ parts2, pipeByte ∉ p)
    (heq : createCacheKeyModel parts1 = createCacheKeyModel parts2) :
    parts1 = parts2 := by
  induction parts1 generalizing parts2 with
  | nil => contradiction
  | cons p1 r1 ih =>
    cases parts2 with
    | nil => contradiction
    | cons p2 r2 =>
      have hp1 : pipeByte ∉ p1 := hfree1 p1 (List.Mem.head r1)
      have hp2 : pipeByte ∉ p2 := hfree2 p2 (List.Mem.head r2)
      cases r1 with
      | nil =>
        cases r2 with
        | nil =>
          simp only [createCacheKeyModel] at heq
          exact congrArg (fun x => [x]) heq
        | cons q2 t2 =>
          simp only [createCacheKeyModel] at heq
          exfalso
          apply hp1
          rw [heq]
          simp
      | cons q1 t1 =>
        cases r2 with
        | nil =>
          simp only [createCacheKeyModel] at heq
          exfalso
          apply hp2
          rw [← heq]
          simp
        | cons q2 t2 =>
          simp only [createCacheKeyModel] at heq
          have ⟨hp, htail⟩ := append_pipe_inj hp1 hp2 heq
          have hr1_ne : q1 :: t1 ≠ [] := List.cons_ne_nil q1 t1
          have hr2_ne : q2 :: t2 ≠ [] := List.cons_ne_nil q2 t2
          have hfr1 : ∀ p ∈ q1 :: t1, pipeByte ∉ p := fun p hp' => hfree1 p (List.Mem.tail p1 hp')
          have hfr2 : ∀ p ∈ q2 :: t2, pipeByte ∉ p := fun p hp' => hfree2 p (List.Mem.tail p2 hp')
          have hr := ih hr1_ne hr2_ne hfr1 hfr2 htail
          rw [hp, hr]

theorem createCacheKeyModel_injective_same_len_pipe_free
    {parts1 parts2 : List (List UInt8)}
    (hlen : parts1.length = parts2.length)
    (hfree1 : ∀ p ∈ parts1, pipeByte ∉ p)
    (hfree2 : ∀ p ∈ parts2, pipeByte ∉ p)
    (heq : createCacheKeyModel parts1 = createCacheKeyModel parts2) :
    parts1 = parts2 := by
  cases parts1 with
  | nil =>
    cases parts2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p1 r1 =>
    cases parts2 with
    | nil => simp at hlen
    | cons p2 r2 =>
      exact createCacheKeyModel_injective_when_pipe_free_nonempty
        (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hfree1 hfree2 heq

theorem createCacheKeyModel_multi_part_nonempty
    {parts : List (List UInt8)} (hlen : parts.length ≥ 2) :
    (createCacheKeyModel parts).length ≥ 1 := by
  have h := createCacheKeyModel_length parts
  omega

theorem createCacheKeyModel_empty_iff (parts : List (List UInt8)) :
    createCacheKeyModel parts = [] ↔ parts = [] ∨ parts = [[]] := by
  match parts with
  | [] => simp [createCacheKeyModel]
  | [p] => simp [createCacheKeyModel]
  | p :: q :: rest =>
    constructor
    · intro h
      have hlen : (createCacheKeyModel (p :: q :: rest)).length = 0 := by simp [h]
      have hge := createCacheKeyModel_length (p :: q :: rest)
      simp only [List.length_cons] at hge
      omega
    · intro h
      rcases h with h1 | h2
      · exact absurd h1 (List.cons_ne_nil _ _)
      · simp at h2

theorem createCacheKeyModel_pipe_free_unambiguous
    {parts1 parts2 : List (List UInt8)}
    (hne1 : parts1 ≠ []) (hne2 : parts2 ≠ [])
    (hfree1 : ∀ p ∈ parts1, pipeByte ∉ p)
    (hfree2 : ∀ p ∈ parts2, pipeByte ∉ p) :
    createCacheKeyModel parts1 = createCacheKeyModel parts2 ↔ parts1 = parts2 := by
  constructor
  · exact createCacheKeyModel_injective_when_pipe_free_nonempty hne1 hne2 hfree1 hfree2
  · intro h; rw [h]

theorem createCacheKeyModel_domain_separation
    {tag1 tag2 : List UInt8} {rest1 rest2 : List (List UInt8)}
    (hne : tag1 ≠ tag2)
    (hfree1 : ∀ p ∈ (tag1 :: rest1), pipeByte ∉ p)
    (hfree2 : ∀ p ∈ (tag2 :: rest2), pipeByte ∉ p) :
    createCacheKeyModel (tag1 :: rest1) ≠ createCacheKeyModel (tag2 :: rest2) := by
  intro heq
  have hparts := createCacheKeyModel_injective_when_pipe_free_nonempty
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) hfree1 hfree2 heq
  injection hparts with htag _
  exact hne htag

-- ============================================================================
-- 2. exceeds_the_byte_budget and needs_the_eviction_for
-- ============================================================================

def bufferByteCountModel (rawLen brotliLen : Int) : Int :=
  wrapSigned64 (rawLen + brotliLen)

def exceedsByteBudgetModel (maxBytes rawLen brotliLen : Int) : Bool :=
  if maxBytes ≤ 0 then false
  else if rawLen < 0 || brotliLen < 0 then true
  else if rawLen > maxBytes then true
  else brotliLen > wrapSigned64 (maxBytes - rawLen)

def needsEvictionForModel (count maxEntries byteCount maxBytes rawLen brotliLen : Int) : Bool :=
  if count ≥ maxEntries then true
  else if maxBytes ≤ 0 then false
  else if exceedsByteBudgetModel maxBytes rawLen brotliLen then true
  else
    let entryBytes := wrapSigned64 (rawLen + brotliLen)
    byteCount > wrapSigned64 (maxBytes - entryBytes)

def exceedsByteBudgetSpec (maxBytes rawLen brotliLen : Int) : Prop :=
  maxBytes > 0 ∧ rawLen + brotliLen > maxBytes

def admitsWithoutEvictionSpec (count maxEntries byteCount maxBytes rawLen brotliLen : Int) : Prop :=
  count < maxEntries ∧ (maxBytes ≤ 0 ∨ byteCount + (rawLen + brotliLen) ≤ maxBytes)

def needsEvictionForSpec (count maxEntries byteCount maxBytes rawLen brotliLen : Int) : Prop :=
  ¬ admitsWithoutEvictionSpec count maxEntries byteCount maxBytes rawLen brotliLen

theorem exceedsByteBudgetModel_iff_spec
    {maxBytes rawLen brotliLen : Int}
    (hraw : 0 ≤ rawLen) (hbrotli : 0 ≤ brotliLen)
    (hmax0 : 0 ≤ maxBytes) (hmaxhi : maxBytes ≤ szMax) :
    exceedsByteBudgetModel maxBytes rawLen brotliLen = true ↔
      exceedsByteBudgetSpec maxBytes rawLen brotliLen := by
  unfold exceedsByteBudgetModel exceedsByteBudgetSpec
  by_cases hmb : maxBytes ≤ 0
  · simp [hmb]; omega
  · have hpos : 0 < maxBytes := by omega
    have hnn : ¬ (rawLen < 0 ∨ brotliLen < 0) := by omega
    by_cases hr : rawLen > maxBytes
    · simp [hmb, hpos, hnn, hr]; omega
    · have hwrap : wrapSigned64 (maxBytes - rawLen) = maxBytes - rawLen :=
        wrapSigned64_eq_self (by unfold szMin; omega) (by omega)
      simp [hmb, hpos, hnn, hr, hwrap]; omega

theorem needsEvictionForModel_iff_spec
    {count maxEntries byteCount maxBytes rawLen brotliLen : Int}
    (hraw : 0 ≤ rawLen) (hbrotli : 0 ≤ brotliLen) (hbc : 0 ≤ byteCount)
    (hmax0 : 0 ≤ maxBytes) (hmaxhi : maxBytes ≤ szMax) :
    needsEvictionForModel count maxEntries byteCount maxBytes rawLen brotliLen = true ↔
      needsEvictionForSpec count maxEntries byteCount maxBytes rawLen brotliLen := by
  unfold needsEvictionForModel needsEvictionForSpec admitsWithoutEvictionSpec
  by_cases hc : count ≥ maxEntries
  · simp [hc]; omega
  · by_cases hmb : maxBytes ≤ 0
    · simp [hc, hmb]
    · have hpos : 0 < maxBytes := by omega
      by_cases hex : exceedsByteBudgetModel maxBytes rawLen brotliLen = true
      · have hexSpec := (exceedsByteBudgetModel_iff_spec hraw hbrotli hmax0 hmaxhi).mp hex
        unfold exceedsByteBudgetSpec at hexSpec
        simp [hc, hmb, hex]
        omega
      · have hexFalse : exceedsByteBudgetModel maxBytes rawLen brotliLen = false := by
          cases h : exceedsByteBudgetModel maxBytes rawLen brotliLen <;> simp_all
        have hnotSpec : ¬ exceedsByteBudgetSpec maxBytes rawLen brotliLen := by
          intro hs
          have ht := (exceedsByteBudgetModel_iff_spec hraw hbrotli hmax0 hmaxhi).mpr hs
          rw [ht] at hexFalse
          contradiction
        unfold exceedsByteBudgetSpec at hnotSpec
        have hentLe : rawLen + brotliLen ≤ maxBytes := by omega
        have hwrap1 : wrapSigned64 (rawLen + brotliLen) = rawLen + brotliLen :=
          wrapSigned64_eq_self (by unfold szMin; omega) (by omega)
        have hwrap2 : wrapSigned64 (maxBytes - (rawLen + brotliLen)) = maxBytes - (rawLen + brotliLen) :=
          wrapSigned64_eq_self (by unfold szMin; omega) (by omega)
        simp [hc, hmb, hexFalse, hwrap1, hwrap2]; omega

theorem exceeds_implies_needs_eviction
    {count maxEntries byteCount maxBytes rawLen brotliLen : Int}
    (hraw : 0 ≤ rawLen) (hbrotli : 0 ≤ brotliLen) (hbc : 0 ≤ byteCount)
    (hmax0 : 0 ≤ maxBytes) (hmaxhi : maxBytes ≤ szMax)
    (hex : exceedsByteBudgetModel maxBytes rawLen brotliLen = true) :
    needsEvictionForModel count maxEntries byteCount maxBytes rawLen brotliLen = true := by
  rw [exceedsByteBudgetModel_iff_spec hraw hbrotli hmax0 hmaxhi] at hex
  rw [needsEvictionForModel_iff_spec hraw hbrotli hbc hmax0 hmaxhi]
  unfold exceedsByteBudgetSpec at hex
  unfold needsEvictionForSpec admitsWithoutEvictionSpec
  omega

theorem zero_byte_count_no_eviction_when_within_budget
    {count maxEntries maxBytes rawLen brotliLen : Int}
    (hcap : count < maxEntries)
    (hraw : 0 ≤ rawLen) (hbrotli : 0 ≤ brotliLen)
    (hmax0 : 0 ≤ maxBytes) (hmaxhi : maxBytes ≤ szMax)
    (hnot : exceedsByteBudgetModel maxBytes rawLen brotliLen = false) :
    needsEvictionForModel count maxEntries 0 maxBytes rawLen brotliLen = false := by
  have hnotSpec : ¬ exceedsByteBudgetSpec maxBytes rawLen brotliLen := by
    intro hs
    have ht := (exceedsByteBudgetModel_iff_spec hraw hbrotli hmax0 hmaxhi).mpr hs
    rw [ht] at hnot
    contradiction
  have hnotNeeds : ¬ needsEvictionForSpec count maxEntries 0 maxBytes rawLen brotliLen := by
    unfold needsEvictionForSpec admitsWithoutEvictionSpec
    unfold exceedsByteBudgetSpec at hnotSpec
    omega
  by_cases hn : needsEvictionForModel count maxEntries 0 maxBytes rawLen brotliLen = true
  · have hs := (needsEvictionForModel_iff_spec hraw hbrotli (by omega) hmax0 hmaxhi).mp hn
    contradiction
  · cases h : needsEvictionForModel count maxEntries 0 maxBytes rawLen brotliLen
    · rfl
    · contradiction

theorem needsEvictionFor_overflow_safe_forall
    {count maxEntries byteCount maxBytes rawLen brotliLen : Int}
    (hbc : 0 ≤ byteCount) (hmax : 0 < maxBytes) (hmaxhi : maxBytes ≤ szMax)
    (hraw : 0 ≤ rawLen) (hbrotli : 0 ≤ brotliLen)
    (hover : byteCount + (rawLen + brotliLen) > maxBytes) :
    needsEvictionForModel count maxEntries byteCount maxBytes rawLen brotliLen = true := by
  rw [needsEvictionForModel_iff_spec hraw hbrotli hbc (by omega) hmaxhi]
  unfold needsEvictionForSpec admitsWithoutEvictionSpec
  omega

theorem putEntry_budget_no_overflow
    {count maxEntries byteCount maxBytes rawLen brotliLen : Int}
    (hbc : 0 ≤ byteCount) (hmax0 : 0 ≤ maxBytes) (hmaxhi : maxBytes ≤ szMax)
    (hraw : 0 ≤ rawLen) (hbrotli : 0 ≤ brotliLen)
    (hfit : needsEvictionForModel count maxEntries byteCount maxBytes rawLen brotliLen = false) :
    count < maxEntries ∧
    (maxBytes > 0 → rawLen + brotliLen ≤ szMax ∧ byteCount + (rawLen + brotliLen) ≤ maxBytes ∧ byteCount + (rawLen + brotliLen) ≤ szMax) := by
  have hnotSpec : ¬ needsEvictionForSpec count maxEntries byteCount maxBytes rawLen brotliLen := by
    intro hs
    have ht := (needsEvictionForModel_iff_spec hraw hbrotli hbc hmax0 hmaxhi).mpr hs
    rw [ht] at hfit
    contradiction
  unfold needsEvictionForSpec admitsWithoutEvictionSpec at hnotSpec
  have hadm : count < maxEntries ∧ (maxBytes ≤ 0 ∨ byteCount + (rawLen + brotliLen) ≤ maxBytes) := by
    by_cases h : count < maxEntries ∧ (maxBytes ≤ 0 ∨ byteCount + (rawLen + brotliLen) ≤ maxBytes)
    · exact h
    · exact absurd h hnotSpec
  refine ⟨hadm.1, fun hpos => ?_⟩
  rcases hadm.2 with hle | hsum
  · omega
  · omega

-- ============================================================================
-- 3. Constructor limit validation, TTL expiry predicate, and saturating Clock
-- ============================================================================

def acceptEngineTtlModel (ttlSec : Int) : Bool :=
  1 ≤ ttlSec && ttlSec ≤ maxTtlSeconds

def acceptEngineLimitsModel (maxEntries ttlSec : Int) : Bool :=
  1 ≤ maxEntries && acceptEngineTtlModel ttlSec

def acceptBudgetEngineLimitsModel (maxEntries ttlSec maxBytes : Int) : Bool :=
  1 ≤ maxEntries && acceptEngineTtlModel ttlSec && 1 ≤ maxBytes

def isFreshModel (now expiresAt : Nat) : Bool :=
  now < expiresAt

def isExpiredModel (now expiresAt : Nat) : Bool :=
  now ≥ expiresAt

def addDurationSaturatingModel (base : Nat) (ttlSec : Int) : Nat :=
  let durUs : Int := wrapSigned64 (ttlSec * secToMicro)
  let durNs : Int := satSigned64 (durUs * microToNano)
  if durNs ≤ 0 then min base u64Max
  else min (base + durNs.toNat) u64Max

def computeExpiresAtModel (createdAt : Nat) (ttlSec : Int) : Nat :=
  addDurationSaturatingModel createdAt ttlSec

def isFreshSpec (now expiresAt : Nat) : Prop :=
  now < expiresAt

def isExpiredSpec (now expiresAt : Nat) : Prop :=
  ¬ isFreshSpec now expiresAt

def ttlSafeRangeSpec (ttlSec : Int) : Prop :=
  1 ≤ ttlSec ∧ ttlSec * (secToNano : Int) ≤ szMax

def engineLimitsValidSpec (maxEntries ttlSec : Int) : Prop :=
  1 ≤ maxEntries ∧ ttlSafeRangeSpec ttlSec

def budgetEngineLimitsValidSpec (maxEntries ttlSec maxBytes : Int) : Prop :=
  1 ≤ maxEntries ∧ ttlSafeRangeSpec ttlSec ∧ 1 ≤ maxBytes

theorem acceptEngineTtlModel_iff_safeRange (ttlSec : Int) :
    acceptEngineTtlModel ttlSec = true ↔ ttlSafeRangeSpec ttlSec := by
  unfold acceptEngineTtlModel ttlSafeRangeSpec maxTtlSeconds secToNano szMax
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem acceptEngineLimitsModel_iff_spec (maxEntries ttlSec : Int) :
    acceptEngineLimitsModel maxEntries ttlSec = true ↔
      engineLimitsValidSpec maxEntries ttlSec := by
  unfold acceptEngineLimitsModel engineLimitsValidSpec
  rw [Bool.and_eq_true, decide_eq_true_eq, acceptEngineTtlModel_iff_safeRange]

theorem acceptBudgetEngineLimitsModel_iff_spec (maxEntries ttlSec maxBytes : Int) :
    acceptBudgetEngineLimitsModel maxEntries ttlSec maxBytes = true ↔
      budgetEngineLimitsValidSpec maxEntries ttlSec maxBytes := by
  unfold acceptBudgetEngineLimitsModel budgetEngineLimitsValidSpec
  simp only [Bool.and_eq_true, decide_eq_true_eq, acceptEngineTtlModel_iff_safeRange, and_assoc]

theorem addDurationSaturating_bounded (base : Nat) (ttlSec : Int) :
    addDurationSaturatingModel base ttlSec ≤ u64Max := by
  unfold addDurationSaturatingModel
  dsimp only
  split <;> exact Nat.min_le_right _ _

theorem addDurationSaturating_monotone {base : Nat} {ttlSec : Int}
    (hbase : base ≤ u64Max) (ht : ttlSafeRangeSpec ttlSec) :
    base ≤ addDurationSaturatingModel base ttlSec := by
  rcases ht with ⟨ht1, ht2⟩
  unfold addDurationSaturatingModel
  dsimp only
  have h1 : szMin ≤ ttlSec * secToMicro := by unfold szMin secToMicro; omega
  have h2 : ttlSec * secToMicro ≤ szMax := by
    unfold secToMicro secToNano szMax at *; omega
  rw [wrapSigned64_eq_self h1 h2]
  have hmul : ttlSec * secToMicro * microToNano = ttlSec * (secToNano : Int) := by
    unfold secToMicro microToNano secToNano; omega
  rw [hmul]
  have h3 : szMin ≤ ttlSec * (secToNano : Int) := by unfold szMin secToNano; omega
  rw [satSigned64_eq_self h3 ht2]
  have hpos : ¬ (ttlSec * (secToNano : Int) ≤ 0) := by unfold secToNano; omega
  simp only [hpos, ↓reduceIte]
  exact Nat.le_min.mpr ⟨Nat.le_add_right _ _, hbase⟩

theorem addDurationSaturating_exact
    {base : Nat} {ttlSec : Int}
    (ht : ttlSafeRangeSpec ttlSec)
    (hbound : base + ttlSec.toNat * secToNano ≤ u64Max) :
    addDurationSaturatingModel base ttlSec = base + ttlSec.toNat * secToNano := by
  rcases ht with ⟨ht1, ht2⟩
  unfold addDurationSaturatingModel
  dsimp only
  have h1 : szMin ≤ ttlSec * secToMicro := by unfold szMin secToMicro; omega
  have h2 : ttlSec * secToMicro ≤ szMax := by
    unfold secToMicro secToNano szMax at *; omega
  rw [wrapSigned64_eq_self h1 h2]
  have hmul : ttlSec * secToMicro * microToNano = ttlSec * (secToNano : Int) := by
    unfold secToMicro microToNano secToNano; omega
  rw [hmul]
  have h3 : szMin ≤ ttlSec * (secToNano : Int) := by unfold szMin secToNano; omega
  rw [satSigned64_eq_self h3 ht2]
  have hpos : ¬ (ttlSec * (secToNano : Int) ≤ 0) := by unfold secToNano; omega
  simp only [hpos, ↓reduceIte]
  have hnat : (ttlSec * (secToNano : Int)).toNat = ttlSec.toNat * secToNano := by
    have htn : (ttlSec.toNat : Int) = ttlSec := Int.toNat_of_nonneg (by omega)
    unfold secToNano at *; omega
  rw [hnat]
  exact Nat.min_eq_left hbound

theorem addDurationSaturating_saturates
    {base : Nat} {ttlSec : Int}
    (ht : ttlSafeRangeSpec ttlSec)
    (hover : u64Max ≤ base + ttlSec.toNat * secToNano) :
    addDurationSaturatingModel base ttlSec = u64Max := by
  rcases ht with ⟨ht1, ht2⟩
  unfold addDurationSaturatingModel
  dsimp only
  have h1 : szMin ≤ ttlSec * secToMicro := by unfold szMin secToMicro; omega
  have h2 : ttlSec * secToMicro ≤ szMax := by
    unfold secToMicro secToNano szMax at *; omega
  rw [wrapSigned64_eq_self h1 h2]
  have hmul : ttlSec * secToMicro * microToNano = ttlSec * (secToNano : Int) := by
    unfold secToMicro microToNano secToNano; omega
  rw [hmul]
  have h3 : szMin ≤ ttlSec * (secToNano : Int) := by unfold szMin secToNano; omega
  rw [satSigned64_eq_self h3 ht2]
  have hpos : ¬ (ttlSec * (secToNano : Int) ≤ 0) := by unfold secToNano; omega
  simp only [hpos, ↓reduceIte]
  have hnat : (ttlSec * (secToNano : Int)).toNat = ttlSec.toNat * secToNano := by
    have htn : (ttlSec.toNat : Int) = ttlSec := Int.toNat_of_nonneg (by omega)
    unfold secToNano at *; omega
  rw [hnat]
  exact Nat.min_eq_right hover

theorem computeExpiresAtModel_eq_add
    {createdAt : Nat} {ttlSec : Int}
    (ht : ttlSafeRangeSpec ttlSec)
    (hbound : createdAt + ttlSec.toNat * secToNano ≤ u64Max) :
    computeExpiresAtModel createdAt ttlSec = createdAt + ttlSec.toNat * secToNano :=
  addDurationSaturating_exact ht hbound

theorem fresh_within_ttl_window
    {createdAt now : Nat} {ttlSec : Int}
    (ht : ttlSafeRangeSpec ttlSec)
    (hbound : createdAt + ttlSec.toNat * secToNano ≤ u64Max)
    (hwin : now < createdAt + ttlSec.toNat * secToNano) :
    isFreshModel now (computeExpiresAtModel createdAt ttlSec) = true := by
  rw [computeExpiresAtModel_eq_add ht hbound]
  unfold isFreshModel
  simp [hwin]

theorem expired_at_or_after_ttl_window
    {createdAt now : Nat} {ttlSec : Int}
    (ht : ttlSafeRangeSpec ttlSec)
    (hbound : createdAt + ttlSec.toNat * secToNano ≤ u64Max)
    (hafter : createdAt + ttlSec.toNat * secToNano ≤ now) :
    isExpiredModel now (computeExpiresAtModel createdAt ttlSec) = true := by
  rw [computeExpiresAtModel_eq_add ht hbound]
  unfold isExpiredModel
  simp [hafter]

theorem accepted_ttl_never_prematurely_expires
    {createdAt : Nat} {ttlSec : Int}
    (hacc : acceptEngineTtlModel ttlSec = true)
    (hltMax : createdAt < u64Max) :
    isFreshModel createdAt (computeExpiresAtModel createdAt ttlSec) = true ∧
    isExpiredModel createdAt (computeExpiresAtModel createdAt ttlSec) = false := by
  have ht := (acceptEngineTtlModel_iff_safeRange ttlSec).mp hacc
  rcases ht with ⟨ht1, ht2⟩
  have h1 : szMin ≤ ttlSec * secToMicro := by unfold szMin secToMicro; omega
  have h2 : ttlSec * secToMicro ≤ szMax := by
    unfold secToMicro secToNano szMax at *; omega
  have hmul : ttlSec * secToMicro * microToNano = ttlSec * (secToNano : Int) := by
    unfold secToMicro microToNano secToNano; omega
  have h3 : szMin ≤ ttlSec * (secToNano : Int) := by unfold szMin secToNano; omega
  have hpos : ¬ (ttlSec * (secToNano : Int) ≤ 0) := by unfold secToNano; omega
  have hnatPos : 0 < (ttlSec * (secToNano : Int)).toNat := by unfold secToNano; omega
  have hcomp : computeExpiresAtModel createdAt ttlSec =
      min (createdAt + (ttlSec * (secToNano : Int)).toNat) u64Max := by
    unfold computeExpiresAtModel addDurationSaturatingModel
    dsimp only
    rw [wrapSigned64_eq_self h1 h2, hmul, satSigned64_eq_self h3 ht2]
    simp [hpos]
  have hstrict : createdAt < computeExpiresAtModel createdAt ttlSec := by
    rw [hcomp]
    exact Nat.lt_min.mpr ⟨Nat.lt_add_of_pos_right hnatPos, hltMax⟩
  unfold isFreshModel isExpiredModel
  constructor
  · simp [hstrict]
  · simp; omega

-- ============================================================================
-- 4. Cached and ephemeral Brotli compression policies (src/compression.c3)
-- ============================================================================

inductive BrotliEncodeOutcome where
  | failed : BrotliEncodeOutcome
  | encoded (len : Nat) : BrotliEncodeOutcome
  deriving Repr, DecidableEq

structure BrotliCodec where
  encode : Int → Int → List UInt8 → BrotliEncodeOutcome
  decode : List UInt8 → Option (List UInt8)

def BrotliCodec.sound (c : BrotliCodec) : Prop :=
  ∀ q w raw outLen, c.encode q w raw = .encoded outLen → 0 < outLen →
    ∃ bs, bs.length = outLen ∧ c.decode bs = some raw

inductive CachedBrotliStatus where
  | ok
  | invalidInput
  | compressionFailed
  | notSmaller
  | outOfMemory
  deriving Repr, DecidableEq

structure CachedBrotliResult where
  status : CachedBrotliStatus
  outputLen : Nat
  quality : Int
  window : Int
  leaked : Bool
  deriving Repr, DecidableEq

def compressBytesWithBrotliModel
    (rawLen : Nat) (inputNull : Bool) (maxCompressed : Nat)
    (allocOk reallocOk : Bool) (encodeOutcome : BrotliEncodeOutcome) : CachedBrotliResult :=
  if rawLen == 0 || inputNull then
    { status := .invalidInput, outputLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
  else if maxCompressed == 0 || maxCompressed > szMax.toNat then
    { status := .compressionFailed, outputLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
  else if !allocOk then
    { status := .outOfMemory, outputLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
  else
    -- defer catch alloc::free(allocator, compressed_bytes.ptr) guarantees leaked := false on all error exits
    match encodeOutcome with
    | .failed =>
      { status := .compressionFailed, outputLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
    | .encoded encLen =>
      if encLen == 0 || encLen ≥ rawLen then
        { status := .notSmaller, outputLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
      else if !reallocOk then
        { status := .outOfMemory, outputLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
      else
        { status := .ok, outputLen := encLen, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }

structure CacheEntryCompressionResult where
  accepted : Bool
  attemptedCompress : Bool
  brotliLen : Nat
  quality : Int
  window : Int
  leaked : Bool
  deriving Repr, DecidableEq

def createCacheEntryCompressionModel
    (rawLen : Nat) (maxCompressed : Nat)
    (allocOk reallocOk : Bool) (encodeOutcome : BrotliEncodeOutcome) : CacheEntryCompressionResult :=
  if rawLen == 0 then
    { accepted := false, attemptedCompress := false, brotliLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
  else if rawLen < compressMinBytes then
    { accepted := true, attemptedCompress := false, brotliLen := 0, quality := cachedBrotliQuality, window := cachedBrotliWindow, leaked := false }
  else
    let res := compressBytesWithBrotliModel rawLen false maxCompressed allocOk reallocOk encodeOutcome
    match res.status with
    | .ok => { accepted := true, attemptedCompress := true, brotliLen := res.outputLen, quality := res.quality, window := res.window, leaked := res.leaked }
    | _ => { accepted := true, attemptedCompress := true, brotliLen := 0, quality := res.quality, window := res.window, leaked := res.leaked }

theorem compressBytesWithBrotli_no_leak
    (rawLen : Nat) (inputNull : Bool) (maxCompressed : Nat)
    (allocOk reallocOk : Bool) (encodeOutcome : BrotliEncodeOutcome) :
    (compressBytesWithBrotliModel rawLen inputNull maxCompressed allocOk reallocOk encodeOutcome).leaked = false := by
  unfold compressBytesWithBrotliModel
  cases inputNull <;> cases allocOk <;> cases reallocOk <;> cases encodeOutcome with
  | failed =>
    by_cases h0 : rawLen = 0 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      simp [h0, hmax, hhi]
  | encoded encLen =>
    by_cases h0 : rawLen = 0 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      by_cases he0 : encLen = 0 <;> by_cases hege : encLen ≥ rawLen <;>
      simp [h0, hmax, hhi, he0, hege]

theorem compressBytesWithBrotli_params_and_shrinkage
    {rawLen : Nat} {inputNull : Bool} {maxCompressed : Nat}
    {allocOk reallocOk : Bool} {encodeOutcome : BrotliEncodeOutcome}
    (hok : (compressBytesWithBrotliModel rawLen inputNull maxCompressed allocOk reallocOk encodeOutcome).status = .ok) :
    let r := compressBytesWithBrotliModel rawLen inputNull maxCompressed allocOk reallocOk encodeOutcome
    rawLen > 0 ∧ inputNull = false ∧
    0 < maxCompressed ∧ maxCompressed ≤ szMax.toNat ∧
    allocOk = true ∧ reallocOk = true ∧
    r.quality = 5 ∧ r.window = 22 ∧
    0 < r.outputLen ∧ r.outputLen < rawLen ∧ r.leaked = false := by
  unfold compressBytesWithBrotliModel cachedBrotliQuality cachedBrotliWindow at hok ⊢
  cases inputNull <;> cases allocOk <;> cases reallocOk <;> cases encodeOutcome with
  | failed =>
    by_cases h0 : rawLen = 0 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      simp [h0, hmax, hhi] at hok
  | encoded encLen =>
    by_cases h0 : rawLen = 0 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      by_cases he0 : encLen = 0 <;> by_cases hege : encLen ≥ rawLen <;>
      simp [h0, hmax, hhi, he0, hege] at hok ⊢ <;> omega

theorem compressBytesWithBrotli_invalid_input
    {rawLen : Nat} {inputNull : Bool} {maxCompressed : Nat}
    {allocOk reallocOk : Bool} {encodeOutcome : BrotliEncodeOutcome}
    (hinv : rawLen = 0 ∨ inputNull = true) :
    (compressBytesWithBrotliModel rawLen inputNull maxCompressed allocOk reallocOk encodeOutcome).status = .invalidInput := by
  unfold compressBytesWithBrotliModel
  rcases hinv with rfl | rfl <;> simp

theorem compressBytesWithBrotli_params
    (rawLen : Nat) (inputNull : Bool) (maxCompressed : Nat)
    (allocOk reallocOk : Bool) (encodeOutcome : BrotliEncodeOutcome) :
    (compressBytesWithBrotliModel rawLen inputNull maxCompressed allocOk reallocOk encodeOutcome).quality = 5 ∧
    (compressBytesWithBrotliModel rawLen inputNull maxCompressed allocOk reallocOk encodeOutcome).window = 22 := by
  unfold compressBytesWithBrotliModel cachedBrotliQuality cachedBrotliWindow
  cases inputNull <;> cases allocOk <;> cases reallocOk <;> cases encodeOutcome with
  | failed =>
    by_cases h0 : rawLen = 0 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      simp [h0, hmax, hhi]
  | encoded encLen =>
    by_cases h0 : rawLen = 0 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      by_cases he0 : encLen = 0 <;> by_cases hege : encLen ≥ rawLen <;>
      simp [h0, hmax, hhi, he0, hege]

theorem createCacheEntry_threshold_and_shrinkage
    (rawLen maxCompressed : Nat) (allocOk reallocOk : Bool) (encodeOutcome : BrotliEncodeOutcome) :
    let r := createCacheEntryCompressionModel rawLen maxCompressed allocOk reallocOk encodeOutcome
    r.leaked = false ∧
    (rawLen = 0 → r.accepted = false ∧ r.attemptedCompress = false ∧ r.brotliLen = 0) ∧
    (0 < rawLen ∧ rawLen < 1024 → r.accepted = true ∧ r.attemptedCompress = false ∧ r.brotliLen = 0) ∧
    (rawLen ≥ 1024 → r.accepted = true ∧ r.attemptedCompress = true ∧ r.quality = 5 ∧ r.window = 22 ∧
      (r.brotliLen = 0 ∨ (0 < r.brotliLen ∧ r.brotliLen < rawLen))) := by
  unfold createCacheEntryCompressionModel compressMinBytes
  by_cases h0 : rawLen = 0
  · subst h0; simp [cachedBrotliQuality, cachedBrotliWindow]
  · have h0' : (rawLen == 0) = false := beq_false_of_ne h0
    by_cases hlt : rawLen < 1024
    · simp [h0', hlt]; exact h0
    · simp only [h0', hlt, Bool.false_eq_true, ↓reduceIte]
      have hnl := compressBytesWithBrotli_no_leak rawLen false maxCompressed allocOk reallocOk encodeOutcome
      have ⟨hq, hw⟩ := compressBytesWithBrotli_params rawLen false maxCompressed allocOk reallocOk encodeOutcome
      cases hst : (compressBytesWithBrotliModel rawLen false maxCompressed allocOk reallocOk encodeOutcome).status with
      | ok =>
        have hok := compressBytesWithBrotli_params_and_shrinkage hst
        dsimp only at hok
        simp only [hnl, hq, hw]
        exact ⟨trivial, fun h => absurd h h0, fun ⟨_, h⟩ => h.elim, fun _ => ⟨trivial, trivial, trivial, trivial, Or.inr ⟨hok.2.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.2.1⟩⟩⟩
      | invalidInput =>
        simp only [hnl, hq, hw]
        exact ⟨trivial, fun h => absurd h h0, fun ⟨_, h⟩ => h.elim, fun _ => ⟨trivial, trivial, trivial, trivial, Or.inl trivial⟩⟩
      | compressionFailed =>
        simp only [hnl, hq, hw]
        exact ⟨trivial, fun h => absurd h h0, fun ⟨_, h⟩ => h.elim, fun _ => ⟨trivial, trivial, trivial, trivial, Or.inl trivial⟩⟩
      | notSmaller =>
        simp only [hnl, hq, hw]
        exact ⟨trivial, fun h => absurd h h0, fun ⟨_, h⟩ => h.elim, fun _ => ⟨trivial, trivial, trivial, trivial, Or.inl trivial⟩⟩
      | outOfMemory =>
        simp only [hnl, hq, hw]
        exact ⟨trivial, fun h => absurd h h0, fun ⟨_, h⟩ => h.elim, fun _ => ⟨trivial, trivial, trivial, trivial, Or.inl trivial⟩⟩

structure EphemeralDecision where
  attempted : Bool
  isBrotli : Bool
  outputLen : Nat
  returnsInputSlice : Bool
  quality : Int
  window : Int
  leaked : Bool
  deriving Repr, DecidableEq

def compressEphemeralDecisionModel
    (rawLen : Nat) (wantsBrotli : Bool) (maxCompressed : Nat) (allocOk : Bool)
    (encodeOutcome : BrotliEncodeOutcome) : EphemeralDecision :=
  if !wantsBrotli || rawLen < ephemeralCompressMinBytes then
    { attempted := false, isBrotli := false, outputLen := rawLen, returnsInputSlice := true
    , quality := ephemeralBrotliQuality, window := ephemeralBrotliWindow, leaked := false }
  else if maxCompressed == 0 || maxCompressed > szMax.toNat then
    { attempted := false, isBrotli := false, outputLen := rawLen, returnsInputSlice := true
    , quality := ephemeralBrotliQuality, window := ephemeralBrotliWindow, leaked := false }
  else if !allocOk then
    { attempted := false, isBrotli := false, outputLen := rawLen, returnsInputSlice := true
    , quality := ephemeralBrotliQuality, window := ephemeralBrotliWindow, leaked := false }
  else
    match encodeOutcome with
    | .failed =>
      { attempted := true, isBrotli := false, outputLen := rawLen, returnsInputSlice := true
      , quality := ephemeralBrotliQuality, window := ephemeralBrotliWindow, leaked := false }
    | .encoded encLen =>
      if encLen == 0 || encLen ≥ rawLen then
        { attempted := true, isBrotli := false, outputLen := rawLen, returnsInputSlice := true
        , quality := ephemeralBrotliQuality, window := ephemeralBrotliWindow, leaked := false }
      else
        { attempted := true, isBrotli := true, outputLen := encLen, returnsInputSlice := false
        , quality := ephemeralBrotliQuality, window := ephemeralBrotliWindow, leaked := false }

def ephemeralCompressionPermittedSpec
    (rawLen : Nat) (wantsBrotli : Bool) (maxCompressed : Nat) (allocOk : Bool)
    (encodeOutcome : BrotliEncodeOutcome) : Prop :=
  wantsBrotli = true ∧
  rawLen ≥ 2048 ∧
  0 < maxCompressed ∧ maxCompressed ≤ szMax.toNat ∧
  allocOk = true ∧
  ∃ encLen, encodeOutcome = .encoded encLen ∧ 0 < encLen ∧ encLen < rawLen

def ephemeralDecisionValidSpec
    (rawLen : Nat) (wantsBrotli : Bool) (maxCompressed : Nat) (allocOk : Bool)
    (encodeOutcome : BrotliEncodeOutcome) (d : EphemeralDecision) : Prop :=
  (d.isBrotli = true ↔
    ephemeralCompressionPermittedSpec rawLen wantsBrotli maxCompressed allocOk encodeOutcome) ∧
  (d.isBrotli = true → 0 < d.outputLen ∧ d.outputLen < rawLen) ∧
  (d.isBrotli = false → d.outputLen = rawLen ∧ d.returnsInputSlice = true) ∧
  (d.attempted = true →
    wantsBrotli = true ∧ rawLen ≥ 2048 ∧ 0 < maxCompressed ∧ maxCompressed ≤ szMax.toNat ∧
    allocOk = true ∧ d.quality = 1 ∧ d.window = 20) ∧
  d.leaked = false

theorem compressEphemeral_meets_spec
    (rawLen : Nat) (wantsBrotli : Bool) (maxCompressed : Nat) (allocOk : Bool)
    (encodeOutcome : BrotliEncodeOutcome) :
    ephemeralDecisionValidSpec rawLen wantsBrotli maxCompressed allocOk encodeOutcome
      (compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk encodeOutcome) := by
  unfold compressEphemeralDecisionModel ephemeralDecisionValidSpec
    ephemeralCompressionPermittedSpec ephemeralCompressMinBytes
    ephemeralBrotliQuality ephemeralBrotliWindow
  cases wantsBrotli <;> cases allocOk <;> cases encodeOutcome with
  | failed =>
    by_cases hlen : rawLen < 2048 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      simp [hlen, hmax, hhi] <;> omega
  | encoded encLen =>
    by_cases hlen : rawLen < 2048 <;> by_cases hmax : maxCompressed = 0 <;> by_cases hhi : maxCompressed > szMax.toNat <;>
      by_cases he0 : encLen = 0 <;> by_cases hege : encLen ≥ rawLen <;>
      simp [hlen, hmax, hhi, he0, hege] <;> omega

theorem compressEphemeral_strict_shrinkage
    {rawLen : Nat} {wantsBrotli : Bool} {maxCompressed : Nat} {allocOk : Bool}
    {encodeOutcome : BrotliEncodeOutcome}
    (h : (compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk encodeOutcome).isBrotli = true) :
    0 < (compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk encodeOutcome).outputLen ∧
    (compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk encodeOutcome).outputLen < rawLen :=
  (compressEphemeral_meets_spec rawLen wantsBrotli maxCompressed allocOk encodeOutcome).2.1 h

theorem compressEphemeral_no_negotiation_never_brotli
    (rawLen maxCompressed : Nat) (allocOk : Bool) (encodeOutcome : BrotliEncodeOutcome) :
    let d := compressEphemeralDecisionModel rawLen false maxCompressed allocOk encodeOutcome
    d.isBrotli = false ∧ d.attempted = false ∧ d.outputLen = rawLen ∧ d.returnsInputSlice = true := by
  simp [compressEphemeralDecisionModel]

theorem compressEphemeral_below_threshold_never_attempts
    {rawLen : Nat} (hlt : rawLen < 2048) (wantsBrotli : Bool)
    (maxCompressed : Nat) (allocOk : Bool) (encodeOutcome : BrotliEncodeOutcome) :
    let d := compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk encodeOutcome
    d.isBrotli = false ∧ d.attempted = false ∧ d.outputLen = rawLen ∧ d.returnsInputSlice = true := by
  have hlt' : rawLen < ephemeralCompressMinBytes := hlt
  cases wantsBrotli <;> simp [compressEphemeralDecisionModel, hlt']

theorem compressEphemeral_equal_size_rejected
    (rawLen maxCompressed : Nat) (wantsBrotli allocOk : Bool) :
    let d := compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk (.encoded rawLen)
    d.isBrotli = false ∧ d.outputLen = rawLen ∧ d.returnsInputSlice = true := by
  have hspec := compressEphemeral_meets_spec rawLen wantsBrotli maxCompressed allocOk (.encoded rawLen)
  rcases hspec with ⟨hiff, _, hraw, _, _⟩
  have hfalse : (compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk (.encoded rawLen)).isBrotli = false := by
    by_cases hb : (compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk (.encoded rawLen)).isBrotli = true
    · obtain ⟨_, _, _, _, _, enc, heq, _, hlt⟩ := hiff.mp hb
      cases heq
      omega
    · cases hbv : (compressEphemeralDecisionModel rawLen wantsBrotli maxCompressed allocOk (.encoded rawLen)).isBrotli
      · rfl
      · contradiction
  exact ⟨hfalse, hraw hfalse⟩

theorem compressEphemeral_boundary_general
    (wantsBrotli allocOk : Bool) (maxCompressed : Nat) (encodeOutcome : BrotliEncodeOutcome) :
    let dBelow := compressEphemeralDecisionModel 2047 wantsBrotli maxCompressed allocOk encodeOutcome
    let dAt := compressEphemeralDecisionModel 2048 wantsBrotli maxCompressed allocOk encodeOutcome
    (dBelow.attempted = false ∧ dBelow.isBrotli = false ∧ dBelow.returnsInputSlice = true) ∧
    (wantsBrotli = true → 0 < maxCompressed → maxCompressed ≤ szMax.toNat → allocOk = true →
      (∀ encLen, encodeOutcome = .encoded encLen → 0 < encLen → encLen < 2048 →
        dAt.attempted = true ∧ dAt.isBrotli = true ∧ dAt.outputLen = encLen ∧
        dAt.quality = 1 ∧ dAt.window = 20)) := by
  constructor
  · have h := compressEphemeral_below_threshold_never_attempts (by omega : 2047 < 2048) wantsBrotli maxCompressed allocOk encodeOutcome
    exact ⟨h.2.1, h.1, h.2.2.2⟩
  · intro hw hmax hhi halloc encLen heq h0 hlt
    subst hw halloc heq
    unfold compressEphemeralDecisionModel ephemeralCompressMinBytes ephemeralBrotliQuality ephemeralBrotliWindow
    have hmax0 : maxCompressed ≠ 0 := by omega
    have hnotHi : ¬ (maxCompressed > szMax.toNat) := by omega
    have he0 : encLen ≠ 0 := by omega
    have hnotGe : ¬ (encLen ≥ 2048) := by omega
    simp [hmax0, hnotHi, he0, hnotGe]

theorem compressEphemeral_roundtrip_when_sound
    {c : BrotliCodec} (hsound : c.sound)
    {raw : List UInt8} {wantsBrotli : Bool} {maxCompressed : Nat} {allocOk : Bool}
    (hb : (compressEphemeralDecisionModel raw.length wantsBrotli maxCompressed allocOk
      (c.encode ephemeralBrotliQuality ephemeralBrotliWindow raw)).isBrotli = true) :
    ∃ bs, bs.length =
      (compressEphemeralDecisionModel raw.length wantsBrotli maxCompressed allocOk
        (c.encode ephemeralBrotliQuality ephemeralBrotliWindow raw)).outputLen ∧
      c.decode bs = some raw := by
  have hspec := compressEphemeral_meets_spec raw.length wantsBrotli maxCompressed allocOk
    (c.encode ephemeralBrotliQuality ephemeralBrotliWindow raw)
  obtain ⟨hw, hge, hmax, hhi, halloc, encLen, henc, h0, hlt⟩ := hspec.1.mp hb
  have hd : (compressEphemeralDecisionModel raw.length wantsBrotli maxCompressed allocOk
      (c.encode ephemeralBrotliQuality ephemeralBrotliWindow raw)).outputLen = encLen := by
    subst hw halloc
    unfold compressEphemeralDecisionModel ephemeralCompressMinBytes
    rw [henc]
    have hnotLt : ¬ (raw.length < 2048) := by omega
    have hmax0 : maxCompressed ≠ 0 := by omega
    have hnotHi : ¬ (maxCompressed > szMax.toNat) := by omega
    have he0 : encLen ≠ 0 := by omega
    have hnotGe : ¬ (encLen ≥ raw.length) := by omega
    simp [hnotLt, hmax0, hnotHi, he0, hnotGe]
  rw [hd]
  exact hsound ephemeralBrotliQuality ephemeralBrotliWindow raw encLen henc h0

-- ============================================================================
-- 5. CLOCK eviction victim choice (evict_one in src/cache_engine.c3)
-- ============================================================================

structure EvictResult where
  victimIdx : Option Nat
  nextCursor : Nat
  deriving Repr, DecidableEq

structure EvictScanState where
  seen : Nat
  lastIdx : Nat
  victim : Option (Nat × Nat) -- (expiresAt, idx)
  expiredFound : Option (Nat × Nat) -- (idx, nextCursor)
  deriving Repr, DecidableEq

def evictPassStep (total start now : Nat) (pass0 : Bool)
    (st : EvictScanState) (item : Nat × Nat) : EvictScanState :=
  if st.expiredFound.isSome || st.seen ≥ sweepWindow then
    st
  else
    let exp := item.1
    let idx := item.2
    let inWin := if pass0 then idx ≥ start else idx < start
    if !inWin then
      st
    else if now ≥ exp then
      { st with lastIdx := idx, expiredFound := some (idx, (idx + 1) % total) }
    else
      let nextVictim :=
        match st.victim with
        | none => some (exp, idx)
        | some (vExp, _) => if exp < vExp then some (exp, idx) else st.victim
      { st with lastIdx := idx, victim := nextVictim, seen := st.seen + 1 }

def evictOneModel (entries : List Nat) (sweepCursor now : Nat) : EvictResult :=
  let total := entries.length
  if total == 0 then
    { victimIdx := none, nextCursor := sweepCursor }
  else
    let start := sweepCursor % total
    let indexed := entries.zipIdx
    let initState : EvictScanState :=
      { seen := 0, lastIdx := 0, victim := none, expiredFound := none }
    let st1 := indexed.foldl (evictPassStep total start now true) initState
    let st2 :=
      if st1.expiredFound.isNone && st1.seen < sweepWindow then
        indexed.foldl (evictPassStep total start now false) st1
      else
        st1
    match st2.expiredFound with
    | some (idx, cur) => { victimIdx := some idx, nextCursor := cur }
    | none =>
      { victimIdx := st2.victim.map Prod.snd, nextCursor := (st2.lastIdx + 1) % total }

-- Declarative circular-window specification (independent of the 2-pass loop)

def sweepWindowEntries (entries : List Nat) (sweepCursor : Nat) : List (Nat × Nat) :=
  if entries.length == 0 then []
  else
    let start := sweepCursor % entries.length
    let indexed := entries.zipIdx
    (indexed.drop start ++ indexed.take start).take sweepWindow

def pickMinExpiry : List (Nat × Nat) → Option (Nat × Nat)
  | [] => none
  | p :: ps =>
    match pickMinExpiry ps with
    | none => some p
    | some q => if p.1 ≤ q.1 then some p else some q

def evictOneSpec (entries : List Nat) (sweepCursor now : Nat) : EvictResult :=
  let total := entries.length
  if total == 0 then
    { victimIdx := none, nextCursor := sweepCursor }
  else
    let w := sweepWindowEntries entries sweepCursor
    match w.find? (fun p => decide (now ≥ p.1)) with
    | some p => { victimIdx := some p.2, nextCursor := (p.2 + 1) % total }
    | none =>
      match pickMinExpiry w, w.getLast? with
      | some v, some last => { victimIdx := some v.2, nextCursor := (last.2 + 1) % total }
      | _, _ => { victimIdx := none, nextCursor := 1 % total }

-- Equivalence proof between 2-pass C3 model and circular-window spec

private def evictWinStep (total now : Nat) (st : EvictScanState) (item : Nat × Nat) : EvictScanState :=
  if st.expiredFound.isSome || st.seen ≥ sweepWindow then
    st
  else if now ≥ item.1 then
    { st with lastIdx := item.2, expiredFound := some (item.2, (item.2 + 1) % total) }
  else
    let nextVictim :=
      match st.victim with
      | none => some item
      | some (vExp, _) => if item.1 < vExp then some item else st.victim
    { st with lastIdx := item.2, victim := nextVictim, seen := st.seen + 1 }

private theorem foldl_evictPassStep_true_eq
    (total start now : Nat) (l : List (Nat × Nat)) (st : EvictScanState)
    (hge : ∀ p ∈ l, p.2 ≥ start) :
    l.foldl (evictPassStep total start now true) st =
      l.foldl (evictWinStep total now) st := by
  induction l generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hp : p.2 ≥ start := hge p (List.Mem.head ps)
    have hps : ∀ q ∈ ps, q.2 ≥ start := fun q hq => hge q (List.Mem.tail p hq)
    have hstep : evictPassStep total start now true st p = evictWinStep total now st p := by
      unfold evictPassStep evictWinStep
      simp [hp]
    rw [hstep]
    exact ih _ hps

private theorem foldl_evictPassStep_true_lt_noop
    (total start now : Nat) (l : List (Nat × Nat)) (st : EvictScanState)
    (hlt : ∀ p ∈ l, p.2 < start) :
    l.foldl (evictPassStep total start now true) st = st := by
  induction l generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hp : ¬ (p.2 ≥ start) := by have := hlt p (List.Mem.head ps); omega
    have hps : ∀ q ∈ ps, q.2 < start := fun q hq => hlt q (List.Mem.tail p hq)
    have hstep : evictPassStep total start now true st p = st := by
      unfold evictPassStep
      by_cases hdone : st.expiredFound.isSome || st.seen ≥ sweepWindow
      · simp [hdone]
      · simp [hdone, hp]
    rw [hstep]
    exact ih _ hps

private theorem foldl_evictPassStep_false_eq
    (total start now : Nat) (l : List (Nat × Nat)) (st : EvictScanState)
    (hlt : ∀ p ∈ l, p.2 < start) :
    l.foldl (evictPassStep total start now false) st =
      l.foldl (evictWinStep total now) st := by
  induction l generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hp : p.2 < start := hlt p (List.Mem.head ps)
    have hps : ∀ q ∈ ps, q.2 < start := fun q hq => hlt q (List.Mem.tail p hq)
    have hstep : evictPassStep total start now false st p = evictWinStep total now st p := by
      unfold evictPassStep evictWinStep
      simp [hp]
    rw [hstep]
    exact ih _ hps

private theorem foldl_evictPassStep_false_ge_noop
    (total start now : Nat) (l : List (Nat × Nat)) (st : EvictScanState)
    (hge : ∀ p ∈ l, p.2 ≥ start) :
    l.foldl (evictPassStep total start now false) st = st := by
  induction l generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hp : ¬ (p.2 < start) := by have := hge p (List.Mem.head ps); omega
    have hps : ∀ q ∈ ps, q.2 ≥ start := fun q hq => hge q (List.Mem.tail p hq)
    have hstep : evictPassStep total start now false st p = st := by
      unfold evictPassStep
      by_cases hdone : st.expiredFound.isSome || st.seen ≥ sweepWindow
      · simp [hdone]
      · simp [hdone, hp]
    rw [hstep]
    exact ih _ hps

private theorem foldl_evictWinStep_done
    (total now : Nat) (l : List (Nat × Nat)) (st : EvictScanState)
    (hdone : (st.expiredFound.isSome || st.seen ≥ sweepWindow) = true) :
    l.foldl (evictWinStep total now) st = st := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    have hstep : evictWinStep total now st p = st := by
      unfold evictWinStep
      simp [hdone]
    rw [hstep]
    exact ih

private theorem zipIdx_take_lt {α : Type} (xs : List α) (k n : Nat)
    (p : α × Nat) (hp : p ∈ (xs.zipIdx k).take n) :
    p.2 < k + n := by
  induction xs generalizing k n with
  | nil => simp at hp
  | cons x xs ih =>
    cases n with
    | zero => simp at hp
    | succ n' =>
      simp only [List.zipIdx_cons, List.take_succ_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp
      · have h := ih (k + 1) n' hp'
        omega

private theorem zipIdx_snd_lt {α : Type} (xs : List α) (k : Nat)
    {p : α × Nat} (hp : p ∈ xs.zipIdx k) :
    p.2 < k + xs.length := by
  induction xs generalizing k with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mem_cons, List.length_cons] at hp ⊢
    rcases hp with rfl | hp'
    · simp
    · have h := ih (k + 1) hp'
      omega

private theorem zipIdx_drop_ge {α : Type} (xs : List α) (k n : Nat)
    (p : α × Nat) (hp : p ∈ (xs.zipIdx k).drop n) :
    p.2 ≥ k + n := by
  induction xs generalizing k n with
  | nil => simp at hp
  | cons x xs ih =>
    cases n with
    | zero =>
      simp only [List.drop_zero, List.zipIdx_cons, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · simp
      · have h : p ∈ (xs.zipIdx (k + 1)).drop 0 := hp'
        have := ih (k + 1) 0 h
        omega
    | succ n' =>
      simp only [List.zipIdx_cons, List.drop_succ_cons] at hp
      have := ih (k + 1) n' hp
      omega

private theorem two_pass_eq_circular_foldl (entries : List Nat) (start now : Nat) :
    let indexed := entries.zipIdx
    let init : EvictScanState := { seen := 0, lastIdx := 0, victim := none, expiredFound := none }
    let st1 := indexed.foldl (evictPassStep entries.length start now true) init
    let st2 :=
      if st1.expiredFound.isNone && st1.seen < sweepWindow then
        indexed.foldl (evictPassStep entries.length start now false) st1
      else st1
    st2 = (indexed.drop start ++ indexed.take start).foldl
      (evictWinStep entries.length now) init := by
  intro indexed init st1 st2
  have hsplit : indexed = indexed.take start ++ indexed.drop start := by
    rw [List.take_append_drop]
  have hltTake : ∀ p ∈ indexed.take start, p.2 < start := fun p hp => by
    have := zipIdx_take_lt entries 0 start p hp
    omega
  have hgeDrop : ∀ p ∈ indexed.drop start, p.2 ≥ start := fun p hp => by
    have := zipIdx_drop_ge entries 0 start p hp
    omega
  have hst1 : st1 = (indexed.drop start).foldl (evictWinStep entries.length now) init := by
    dsimp only [st1]
    have hrew : indexed.foldl (evictPassStep entries.length start now true) init =
        (indexed.take start ++ indexed.drop start).foldl (evictPassStep entries.length start now true) init := by
      rw [← hsplit]
    rw [hrew, List.foldl_append, foldl_evictPassStep_true_lt_noop _ _ _ _ _ hltTake]
    exact foldl_evictPassStep_true_eq _ _ _ _ _ hgeDrop
  rw [List.foldl_append, ← hst1]
  dsimp only [st2]
  by_cases hcont : (st1.expiredFound.isNone && st1.seen < sweepWindow) = true
  · simp only [hcont, ↓reduceIte]
    have hrew2 : indexed.foldl (evictPassStep entries.length start now false) st1 =
        (indexed.take start ++ indexed.drop start).foldl (evictPassStep entries.length start now false) st1 := by
      rw [← hsplit]
    rw [hrew2, List.foldl_append, foldl_evictPassStep_false_eq _ _ _ _ _ hltTake]
    exact foldl_evictPassStep_false_ge_noop _ _ _ _ _ hgeDrop
  · simp only [hcont]
    have hdone : (st1.expiredFound.isSome || st1.seen ≥ sweepWindow) = true := by
      cases he : st1.expiredFound <;> simp [he] at hcont ⊢ <;> omega
    exact (foldl_evictWinStep_done _ _ _ _ hdone).symm

private theorem foldl_evictWinStep_take
    (total now : Nat) (l : List (Nat × Nat)) (st : EvictScanState)
    (hseen : st.seen ≤ sweepWindow) :
    l.foldl (evictWinStep total now) st =
      (l.take (sweepWindow - st.seen)).foldl (evictWinStep total now) st := by
  induction l generalizing st with
  | nil => simp
  | cons p ps ih =>
    by_cases hfull : st.seen ≥ sweepWindow
    · have hzero : sweepWindow - st.seen = 0 := by omega
      rw [hzero, List.take_zero, List.foldl_nil]
      exact foldl_evictWinStep_done total now (p :: ps) st (by simp [hfull])
    · have hk : sweepWindow - st.seen = (sweepWindow - (st.seen + 1)) + 1 := by omega
      rw [hk, List.take_succ_cons, List.foldl_cons, List.foldl_cons]
      by_cases hexp : st.expiredFound.isSome = true
      · have hdone : (st.expiredFound.isSome || st.seen ≥ sweepWindow) = true := by simp [hexp]
        have hstep : evictWinStep total now st p = st := by unfold evictWinStep; simp [hdone]
        rw [hstep, foldl_evictWinStep_done _ _ _ _ hdone, foldl_evictWinStep_done _ _ _ _ hdone]
      · have hexpf : st.expiredFound = none := by
          cases h : st.expiredFound
          · rfl
          · simp [h] at hexp
        have hnotfull : ¬ (st.seen ≥ sweepWindow) := hfull
        by_cases hp : now ≥ p.1
        · have hstep : evictWinStep total now st p =
              { st with lastIdx := p.2, expiredFound := some (p.2, (p.2 + 1) % total) } := by
            unfold evictWinStep
            simp [hexpf, hnotfull, hp]
          rw [hstep]
          have hdone' : (({ st with lastIdx := p.2, expiredFound := some (p.2, (p.2 + 1) % total) }.expiredFound.isSome) ||
              ({ st with lastIdx := p.2, expiredFound := some (p.2, (p.2 + 1) % total) }.seen ≥ sweepWindow)) = true := by
            simp
          rw [foldl_evictWinStep_done _ _ _ _ hdone', foldl_evictWinStep_done _ _ _ _ hdone']
        · have hstep : evictWinStep total now st p =
              { st with
                lastIdx := p.2
                victim := match st.victim with
                  | none => some p
                  | some (vExp, _) => if p.1 < vExp then some p else st.victim
                seen := st.seen + 1 } := by
            unfold evictWinStep
            simp [hexpf, hnotfull, hp]
          rw [hstep]
          exact ih _ (by simp; omega)

private theorem foldl_evictWinStep_find_expired
    (total now : Nat) (w : List (Nat × Nat)) (st : EvictScanState) (p : Nat × Nat)
    (hexp : st.expiredFound = none)
    (hlen : st.seen + w.length ≤ sweepWindow)
    (hfind : w.find? (fun q => decide (now ≥ q.1)) = some p) :
    (w.foldl (evictWinStep total now) st).expiredFound = some (p.2, (p.2 + 1) % total) := by
  induction w generalizing st with
  | nil => simp at hfind
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    have hlt : ¬ (st.seen ≥ sweepWindow) := by omega
    simp only [List.foldl_cons]
    by_cases hx : now ≥ x.1
    · simp only [List.find?_cons, decide_eq_true hx, Option.some.injEq] at hfind
      subst hfind
      have hstep : evictWinStep total now st x =
          { st with lastIdx := x.2, expiredFound := some (x.2, (x.2 + 1) % total) } := by
        unfold evictWinStep
        simp [hexp, hlt, hx]
      rw [hstep]
      have hdone : (({ st with lastIdx := x.2, expiredFound := some (x.2, (x.2 + 1) % total) }.expiredFound.isSome) ||
          ({ st with lastIdx := x.2, expiredFound := some (x.2, (x.2 + 1) % total) }.seen ≥ sweepWindow)) = true := by
        simp
      rw [foldl_evictWinStep_done _ _ _ _ hdone]
    · simp only [List.find?_cons, decide_eq_false hx] at hfind
      have hstep : evictWinStep total now st x =
          { st with
            lastIdx := x.2
            victim := match st.victim with
              | none => some x
              | some (vExp, _) => if x.1 < vExp then some x else st.victim
            seen := st.seen + 1 } := by
        unfold evictWinStep
        simp [hexp, hlt, hx]
      rw [hstep]
      exact ih _ (by simp [hexp]) (by simp; omega) hfind

private def mergeVictim (acc : Option (Nat × Nat)) (item : Nat × Nat) : Option (Nat × Nat) :=
  match acc with
  | none => some item
  | some (vExp, _) => if item.1 < vExp then some item else acc

private theorem foldl_mergeVictim_some (a : Nat × Nat) (w : List (Nat × Nat)) :
    w.foldl mergeVictim (some a) =
      match pickMinExpiry w with
      | none => some a
      | some b => if b.1 < a.1 then some b else some a := by
  induction w generalizing a with
  | nil => simp [pickMinExpiry]
  | cons x xs ih =>
    simp only [List.foldl_cons, pickMinExpiry]
    have hstep : mergeVictim (some a) x = some (if x.1 < a.1 then x else a) := by
      by_cases hxa : x.1 < a.1 <;> simp [mergeVictim, hxa]
    rw [hstep, ih]
    cases hpick : pickMinExpiry xs with
    | none =>
      simp only
      by_cases hxa : x.1 < a.1 <;> simp [hxa]
    | some c =>
      simp only
      by_cases hxc : x.1 ≤ c.1 <;> by_cases hxa : x.1 < a.1 <;> by_cases hca : c.1 < a.1 <;>
        simp [hxc, hxa, hca] <;> omega

private theorem foldl_mergeVictim_none (w : List (Nat × Nat)) :
    w.foldl mergeVictim none = pickMinExpiry w := by
  cases w with
  | nil => simp [pickMinExpiry]
  | cons x xs =>
    simp only [List.foldl_cons, mergeVictim, pickMinExpiry]
    rw [foldl_mergeVictim_some]
    cases hpick : pickMinExpiry xs with
    | none => simp
    | some c =>
      simp only
      by_cases hxc : x.1 ≤ c.1 <;> by_cases hcx : c.1 < x.1 <;> simp [hxc, hcx] <;> omega

private theorem foldl_evictWinStep_all_fresh
    (total now : Nat) (w : List (Nat × Nat)) (st : EvictScanState)
    (hexp : st.expiredFound = none)
    (hlen : st.seen + w.length ≤ sweepWindow)
    (hnone : w.find? (fun q => decide (now ≥ q.1)) = none) :
    let res := w.foldl (evictWinStep total now) st
    res.expiredFound = none ∧
    res.victim = w.foldl mergeVictim st.victim ∧
    (∀ hne : w ≠ [], res.lastIdx = (w.getLast hne).2) := by
  induction w generalizing st with
  | nil =>
    simp [hexp]
  | cons x xs ih =>
    simp only [List.length_cons] at hlen
    have hlt : ¬ (st.seen ≥ sweepWindow) := by omega
    simp only [List.find?_cons] at hnone
    have hx : ¬ (now ≥ x.1) := by
      by_cases h : now ≥ x.1
      · simp [h] at hnone
      · exact h
    simp only [decide_eq_false hx] at hnone
    have hstep : evictWinStep total now st x =
        { st with lastIdx := x.2, victim := mergeVictim st.victim x, seen := st.seen + 1 } := by
      unfold evictWinStep mergeVictim
      simp [hexp, hlt, hx]
    simp only [List.foldl_cons, hstep]
    have hih := ih { st with lastIdx := x.2, victim := mergeVictim st.victim x, seen := st.seen + 1 }
      (by simp [hexp]) (by simp; omega) hnone
    refine ⟨hih.1, hih.2.1, fun _ => ?_⟩
    cases xs with
    | nil =>
      simp [List.getLast_singleton]
    | cons y ys =>
      have hne' : y :: ys ≠ [] := List.cons_ne_nil y ys
      rw [hih.2.2 hne']
      simp

theorem evictOneModel_eq_spec (entries : List Nat) (sweepCursor now : Nat) :
    evictOneModel entries sweepCursor now = evictOneSpec entries sweepCursor now := by
  unfold evictOneModel evictOneSpec
  by_cases hzero : entries.length == 0
  · simp [hzero]
  · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
    have hlen_pos : entries.length > 0 := by
      cases entries with
      | nil => simp at hzero
      | cons _ _ => simp
    have h2p := two_pass_eq_circular_foldl entries (sweepCursor % entries.length) now
    dsimp only at h2p
    rw [h2p]
    let l := entries.zipIdx.drop (sweepCursor % entries.length) ++
      entries.zipIdx.take (sweepCursor % entries.length)
    let init : EvictScanState := { seen := 0, lastIdx := 0, victim := none, expiredFound := none }
    change (match (l.foldl (evictWinStep entries.length now) init).expiredFound with
      | some (idx, cur) => ({ victimIdx := some idx, nextCursor := cur } : EvictResult)
      | none =>
        ({ victimIdx := (l.foldl (evictWinStep entries.length now) init).victim.map Prod.snd
         , nextCursor := ((l.foldl (evictWinStep entries.length now) init).lastIdx + 1) % entries.length } : EvictResult)) = _
    have htake := foldl_evictWinStep_take entries.length now l init (by simp [init, sweepWindow])
    have hsub : sweepWindow - init.seen = sweepWindow := by simp [init]
    rw [hsub] at htake
    rw [htake]
    have hwin_def : sweepWindowEntries entries sweepCursor = l.take sweepWindow := by
      unfold sweepWindowEntries
      simp [hzero, l]
    rw [hwin_def]
    let w := l.take sweepWindow
    have hw_len : init.seen + w.length ≤ sweepWindow := by
      simp only [init, Nat.zero_add, w]
      exact List.length_take_le sweepWindow l
    have hw_ne : w ≠ [] := by
      have hl_len : l.length = entries.length := by
        simp [l, List.length_drop, List.length_take]
        omega
      intro hnil
      have hwl : w.length = 0 := by simp [hnil]
      simp only [w, List.length_take, hl_len] at hwl
      have hsw : sweepWindow = 64 := rfl
      omega
    cases hfind : w.find? (fun q => decide (now ≥ q.1)) with
    | some p =>
      have hexp := foldl_evictWinStep_find_expired entries.length now w init p rfl hw_len hfind
      have hlhs : (match (w.foldl (evictWinStep entries.length now) init).expiredFound with
          | some (idx, cur) => ({ victimIdx := some idx, nextCursor := cur } : EvictResult)
          | none =>
            ({ victimIdx := (w.foldl (evictWinStep entries.length now) init).victim.map Prod.snd,
               nextCursor := ((w.foldl (evictWinStep entries.length now) init).lastIdx + 1) % entries.length } : EvictResult)) =
          { victimIdx := some p.2, nextCursor := (p.2 + 1) % entries.length } := by
        rw [hexp]
      exact hlhs
    | none =>
      have hall := foldl_evictWinStep_all_fresh entries.length now w init rfl hw_len hfind
      rcases hall with ⟨hexpf, hvictim, hlast⟩
      have hlhs : (match (w.foldl (evictWinStep entries.length now) init).expiredFound with
          | some (idx, cur) => ({ victimIdx := some idx, nextCursor := cur } : EvictResult)
          | none =>
            ({ victimIdx := (w.foldl (evictWinStep entries.length now) init).victim.map Prod.snd,
               nextCursor := ((w.foldl (evictWinStep entries.length now) init).lastIdx + 1) % entries.length } : EvictResult)) =
          { victimIdx := (pickMinExpiry w).map Prod.snd,
            nextCursor := ((w.getLast hw_ne).2 + 1) % entries.length } := by
        rw [hexpf]
        dsimp only
        rw [hvictim, foldl_mergeVictim_none, hlast hw_ne]
      rw [hlhs]
      have hgl : w.getLast? = some (w.getLast hw_ne) := List.getLast?_eq_some_getLast hw_ne
      rw [hgl]
      cases hpick : pickMinExpiry w with
      | none =>
        exfalso
        cases hw : w with
        | nil => exact hw_ne hw
        | cons a as =>
          rw [hw] at hpick
          simp only [pickMinExpiry] at hpick
          cases hpa : pickMinExpiry as with
          | none => simp [hpa] at hpick
          | some b => by_cases h : a.1 ≤ b.1 <;> simp [hpa, h] at hpick
      | some v =>
        simp

-- Additional non-trivial theorems about CLOCK eviction

private theorem pickMinExpiry_mem {w : List (Nat × Nat)} {v : Nat × Nat}
    (hpick : pickMinExpiry w = some v) : v ∈ w := by
  induction w generalizing v with
  | nil => simp [pickMinExpiry] at hpick
  | cons a as ih =>
    simp only [pickMinExpiry] at hpick
    cases hp' : pickMinExpiry as with
    | none =>
      simp only [hp', Option.some.injEq] at hpick
      subst hpick
      exact List.Mem.head as
    | some q =>
      simp only [hp'] at hpick
      by_cases hle : a.1 ≤ q.1
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hpick
        subst hpick
        exact List.Mem.head as
      · simp only [hle, ↓reduceIte, Option.some.injEq] at hpick
        subst hpick
        exact List.Mem.tail a (ih hp')

theorem evictOneModel_none_iff (entries : List Nat) (sweepCursor now : Nat) :
    (evictOneModel entries sweepCursor now).victimIdx = none ↔ entries = [] := by
  rw [evictOneModel_eq_spec]
  unfold evictOneSpec
  cases entries with
  | nil => simp
  | cons x xs =>
    have hnz : ((x :: xs).length == 0) = false := by simp
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil, iff_false]
    let w := sweepWindowEntries (x :: xs) sweepCursor
    have hw_ne : w ≠ [] := by
      dsimp only [w]
      unfold sweepWindowEntries
      simp only [hnz, Bool.false_eq_true, ↓reduceIte]
      have hlen : ((x :: xs).zipIdx.drop (sweepCursor % (x :: xs).length) ++
          (x :: xs).zipIdx.take (sweepCursor % (x :: xs).length)).length = xs.length + 1 := by
        simp [List.length_drop, List.length_take]
        omega
      intro hnil
      have h0 : (List.take sweepWindow ((x :: xs).zipIdx.drop (sweepCursor % (x :: xs).length) ++
          (x :: xs).zipIdx.take (sweepCursor % (x :: xs).length))).length = 0 := by
        rw [hnil]; simp
      rw [List.length_take, hlen] at h0
      have hsw : sweepWindow = 64 := rfl
      omega
    cases hfind : w.find? (fun p : Nat × Nat => decide (now ≥ p.1)) with
    | some p => simp
    | none =>
      cases hpick : pickMinExpiry w with
      | none =>
        exfalso
        cases hw : w with
        | nil => exact hw_ne hw
        | cons a as =>
          rw [hw] at hpick
          simp only [pickMinExpiry] at hpick
          cases hpa : pickMinExpiry as with
          | none => simp [hpa] at hpick
          | some b => by_cases h : a.1 ≤ b.1 <;> simp [hpa, h] at hpick
      | some v =>
        rw [List.getLast?_eq_some_getLast hw_ne]
        simp

theorem evictOneModel_bounds {entries : List Nat} {sweepCursor now idx : Nat}
    (hvic : (evictOneModel entries sweepCursor now).victimIdx = some idx) :
    idx < entries.length ∧
    (evictOneModel entries sweepCursor now).nextCursor < entries.length := by
  rw [evictOneModel_eq_spec] at hvic ⊢
  unfold evictOneSpec at hvic ⊢
  by_cases hzero : entries.length == 0
  · simp [hzero] at hvic
  · have hpos : 0 < entries.length := by
      cases entries with
      | nil => simp at hzero
      | cons _ _ => simp
    have hmem_idx : ∀ p ∈ sweepWindowEntries entries sweepCursor, p.2 < entries.length := by
      intro p hp
      unfold sweepWindowEntries at hp
      simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hp
      have hp' := List.mem_of_mem_take hp
      rcases List.mem_append.mp hp' with hd | ht
      · have hd' := List.mem_of_mem_drop hd
        simpa using zipIdx_snd_lt entries 0 hd'
      · have ht' := List.mem_of_mem_take ht
        simpa using zipIdx_snd_lt entries 0 ht'
    simp only [hzero, Bool.false_eq_true, ↓reduceIte] at hvic ⊢
    cases hfind : (sweepWindowEntries entries sweepCursor).find? (fun p => decide (now ≥ p.1)) with
    | some p =>
      simp only [hfind, Option.some.injEq] at hvic
      subst hvic
      have hpmem : p ∈ sweepWindowEntries entries sweepCursor := List.mem_of_find?_eq_some hfind
      exact ⟨hmem_idx p hpmem, Nat.mod_lt _ hpos⟩
    | none =>
      simp only [hfind] at hvic ⊢
      cases hpick : pickMinExpiry (sweepWindowEntries entries sweepCursor) with
      | none => simp [hpick] at hvic
      | some v =>
        cases hlast : (sweepWindowEntries entries sweepCursor).getLast? with
        | none => simp [hpick, hlast] at hvic
        | some last =>
          simp only [hpick, hlast, Option.some.injEq] at hvic
          subst hvic
          exact ⟨hmem_idx v (pickMinExpiry_mem hpick), Nat.mod_lt _ hpos⟩

private theorem pickMinExpiry_le_all {w : List (Nat × Nat)} {v : Nat × Nat}
    (hpick : pickMinExpiry w = some v) :
    ∀ p ∈ w, v.1 ≤ p.1 := by
  induction w generalizing v with
  | nil => simp [pickMinExpiry] at hpick
  | cons a as ih =>
    simp only [pickMinExpiry] at hpick
    cases hrest : pickMinExpiry as with
    | none =>
      simp only [hrest, Option.some.injEq] at hpick
      subst hpick
      cases as with
      | nil =>
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact Nat.le_refl _
      | cons b bs =>
        exfalso
        simp only [pickMinExpiry] at hrest
        cases hrest2 : pickMinExpiry bs with
        | none => simp [hrest2] at hrest
        | some c => by_cases h : b.1 ≤ c.1 <;> simp [hrest2, h] at hrest
    | some q =>
      simp only [hrest] at hpick
      have hq : ∀ r ∈ as, q.1 ≤ r.1 := ih hrest
      intro p hp
      rcases List.mem_cons.mp hp with hpa | hp'
      · rw [hpa]
        by_cases hle : a.1 ≤ q.1
        · simp only [hle, ↓reduceIte, Option.some.injEq] at hpick
          rw [← hpick]
          exact Nat.le_refl _
        · simp only [hle, ↓reduceIte, Option.some.injEq] at hpick
          rw [← hpick]
          omega
      · have hqp := hq p hp'
        by_cases hle : a.1 ≤ q.1
        · simp only [hle, ↓reduceIte, Option.some.injEq] at hpick
          subst hpick; omega
        · simp only [hle, ↓reduceIte, Option.some.injEq] at hpick
          subst hpick; exact hqp

theorem sweepWindowEntries_length (entries : List Nat) (sweepCursor : Nat) :
    (sweepWindowEntries entries sweepCursor).length = min entries.length sweepWindow := by
  unfold sweepWindowEntries
  by_cases hzero : entries.length == 0
  · have h0 : entries.length = 0 := by simpa using hzero
    simp [h0]
  · have hpos : 0 < entries.length := by
      cases entries with
      | nil => simp at hzero
      | cons _ _ => simp
    simp only [hzero, Bool.false_eq_true, ↓reduceIte, List.length_take, List.length_append, List.length_drop, List.length_zipIdx]
    have hmod : sweepCursor % entries.length ≤ entries.length := Nat.le_of_lt (Nat.mod_lt _ hpos)
    have hlen : (entries.length - sweepCursor % entries.length) + min (sweepCursor % entries.length) entries.length = entries.length := by
      omega
    rw [hlen, Nat.min_comm]

private theorem find?_first {α : Type} (pred : α → Bool) :
    ∀ (xs : List α) {p : α}, xs.find? pred = some p →
      ∃ i, i < xs.length ∧ xs[i]? = some p ∧ pred p = true ∧
        ∀ j < i, ∀ q, xs[j]? = some q → pred q = false := by
  intro xs
  induction xs with
  | nil =>
    intro p h
    simp at h
  | cons x xs ih =>
    intro p h
    simp only [List.find?_cons] at h
    cases hx : pred x with
    | true =>
      simp only [hx, Option.some.injEq] at h
      subst h
      exact ⟨0, by simp, rfl, hx, fun j hj => by omega⟩
    | false =>
      simp only [hx] at h
      obtain ⟨i', hi', hget', hp', hprev'⟩ := ih h
      refine ⟨i' + 1, by simp; omega, ?_, hp', fun j hj q hq => ?_⟩
      · simpa using hget'
      · cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
          subst hq
          exact hx
        | succ j' =>
          simp only [List.getElem?_cons_succ] at hq
          exact hprev' j' (by omega) q hq

private theorem pickMinExpiry_first :
    ∀ (w : List (Nat × Nat)) {v : Nat × Nat}, pickMinExpiry w = some v →
      ∃ i, i < w.length ∧ w[i]? = some v ∧ (∀ q ∈ w, v.1 ≤ q.1) ∧
        (∀ j < i, ∀ u, w[j]? = some u → v.1 < u.1) := by
  intro w
  induction w with
  | nil =>
    intro v h
    simp [pickMinExpiry] at h
  | cons a as ih =>
    intro v h
    simp only [pickMinExpiry] at h
    cases hrest : pickMinExpiry as with
    | none =>
      simp only [hrest, Option.some.injEq] at h
      subst h
      have hasNil : as = [] := by
        cases as with
        | nil => rfl
        | cons b bs =>
          simp only [pickMinExpiry] at hrest
          cases h2 : pickMinExpiry bs with
          | none => simp [h2] at hrest
          | some c => by_cases hc : b.1 ≤ c.1 <;> simp [h2, hc] at hrest
      subst hasNil
      exact ⟨0, by simp, rfl, fun q hq => by simp at hq; rw [hq]; exact Nat.le_refl _, fun j hj => by omega⟩
    | some q =>
      simp only [hrest] at h
      by_cases hle : a.1 ≤ q.1
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hqall := pickMinExpiry_le_all hrest
        refine ⟨0, by simp, rfl, fun r hr => ?_, fun j hj => by omega⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact Nat.le_refl _
        · have := hqall r hr'; omega
      · simp only [hle, ↓reduceIte, Option.some.injEq] at h
        subst h
        obtain ⟨i', hi', hget', hqall', hprev'⟩ := ih hrest
        refine ⟨i' + 1, by simp; omega, ?_, fun r hr => ?_, fun j hj u hu => ?_⟩
        · simpa using hget'
        · rcases List.mem_cons.mp hr with rfl | hr'
          · omega
          · exact hqall' r hr'
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
            subst hu
            omega
          | succ j' =>
            simp only [List.getElem?_cons_succ] at hu
            exact hprev' j' (by omega) u hu

theorem evictOneModel_prefers_expired_and_min_fresh
    (entries : List Nat) (sweepCursor now : Nat) :
    let res := evictOneModel entries sweepCursor now
    let w := sweepWindowEntries entries sweepCursor
    (entries = [] → res.victimIdx = none ∧ res.nextCursor = sweepCursor) ∧
    (entries ≠ [] →
      w.length = min entries.length sweepWindow ∧
      ((∃ p ∈ w, now ≥ p.1) →
        ∃ i p, i < w.length ∧ w[i]? = some p ∧ now ≥ p.1 ∧
          (∀ j < i, ∀ q, w[j]? = some q → now < q.1) ∧
          res.victimIdx = some p.2 ∧
          res.nextCursor = (p.2 + 1) % entries.length) ∧
      ((∀ p ∈ w, now < p.1) →
        ∃ i v last, i < w.length ∧ w[i]? = some v ∧ w.getLast? = some last ∧
          (∀ q ∈ w, v.1 ≤ q.1) ∧
          (∀ j < i, ∀ u, w[j]? = some u → v.1 < u.1) ∧
          res.victimIdx = some v.2 ∧
          res.nextCursor = (last.2 + 1) % entries.length)) := by
  rw [evictOneModel_eq_spec]
  refine ⟨fun hnil => ?_, fun hne => ?_⟩
  · subst hnil
    simp [evictOneSpec]
  · have hzero : (entries.length == 0) = false := by
      cases entries with
      | nil => contradiction
      | cons _ _ => simp
    refine ⟨sweepWindowEntries_length entries sweepCursor, ?_, ?_⟩
    · intro ⟨q, hqmem, hqexp⟩
      cases hfind : (sweepWindowEntries entries sweepCursor).find? (fun (p : Nat × Nat) => decide (now ≥ p.1)) with
      | none =>
        exfalso
        have hfalse := List.find?_eq_none.mp hfind q hqmem
        simp [hqexp] at hfalse
      | some p =>
        obtain ⟨i, hi, hget, hpdec, hprev⟩ := find?_first (fun (p : Nat × Nat) => decide (now ≥ p.1)) _ hfind
        simp only [decide_eq_true_eq] at hpdec
        refine ⟨i, p, hi, hget, hpdec, fun j hj q' hq' => ?_, ?_, ?_⟩
        · have hf := hprev j hj q' hq'
          simp only [decide_eq_false_iff_not] at hf
          omega
        · unfold evictOneSpec
          simp [hzero, hfind]
        · unfold evictOneSpec
          simp [hzero, hfind]
    · intro hallfresh
      have hfind : (sweepWindowEntries entries sweepCursor).find? (fun (p : Nat × Nat) => decide (now ≥ p.1)) = none := by
        apply List.find?_eq_none.mpr
        intro q hqmem
        have hlt := hallfresh q hqmem
        simp; omega
      have hw_ne : sweepWindowEntries entries sweepCursor ≠ [] := by
        intro hnil
        have hl := sweepWindowEntries_length entries sweepCursor
        rw [hnil] at hl
        cases entries with
        | nil => contradiction
        | cons _ _ =>
          have hsw : sweepWindow = 64 := rfl
          simp [hsw] at hl
          omega
      cases hpick : pickMinExpiry (sweepWindowEntries entries sweepCursor) with
      | none =>
        exfalso
        cases hw : sweepWindowEntries entries sweepCursor with
        | nil => exact hw_ne hw
        | cons a as =>
          rw [hw] at hpick
          simp only [pickMinExpiry] at hpick
          cases hpa : pickMinExpiry as with
          | none => simp [hpa] at hpick
          | some b => by_cases h : a.1 ≤ b.1 <;> simp [hpa, h] at hpick
      | some v =>
        obtain ⟨i, hi, hget, hvall, hvprev⟩ := pickMinExpiry_first _ hpick
        have hgl : (sweepWindowEntries entries sweepCursor).getLast? =
            some ((sweepWindowEntries entries sweepCursor).getLast hw_ne) :=
          List.getLast?_eq_some_getLast hw_ne
        refine ⟨i, v, (sweepWindowEntries entries sweepCursor).getLast hw_ne, hi, hget, hgl, hvall, hvprev, ?_, ?_⟩
        · unfold evictOneSpec
          simp [hzero, hfind, hpick, hgl]
        · unfold evictOneSpec
          simp [hzero, hfind, hpick, hgl]

-- Sharded map abstraction with InFlight-only (none) slots skipped

def flattenShardSlots (slots : List (Option Nat)) : List Nat :=
  slots.filterMap id

def flattenShards (shards : List (List (Option Nat))) : List Nat :=
  (shards.map flattenShardSlots).flatten

def evictOneShardedModel (shards : List (List (Option Nat))) (sweepCursor now : Nat) : EvictResult :=
  evictOneModel (flattenShards shards) sweepCursor now

theorem evictOneShardedModel_eq_spec
    (shards : List (List (Option Nat))) (sweepCursor now : Nat) :
    evictOneShardedModel shards sweepCursor now =
      evictOneSpec (flattenShards shards) sweepCursor now :=
  evictOneModel_eq_spec (flattenShards shards) sweepCursor now

-- ============================================================================
-- 6. Conformance Vectors (curated adversarial + bounded exhaustive)
-- ============================================================================

-- 6.1 create_the_cache_key vectors

structure KeyVec where
  parts : List (List UInt8)
  expected : List UInt8
  deriving Repr

structure KeyCollisionPair where
  partsA : List (List UInt8)
  partsB : List (List UInt8)
  expected : List UInt8
  deriving Repr

def keyAlphabet : List (List UInt8) :=
  [bytesOf "", bytesOf "a", bytesOf "|", bytesOf "a|b", bytesOf "x", [0x80, 0xff]]

def longPart1024 : List UInt8 := List.replicate 1024 0x61
def twentyParts : List (List UInt8) := (List.range 20).map fun i => [0x70, UInt8.ofNat (48 + i % 10)]

def curatedKeyParts : List (List (List UInt8)) :=
  [ []
  , [bytesOf ""]
  , [bytesOf "", bytesOf ""]
  , [bytesOf "", bytesOf "", bytesOf ""]
  , [bytesOf "solo"]
  , [bytesOf "places", bytesOf "nearby", bytesOf "42"]
  , [bytesOf "a|b", bytesOf "c"]
  , [bytesOf "a", bytesOf "b|c"]
  , [bytesOf "a|", bytesOf "b"]
  , [bytesOf "a", bytesOf "|b"]
  , [bytesOf "|", bytesOf ""]
  , [bytesOf "", bytesOf "|"]
  , [bytesOf "|"]
  , [bytesOf "a", bytesOf "b", bytesOf "c", bytesOf "d"]
  , [bytesOf "hello world", bytesOf "foo/bar?x=1&y=2"]
  , [bytesOf "quote\"here", bytesOf "back\\slash"]
  , [[0x00, 0x7c, 0xff], [0x01, 0x02]]
  , [[0x0d, 0x0a, 0x09], [0x80, 0xfe, 0xff]]
  , [longPart1024, bytesOf "tail"]
  , twentyParts
  ]

def exhaustiveKeyParts : List (List (List UInt8)) :=
  (keyAlphabet.map (fun a => [a])) ++
  (keyAlphabet.flatMap (fun a => keyAlphabet.map (fun b => [a, b]))) ++
  (keyAlphabet.flatMap (fun a => keyAlphabet.flatMap (fun b => keyAlphabet.map (fun c => [a, b, c]))))

def keyVectors : List KeyVec :=
  (curatedKeyParts ++ exhaustiveKeyParts).map fun ps =>
    { parts := ps, expected := createCacheKeyModel ps }

def keyCollisionPairs : List KeyCollisionPair :=
  [ { partsA := [], partsB := [bytesOf ""], expected := createCacheKeyModel [] }
  , { partsA := [bytesOf "a|b", bytesOf "c"], partsB := [bytesOf "a", bytesOf "b|c"], expected := bytesOf "a|b|c" }
  , { partsA := [bytesOf "a|", bytesOf "b"], partsB := [bytesOf "a", bytesOf "|b"], expected := bytesOf "a||b" }
  , { partsA := [bytesOf "|", bytesOf ""], partsB := [bytesOf "", bytesOf "|"], expected := bytesOf "||" }
  , { partsA := [bytesOf "x|y|z"], partsB := [bytesOf "x", bytesOf "y", bytesOf "z"], expected := bytesOf "x|y|z" }
  , { partsA := [bytesOf "a", bytesOf "b|c", bytesOf "d", bytesOf "e"]
    , partsB := [bytesOf "a|b", bytesOf "c", bytesOf "d", bytesOf "e"]
    , expected := bytesOf "a|b|c|d|e" }
  , { partsA := [[0x61, 0x00, 0x7c, 0x62], [0x63]]
    , partsB := [[0x61, 0x00], [0x62, 0x7c, 0x63]]
    , expected := [0x61, 0x00, 0x7c, 0x62, 0x7c, 0x63] }
  ]

-- 6.2 Byte budget vectors

structure BudgetVec where
  maxEntries : Int
  maxBytes : Int
  currentCount : Int
  currentBytes : Int
  rawLen : Int
  brotliLen : Int
  expectedExceeds : Bool
  expectedNeedsEviction : Bool
  deriving Repr

def mkBudgetVec (maxE maxB curC curB rawL brL : Int) : BudgetVec :=
  { maxEntries := maxE
  , maxBytes := maxB
  , currentCount := curC
  , currentBytes := curB
  , rawLen := rawL
  , brotliLen := brL
  , expectedExceeds := exceedsByteBudgetModel maxB rawL brL
  , expectedNeedsEviction := needsEvictionForModel curC maxE curB maxB rawL brL }

def curatedBudgetVectors : List BudgetVec :=
  [ mkBudgetVec 1 0 0 0 0 0
  , mkBudgetVec 1 0 0 0 1 0
  , mkBudgetVec 1 0 1 0 1 0
  , mkBudgetVec 2 100 3 0 1 0
  , mkBudgetVec 4 1 0 0 1 0
  , mkBudgetVec 4 100 0 0 0 0
  , mkBudgetVec 4 100 0 0 0 1
  , mkBudgetVec 4 100 2 100 0 0
  , mkBudgetVec 4 100 0 0 100 0
  , mkBudgetVec 4 100 0 0 101 0
  , mkBudgetVec 4 100 0 0 60 40
  , mkBudgetVec 4 100 0 0 60 41
  , mkBudgetVec 4 100 2 50 50 0
  , mkBudgetVec 4 100 2 50 51 0
  , mkBudgetVec 4 100 2 50 30 20
  , mkBudgetVec 4 100 2 50 30 21
  , mkBudgetVec 4 8192 2 4096 4096 0
  , mkBudgetVec 4 8192 2 4096 4096 1
  , mkBudgetVec 10 szMax 0 szMax 1 0
  , mkBudgetVec 10 szMax 0 (szMax - 10) 20 0
  , mkBudgetVec 10 szMax 0 (szMax - 10) 10 0
  , mkBudgetVec 10 szMax 0 0 szMax 1
  , mkBudgetVec 10 szMax 0 0 (szMax / 2 + 1) (szMax / 2 + 1)
  , mkBudgetVec 10 szMax 0 0 (szMax - 1) 1
  ]

def exhaustiveBudgetVectors : List BudgetVec :=
  ([1, 2] : List Int).flatMap fun maxE =>
  ([0, 1, 2] : List Int).flatMap fun curC =>
  ([0, 100, 1024] : List Int).flatMap fun maxB =>
  ([0, 50, 100, 1024] : List Int).flatMap fun curB =>
  ([(0, 0), (1, 0), (50, 0), (50, 50), (1024, 1)] : List (Int × Int)).map fun (rawL, brL) =>
    mkBudgetVec maxE maxB curC curB rawL brL

def budgetVectors : List BudgetVec :=
  curatedBudgetVectors ++ exhaustiveBudgetVectors

-- 6.3 Constructor limit, saturating Clock, and TTL expiry vectors

structure EngineAcceptVec where
  useBudget : Bool
  maxEntries : Int
  ttlSec : Int
  maxBytes : Int
  expectedAccepted : Bool
  deriving Repr

def engineAcceptVectors : List EngineAcceptVec :=
  (([szMin, -1, 0, 1, 4] : List Int).flatMap fun maxE =>
    ([szMin, -1, 0, 1, 60, maxTtlSeconds, maxTtlSeconds + 1, 9223372036854, 9223372036855, szMax] : List Int).map fun ttl =>
      { useBudget := false, maxEntries := maxE, ttlSec := ttl, maxBytes := 0
      , expectedAccepted := acceptEngineLimitsModel maxE ttl }) ++
  (([szMin, -1, 0, 1, 4] : List Int).flatMap fun maxE =>
    ([szMin, -1, 0, 1, 4096] : List Int).flatMap fun maxB =>
      ([-1, 0, 1, maxTtlSeconds, maxTtlSeconds + 1, 9223372036855, szMax] : List Int).map fun ttl =>
        { useBudget := true, maxEntries := maxE, ttlSec := ttl, maxBytes := maxB
        , expectedAccepted := acceptBudgetEngineLimitsModel maxE ttl maxB })

structure AddDurationVec where
  baseTicks : Nat
  ttlSec : Int
  expectedTicks : Nat
  deriving Repr

def addDurationVectors : List AddDurationVec :=
  ([0, 1, 1000000000, u64Max - 1000000000, u64Max - 1, u64Max] : List Nat).flatMap fun b =>
  ([1, 60, maxTtlSeconds] : List Int).map fun ttl =>
    { baseTicks := b, ttlSec := ttl, expectedTicks := addDurationSaturatingModel b ttl }

structure TtlVec where
  nowTicks : Nat
  expiresAtTicks : Nat
  expectedFresh : Bool
  deriving Repr

def ttlTickAlphabet : List Nat :=
  [0, 1, 999, 1000, 1001, 1000000000, 4294967295, 9223372036854775807, 18446744073709551615]

def curatedTtlVectors : List TtlVec :=
  [ (0, 0), (0, 1), (1, 0), (1, 1), (999, 1000), (1000, 1000), (1001, 1000)
  , (18446744073709551614, 18446744073709551615)
  , (18446744073709551615, 18446744073709551614)
  , (18446744073709551615, 18446744073709551615)
  ].map fun (n, e) => { nowTicks := n, expiresAtTicks := e, expectedFresh := isFreshModel n e }

def exhaustiveTtlVectors : List TtlVec :=
  ttlTickAlphabet.flatMap fun n =>
  ttlTickAlphabet.map fun e =>
    { nowTicks := n, expiresAtTicks := e, expectedFresh := isFreshModel n e }

def ttlVectors : List TtlVec :=
  curatedTtlVectors ++ exhaustiveTtlVectors

-- 6.4 Cached & ephemeral Brotli compression threshold vectors

structure CachedBrotliVec where
  rawLen : Nat
  payloadKind : Nat -- 0: repeated 'y', 1: 20B pattern, 2: incompressible
  allocOk : Bool
  expectedEntryAccepted : Bool
  expectedHasBrotli : Bool
  expectedBrotliFault : Nat -- 0: ok, 1: invalidInput, 2: notSmaller, 3: outOfMemory
  deriving Repr

def cachedBrotliVectors : List CachedBrotliVec :=
  ([0, 1, 1023, 1024, 1025, 4096] : List Nat).flatMap fun len =>
  ([0, 1, 2] : List Nat).flatMap fun kind =>
  ([true, false] : List Bool).map fun allocOk =>
    let enc :=
      if kind < 2 && len ≥ 16 then BrotliEncodeOutcome.encoded 12
      else BrotliEncodeOutcome.encoded (len + 4)
    let brRes := compressBytesWithBrotliModel len false (len + 64) allocOk true enc
    let entryRes := createCacheEntryCompressionModel len (len + 64) allocOk true enc
    let faultCode :=
      match brRes.status with
      | .ok => 0
      | .invalidInput => 1
      | .notSmaller => 2
      | .outOfMemory => 3
      | .compressionFailed => 4
    { rawLen := len, payloadKind := kind, allocOk := allocOk
    , expectedEntryAccepted := entryRes.accepted
    , expectedHasBrotli := entryRes.brotliLen > 0
    , expectedBrotliFault := faultCode }

structure EphemeralVec where
  rawLen : Nat
  wantsBrotli : Bool
  payloadKind : Nat -- 0: repeated 'y', 1: 20B pattern, 2: splitmix64 incompressible
  allocOk : Bool
  expectedIsBrotli : Bool
  deriving Repr

def ephemeralLengths : List Nat :=
  [0, 1, 2, 100, 1023, 1024, 1025, 2046, 2047, 2048, 2049, 4096, 8192]

def ephemeralVectors : List EphemeralVec :=
  (ephemeralLengths.flatMap fun len =>
    ([false, true] : List Bool).flatMap fun wants =>
    ([0, 1] : List Nat).map fun kind =>
      let simOutcome :=
        if len ≥ ephemeralCompressMinBytes then BrotliEncodeOutcome.encoded 64
        else BrotliEncodeOutcome.encoded len
      let dec := compressEphemeralDecisionModel len wants (len + 64) true simOutcome
      { rawLen := len, wantsBrotli := wants, payloadKind := kind, allocOk := true, expectedIsBrotli := dec.isBrotli }) ++
  [ { rawLen := 16384, wantsBrotli := false, payloadKind := 2, allocOk := true
    , expectedIsBrotli := (compressEphemeralDecisionModel 16384 false 16500 true (.encoded 16400)).isBrotli }
  , { rawLen := 2047, wantsBrotli := true, payloadKind := 2, allocOk := true
    , expectedIsBrotli := (compressEphemeralDecisionModel 2047 true 2100 true (.encoded 2050)).isBrotli }
  , { rawLen := 2048, wantsBrotli := true, payloadKind := 2, allocOk := true
    , expectedIsBrotli := (compressEphemeralDecisionModel 2048 true 2100 true (.encoded 2060)).isBrotli }
  , { rawLen := 2049, wantsBrotli := true, payloadKind := 2, allocOk := true
    , expectedIsBrotli := (compressEphemeralDecisionModel 2049 true 2100 true (.encoded 2061)).isBrotli }
  , { rawLen := 16384, wantsBrotli := true, payloadKind := 2, allocOk := true
    , expectedIsBrotli := (compressEphemeralDecisionModel 16384 true 16500 true (.encoded 16400)).isBrotli }
  , { rawLen := 4096, wantsBrotli := true, payloadKind := 0, allocOk := false
    , expectedIsBrotli := (compressEphemeralDecisionModel 4096 true 4200 false (.encoded 64)).isBrotli }
  , { rawLen := 2048, wantsBrotli := true, payloadKind := 1, allocOk := false
    , expectedIsBrotli := (compressEphemeralDecisionModel 2048 true 2100 false (.encoded 64)).isBrotli }
  ]

-- 6.5 CLOCK eviction snapshot vectors

structure EvictEntrySpec where
  expiryMode : Nat -- 0: past (500 + min rank 200), 1: exact (750), 2: fresh (1000 + rank), 3: zero (0), 4: u64Max
  ttlRankSec : Nat
  deriving Repr

structure EvictVec where
  entries : List EvictEntrySpec
  sweepCursor : Nat
  hasVictim : Bool
  expectedVictimIdx : Nat
  expectedNextCursor : Nat
  deriving Repr

def evictSpecToTick (s : EvictEntrySpec) : Nat :=
  if s.expiryMode == 0 then 500 + min s.ttlRankSec 200
  else if s.expiryMode == 1 then 750
  else if s.expiryMode == 3 then 0
  else if s.expiryMode == 4 then u64Max
  else 1000 + s.ttlRankSec

def mkEvictVec (specs : List EvictEntrySpec) (cursor : Nat) : EvictVec :=
  let expiries := specs.map evictSpecToTick
  let res := evictOneModel expiries cursor 750
  match res.victimIdx with
  | none =>
    { entries := specs, sweepCursor := cursor
    , hasVictim := false, expectedVictimIdx := 0, expectedNextCursor := res.nextCursor }
  | some v =>
    { entries := specs, sweepCursor := cursor
    , hasVictim := true, expectedVictimIdx := v, expectedNextCursor := res.nextCursor }

def boolCombos : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := boolCombos n
    (rest.map (false :: ·)) ++ (rest.map (true :: ·))

def exhaustiveEvictN2 : List EvictVec :=
  (boolCombos 2).flatMap fun bs =>
  ([0, 1, 2, 3] : List Nat).flatMap fun cur =>
  ([(10, 20), (20, 10), (15, 15)] : List (Nat × Nat)).map fun (r0, r1) =>
    mkEvictVec
      [ { expiryMode := if bs[0]! then 0 else 2, ttlRankSec := r0 }
      , { expiryMode := if bs[1]! then 0 else 2, ttlRankSec := r1 } ]
      cur

def exhaustiveEvictN3 : List EvictVec :=
  (boolCombos 3).flatMap fun bs =>
  ([0, 1, 2, 4] : List Nat).map fun cur =>
    mkEvictVec
      [ { expiryMode := if bs[0]! then 0 else 2, ttlRankSec := 30 }
      , { expiryMode := if bs[1]! then 0 else 2, ttlRankSec := 10 }
      , { expiryMode := if bs[2]! then 0 else 2, ttlRankSec := 20 } ]
      cur

def rankPerms3 : List (Nat × Nat × Nat) :=
  [(10, 20, 30), (10, 30, 20), (20, 10, 30), (20, 30, 10), (30, 10, 20), (30, 20, 10), (10, 10, 20), (20, 10, 10)]

def exhaustiveEvictFreshRanks3 : List EvictVec :=
  rankPerms3.flatMap fun (a, b, c) =>
  ([0, 1, 2] : List Nat).map fun cur =>
    mkEvictVec
      [ { expiryMode := 2, ttlRankSec := a }
      , { expiryMode := 2, ttlRankSec := b }
      , { expiryMode := 2, ttlRankSec := c } ]
      cur

def mkSeqEntries (n : Nat) (f : Nat → EvictEntrySpec) : List EvictEntrySpec :=
  (List.range n).map f

def curatedEvictInputs : List (List EvictEntrySpec × Nat) :=
  [ ([], 0)
  , ([], 5)
  , ([{ expiryMode := 2, ttlRankSec := 10 }], 0)
  , ([{ expiryMode := 2, ttlRankSec := 10 }], 3)
  , ([{ expiryMode := 0, ttlRankSec := 10 }], 0)
  -- Exact deadline and 0 / u64Max bounds
  , ([{ expiryMode := 1, ttlRankSec := 0 }, { expiryMode := 2, ttlRankSec := 1 }], 0)
  , ([{ expiryMode := 3, ttlRankSec := 0 }, { expiryMode := 4, ttlRankSec := 0 }], 1)
  , ([{ expiryMode := 4, ttlRankSec := 0 }, { expiryMode := 2, ttlRankSec := 5 }], 0)
  -- Two expired entries with distinct past timestamps: first in sweep order wins over oldest-expired
  , ([{ expiryMode := 0, ttlRankSec := 100 }, { expiryMode := 0, ttlRankSec := 0 }], 0)
  , ([{ expiryMode := 0, ttlRankSec := 100 }, { expiryMode := 0, ttlRankSec := 0 }], 1)
  -- Large sweep_cursor (szMax)
  , ([{ expiryMode := 2, ttlRankSec := 30 }, { expiryMode := 2, ttlRankSec := 10 }, { expiryMode := 2, ttlRankSec := 20 }], szMax.toNat)
  -- Exact SWEEP_WINDOW = 64 boundary
  , (mkSeqEntries 64 fun i => { expiryMode := 2, ttlRankSec := 100 - i }, 0)
  , (mkSeqEntries 64 fun i => { expiryMode := if i == 63 then 0 else 2, ttlRankSec := 10 + i }, 0)
  , (mkSeqEntries 64 fun i => { expiryMode := if i == 0 then 0 else 2, ttlRankSec := 100 - i }, 10)
  -- 65 entries: entry 64 is outside window [0..63] when cursor = 0
  , (mkSeqEntries 65 fun i => { expiryMode := if i == 64 then 0 else 2, ttlRankSec := if i == 64 then 1 else 200 - i }, 0)
  , (mkSeqEntries 65 fun i => { expiryMode := 2, ttlRankSec := if i == 64 then 1 else 200 - i }, 0)
  -- Wraparound tie-breaking on 65 and 70 entries across pass 0 / pass 1
  , (mkSeqEntries 65 fun i => { expiryMode := 2, ttlRankSec := if i == 50 || i == 10 then 5 else 200 + i }, 40)
  , (mkSeqEntries 70 fun i => { expiryMode := 2, ttlRankSec := if i == 10 || i == 50 then 5 else 200 + i }, 40)
  -- 70 entries, cursor = 40: pass 0 sees 40..69 (30), pass 1 sees 0..33 (34); 34..39 skipped!
  , (mkSeqEntries 70 fun i => { expiryMode := if i == 35 then 0 else 2, ttlRankSec := if i == 35 then 1 else 200 + i }, 40)
  , (mkSeqEntries 70 fun i => { expiryMode := 2, ttlRankSec := if i == 36 then 1 else if i == 10 then 5 else 200 + i }, 40)
  , (mkSeqEntries 70 fun i => { expiryMode := if i == 12 then 0 else 2, ttlRankSec := 200 + i }, 40)
  , (mkSeqEntries 70 fun i => { expiryMode := if i == 55 then 0 else 2, ttlRankSec := 200 + i }, 40)
  -- Exact SHARD_COUNT = 128 entries (1 per shard)
  , (mkSeqEntries 128 fun i => { expiryMode := 2, ttlRankSec := if i == 90 then 1 else 200 + i }, 80)
  , (mkSeqEntries 128 fun i => { expiryMode := if i == 10 then 0 else 2, ttlRankSec := 200 + i }, 100)
  ]

def curatedEvictVectors : List EvictVec :=
  curatedEvictInputs.map fun (specs, cur) => mkEvictVec specs cur

def evictVectors : List EvictVec :=
  curatedEvictVectors ++ exhaustiveEvictN2 ++ exhaustiveEvictN3 ++ exhaustiveEvictFreshRanks3

def totalVectorCount : Nat :=
  keyVectors.length + keyCollisionPairs.length + budgetVectors.length +
  engineAcceptVectors.length + addDurationVectors.length + ttlVectors.length +
  cachedBrotliVectors.length + ephemeralVectors.length + evictVectors.length

theorem vector_count_in_target_range :
    200 ≤ totalVectorCount ∧ totalVectorCount ≤ 3000 := by
  have hk : keyVectors.length = 278 := by
    unfold keyVectors curatedKeyParts exhaustiveKeyParts
    simp only [List.length_map, List.length_append, List.length_flatMap]
    decide
  have hkp : keyCollisionPairs.length = 7 := rfl
  have hb : budgetVectors.length = 384 := by
    unfold budgetVectors curatedBudgetVectors exhaustiveBudgetVectors
    simp only [List.length_append, List.length_flatMap, List.length_map]
    decide
  have hea : engineAcceptVectors.length = 225 := by
    unfold engineAcceptVectors
    simp only [List.length_append, List.length_flatMap, List.length_map]
    decide
  have had : addDurationVectors.length = 18 := by
    unfold addDurationVectors
    simp only [List.length_flatMap, List.length_map]
    decide
  have ht : ttlVectors.length = 91 := by
    unfold ttlVectors curatedTtlVectors exhaustiveTtlVectors
    simp only [List.length_append, List.length_map, List.length_flatMap]
    decide
  have hcb : cachedBrotliVectors.length = 36 := by
    unfold cachedBrotliVectors
    simp only [List.length_flatMap, List.length_map]
    decide
  have he : ephemeralVectors.length = 59 := by
    unfold ephemeralVectors
    simp only [List.length_append, List.length_flatMap, List.length_map]
    decide
  have hev : evictVectors.length = 128 := by
    unfold evictVectors curatedEvictVectors exhaustiveEvictN2 exhaustiveEvictN3 exhaustiveEvictFreshRanks3
    simp only [List.length_append, List.length_map, List.length_flatMap]
    decide
  unfold totalVectorCount
  omega

-- ============================================================================
-- 7. C3 Conformance Test Generator
-- ============================================================================

private def emitLines (lines : List String) : String :=
  String.intercalate "\n" lines

private def buildKeyPartsAndVecs : String × String :=
  let rec go (vs : List KeyVec) (off : Nat) (partsAcc : List String) (vecsAcc : List String) :
      List String × List String :=
    match vs with
    | [] => (partsAcc.reverse, vecsAcc.reverse)
    | v :: rest =>
      let newParts := v.parts.map c3Bytes
      let row := "    { " ++ c3Long off ++ ", " ++ c3Long v.parts.length ++ ", " ++ c3Bytes v.expected ++ " },"
      go rest (off + v.parts.length) (newParts.reverse ++ partsAcc) (row :: vecsAcc)
  let (partLiterals, vecRows) := go keyVectors 0 [] []
  let partsStr :=
    if partLiterals.isEmpty then "const String[*] LEAN_POLICIES_KEY_PARTS = { \"\" };"
    else
      let formatted := partLiterals.map (fun s => "    " ++ s ++ ",")
      emitLines (["const String[*] LEAN_POLICIES_KEY_PARTS = {"] ++ formatted ++ ["};"])
  let vecsStr := emitLines
    (["const LeanPoliciesKeyVec[" ++ toString keyVectors.length ++ "] LEAN_POLICIES_KEY_VECTORS = {"] ++ vecRows ++ ["};"])
  (partsStr, vecsStr)

private def buildCollisionPartsAndVecs : String × String :=
  let rec go (ps : List KeyCollisionPair) (off : Nat) (partsAcc : List String) (vecsAcc : List String) :
      List String × List String :=
    match ps with
    | [] => (partsAcc.reverse, vecsAcc.reverse)
    | p :: rest =>
      let nA := p.partsA.length
      let nB := p.partsB.length
      let newA := p.partsA.map c3Bytes
      let newB := p.partsB.map c3Bytes
      let row :=
        "    { " ++ c3Long off ++ ", " ++ c3Long nA ++ ", " ++
        c3Long (off + nA) ++ ", " ++ c3Long nB ++ ", " ++ c3Bytes p.expected ++ " },"
      go rest (off + nA + nB) (newB.reverse ++ newA.reverse ++ partsAcc) (row :: vecsAcc)
  let (partLiterals, vecRows) := go keyCollisionPairs 0 [] []
  let partsStr := emitLines
    (["const String[*] LEAN_POLICIES_COLLISION_PARTS = {"] ++
      (partLiterals.map (fun s => "    " ++ s ++ ",")) ++ ["};"])
  let vecsStr := emitLines
    (["const LeanPoliciesKeyCollisionVec[" ++ toString keyCollisionPairs.length ++ "] LEAN_POLICIES_KEY_COLLISIONS = {"] ++
      vecRows ++ ["};"])
  (partsStr, vecsStr)

private def buildBudgetVecs : String :=
  let rows := budgetVectors.map fun v =>
    "    { " ++ c3Long v.maxEntries ++ ", " ++ c3Long v.maxBytes ++ ", " ++
    c3Long v.currentCount ++ ", " ++ c3Long v.currentBytes ++ ", " ++
    c3Long v.rawLen ++ ", " ++ c3Long v.brotliLen ++ ", " ++
    c3Bool v.expectedExceeds ++ ", " ++ c3Bool v.expectedNeedsEviction ++ " },"
  emitLines
    (["const LeanPoliciesBudgetVec[" ++ toString budgetVectors.length ++ "] LEAN_POLICIES_BUDGET_VECTORS = {"] ++
      rows ++ ["};"])

private def buildTtlVecs : String :=
  let acceptRows := engineAcceptVectors.map fun v =>
    "    { " ++ c3Bool v.useBudget ++ ", " ++ c3Long v.maxEntries ++ ", " ++
    c3Long v.ttlSec ++ ", " ++ c3Long v.maxBytes ++ ", " ++ c3Bool v.expectedAccepted ++ " },"
  let acceptArr := emitLines
    (["const LeanPoliciesEngineAcceptVec[" ++ toString engineAcceptVectors.length ++ "] LEAN_POLICIES_ENGINE_ACCEPT_VECTORS = {"] ++
      acceptRows ++ ["};"])
  let durRows := addDurationVectors.map fun v =>
    "    { " ++ toString v.baseTicks ++ "UL, " ++ c3Long v.ttlSec ++ ", " ++
    toString v.expectedTicks ++ "UL },"
  let durArr := emitLines
    (["const LeanPoliciesAddDurationVec[" ++ toString addDurationVectors.length ++ "] LEAN_POLICIES_ADD_DURATION_VECTORS = {"] ++
      durRows ++ ["};"])
  let rows := ttlVectors.map fun v =>
    "    { " ++ toString v.nowTicks ++ "UL, " ++ toString v.expiresAtTicks ++ "UL, " ++
    c3Bool v.expectedFresh ++ " },"
  let ttlArr := emitLines
    (["const LeanPoliciesTtlVec[" ++ toString ttlVectors.length ++ "] LEAN_POLICIES_TTL_VECTORS = {"] ++
      rows ++ ["};"])
  acceptArr ++ "\n\n" ++ durArr ++ "\n\n" ++ ttlArr

private def buildCachedBrotliVecs : String :=
  let rows := cachedBrotliVectors.map fun v =>
    "    { " ++ c3Long v.rawLen ++ ", " ++ toString v.payloadKind ++ ", " ++
    c3Bool v.allocOk ++ ", " ++ c3Bool v.expectedEntryAccepted ++ ", " ++
    c3Bool v.expectedHasBrotli ++ ", " ++ toString v.expectedBrotliFault ++ " },"
  emitLines
    (["const LeanPoliciesCachedBrotliVec[" ++ toString cachedBrotliVectors.length ++ "] LEAN_POLICIES_CACHED_BROTLI_VECTORS = {"] ++
      rows ++ ["};"])

private def buildEphemeralVecs : String :=
  let rows := ephemeralVectors.map fun v =>
    "    { " ++ c3Long v.rawLen ++ ", " ++ c3Bool v.wantsBrotli ++ ", " ++
    toString v.payloadKind ++ ", " ++ c3Bool v.allocOk ++ ", " ++ c3Bool v.expectedIsBrotli ++ " },"
  emitLines
    (["const LeanPoliciesEphemeralVec[" ++ toString ephemeralVectors.length ++ "] LEAN_POLICIES_EPHEMERAL_VECTORS = {"] ++
      rows ++ ["};"])

private def buildEvictVecs : String × String :=
  let rec go (vs : List EvictVec) (off : Nat) (entriesAcc : List String) (vecsAcc : List String) :
      List String × List String :=
    match vs with
    | [] => (entriesAcc.reverse, vecsAcc.reverse)
    | v :: rest =>
      let newEntries := v.entries.map fun e =>
        "    { " ++ toString e.expiryMode ++ ", " ++ c3Long e.ttlRankSec ++ " },"
      let row :=
        "    { " ++ c3Long off ++ ", " ++ c3Long v.entries.length ++ ", " ++
        c3Long v.sweepCursor ++ ", " ++ c3Bool v.hasVictim ++ ", " ++
        c3Long v.expectedVictimIdx ++ ", " ++ c3Long v.expectedNextCursor ++ " },"
      go rest (off + v.entries.length) (newEntries.reverse ++ entriesAcc) (row :: vecsAcc)
  let (entryRows, vecRows) := go evictVectors 0 [] []
  let entriesArr := emitLines
    (["const LeanPoliciesEvictEntry[" ++ toString (evictVectors.map (·.entries.length)).sum ++ "] LEAN_POLICIES_EVICT_ENTRIES = {"] ++
      entryRows ++ ["};"])
  let vecsArr := emitLines
    (["const LeanPoliciesEvictVec[" ++ toString evictVectors.length ++ "] LEAN_POLICIES_EVICT_VECTORS = {"] ++
      vecRows ++ ["};"])
  (entriesArr, vecsArr)

def generatedC3Source : String :=
  let (keyPartsArr, keyVecsArr) := buildKeyPartsAndVecs
  let (colPartsArr, colVecsArr) := buildCollisionPartsAndVecs
  let budgetArr := buildBudgetVecs
  let ttlArr := buildTtlVecs
  let cachedBrotliArr := buildCachedBrotliVecs
  let ephemArr := buildEphemeralVecs
  let (evictEntriesArr, evictVecsArr) := buildEvictVecs
  emitLines
    [ "module moka;"
    , ""
    , "import std::core;"
    , "import std::core::mem;"
    , "import std::core::mem::alloc;"
    , "import std::core::mem::allocators;"
    , "import std::time;"
    , "import std::time::clock;"
    , "import std::atomic;"
    , ""
    , "struct LeanPoliciesKeyVec"
    , "{"
    , "    sz offset;"
    , "    sz part_count;"
    , "    String expected;"
    , "}"
    , ""
    , "struct LeanPoliciesKeyCollisionVec"
    , "{"
    , "    sz offset_a;"
    , "    sz count_a;"
    , "    sz offset_b;"
    , "    sz count_b;"
    , "    String expected;"
    , "}"
    , ""
    , "struct LeanPoliciesBudgetVec"
    , "{"
    , "    sz max_entries;"
    , "    sz max_bytes;"
    , "    sz current_count;"
    , "    sz current_bytes;"
    , "    sz raw_len;"
    , "    sz brotli_len;"
    , "    bool expected_exceeds;"
    , "    bool expected_needs_eviction;"
    , "}"
    , ""
    , "struct LeanPoliciesEngineAcceptVec"
    , "{"
    , "    bool use_budget;"
    , "    sz max_entries;"
    , "    long ttl_sec;"
    , "    sz max_bytes;"
    , "    bool expected_accepted;"
    , "}"
    , ""
    , "struct LeanPoliciesAddDurationVec"
    , "{"
    , "    ulong base_ticks;"
    , "    long ttl_sec;"
    , "    ulong expected_ticks;"
    , "}"
    , ""
    , "struct LeanPoliciesTtlVec"
    , "{"
    , "    ulong now_ticks;"
    , "    ulong expires_at_ticks;"
    , "    bool expected_fresh;"
    , "}"
    , ""
    , "struct LeanPoliciesCachedBrotliVec"
    , "{"
    , "    sz raw_len;"
    , "    int payload_kind;"
    , "    bool alloc_ok;"
    , "    bool expected_entry_accepted;"
    , "    bool expected_has_brotli;"
    , "    int expected_brotli_fault;"
    , "}"
    , ""
    , "struct LeanPoliciesEphemeralVec"
    , "{"
    , "    sz raw_len;"
    , "    bool wants_brotli;"
    , "    int payload_kind;"
    , "    bool alloc_ok;"
    , "    bool expected_is_brotli;"
    , "}"
    , ""
    , "struct LeanPoliciesEvictEntry"
    , "{"
    , "    int expiry_mode;"
    , "    long ttl_rank_sec;"
    , "}"
    , ""
    , "struct LeanPoliciesEvictVec"
    , "{"
    , "    sz offset;"
    , "    sz entry_count;"
    , "    sz sweep_cursor;"
    , "    bool has_victim;"
    , "    sz expected_victim_idx;"
    , "    sz expected_next_cursor;"
    , "}"
    , ""
    , "struct LeanFailResizeAllocator (Allocator)"
    , "{"
    , "    Allocator inner;"
    , "}"
    , ""
    , "fn void*? LeanFailResizeAllocator.acquire(&self, sz bytes, AllocInitType init_type, sz alignment) @dynamic"
    , "{"
    , "    return self.inner.acquire(bytes, init_type, alignment);"
    , "}"
    , ""
    , "fn void*? LeanFailResizeAllocator.resize(&self, void* old_ptr, sz new_bytes, sz alignment) @dynamic"
    , "{"
    , "    return mem::OUT_OF_MEMORY~;"
    , "}"
    , ""
    , "fn void LeanFailResizeAllocator.release(&self, void* old_ptr, bool aligned) @dynamic"
    , "{"
    , "    self.inner.release(old_ptr, aligned);"
    , "}"
    , ""
    , keyPartsArr
    , ""
    , keyVecsArr
    , ""
    , colPartsArr
    , ""
    , colVecsArr
    , ""
    , budgetArr
    , ""
    , ttlArr
    , ""
    , cachedBrotliArr
    , ""
    , ephemArr
    , ""
    , evictEntriesArr
    , ""
    , evictVecsArr
    , ""
    , "fn void lean_policies_fill_pattern(char[] dst)"
    , "{"
    , "    String pat = " ++ c3Text "moka::body::pattern;" ++ ";"
    , "    foreach (i, c : dst)"
    , "    {"
    , "        dst[i] = pat[i % pat.len];"
    , "    }"
    , "}"
    , ""
    , "fn void lean_policies_fill_incompressible(char[] dst)"
    , "{"
    , "    ulong state = 0x9e3779b97f4a7c15UL;"
    , "    foreach (i, c : dst)"
    , "    {"
    , "        state += 0x9e3779b97f4a7c15UL;"
    , "        ulong z = state;"
    , "        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9UL;"
    , "        z = (z ^ (z >> 27)) * 0x94d049bb133111ebUL;"
    , "        z = z ^ (z >> 31);"
    , "        dst[i] = (char)(z & 0xffUL);"
    , "    }"
    , "}"
    , ""
    , "fn void lean_policies_test_create_the_cache_key() @test"
    , "{"
    , "    foreach (i, vec : LEAN_POLICIES_KEY_VECTORS)"
    , "    {"
    , "        @pool()"
    , "        {"
    , "            String[] parts = LEAN_POLICIES_KEY_PARTS[vec.offset : vec.part_count];"
    , "            String actual = create_the_cache_key(parts);"
    , "            assert(actual == vec.expected, \"create_the_cache_key mismatch at vector %d\", i);"
    , "        };"
    , "    }"
    , "    foreach (i, pair : LEAN_POLICIES_KEY_COLLISIONS)"
    , "    {"
    , "        @pool()"
    , "        {"
    , "            String[] parts_a = LEAN_POLICIES_COLLISION_PARTS[pair.offset_a : pair.count_a];"
    , "            String[] parts_b = LEAN_POLICIES_COLLISION_PARTS[pair.offset_b : pair.count_b];"
    , "            String key_a = create_the_cache_key(parts_a);"
    , "            String key_b = create_the_cache_key(parts_b);"
    , "            assert(key_a == pair.expected && key_b == pair.expected, \"cache key collision mismatch at pair %d\", i);"
    , "        };"
    , "    }"
    , "}"
    , ""
    , "fn void lean_policies_test_byte_budget_predicates() @test"
    , "{"
    , "    char[] scratch = alloc::alloc_array(mem, char, 8192);"
    , "    defer mem::free(scratch.ptr);"
    , "    mem::set(scratch.ptr, 'x', scratch.len);"
    , "    foreach (i, vec : LEAN_POLICIES_BUDGET_VECTORS)"
    , "    {"
    , "        CacheEngine* engine = null;"
    , "        if (vec.max_bytes == 0)"
    , "        {"
    , "            engine = create_the_cache_engine(vec.max_entries, 60);"
    , "        }"
    , "        else"
    , "        {"
    , "            engine = create_the_cache_engine_with_byte_budget(vec.max_entries, 60, vec.max_bytes);"
    , "        }"
    , "        assert(engine != null, \"budget engine creation failed at vector %d\", i);"
    , "        engine.count.store(vec.current_count, RELAXED);"
    , "        engine.byte_count.store(vec.current_bytes, RELAXED);"
    , "        CacheEntry entry = { .raw = (String)scratch.ptr[:vec.raw_len], .brotli = (String)scratch.ptr[:vec.brotli_len] };"
    , "        assert(engine.exceeds_the_byte_budget(&entry) == vec.expected_exceeds, \"exceeds_the_byte_budget mismatch at vector %d\", i);"
    , "        assert(engine.needs_the_eviction_for(&entry) == vec.expected_needs_eviction, \"needs_the_eviction_for mismatch at vector %d\", i);"
    , "        dispose_the_cache_engine(engine);"
    , "    }"
    , "}"
    , ""
    , "fn void lean_policies_test_ttl_expiry() @test"
    , "{"
    , "    foreach (i, vec : LEAN_POLICIES_ENGINE_ACCEPT_VECTORS)"
    , "    {"
    , "        CacheEngine* engine = null;"
    , "        if (vec.use_budget)"
    , "        {"
    , "            engine = create_the_cache_engine_with_byte_budget(vec.max_entries, vec.ttl_sec, vec.max_bytes);"
    , "        }"
    , "        else"
    , "        {"
    , "            engine = create_the_cache_engine(vec.max_entries, vec.ttl_sec);"
    , "        }"
    , "        assert((engine != null) == vec.expected_accepted, \"engine creation limit mismatch at vector %d\", i);"
    , "        dispose_the_cache_engine(engine);"
    , "    }"
    , "    foreach (i, vec : LEAN_POLICIES_ADD_DURATION_VECTORS)"
    , "    {"
    , "        Clock got = add_duration_saturating((Clock)vec.base_ticks, time::sec(vec.ttl_sec));"
    , "        assert((ulong)got == vec.expected_ticks, \"add_duration_saturating mismatch at vector %d\", i);"
    , "    }"
    , "    long[3] put_ttls = { 1, 60, MAX_TTL_SECONDS };"
    , "    foreach (ttl_sec : put_ttls)"
    , "    {"
    , "        CacheEngine* engine = create_the_cache_engine(4, ttl_sec);"
    , "        assert(engine != null, \"put_entry ttl engine creation failed\");"
    , "        CacheEntry*? created = create_the_cache_entry(\"ttl|put\", \"ttl-body\");"
    , "        assert(@ok(created), \"create_the_cache_entry failed in put_entry ttl test\");"
    , "        CacheEntry* entry = created!!;"
    , "        entry.owner = engine;"
    , "        CacheShard* shard = engine.map.shard(\"ttl|put\");"
    , "        Clock now_before = clock::now();"
    , "        engine.put_entry(shard, entry);"
    , "        assert(entry.expires_at >= now_before, \"put_entry expires_at wrapped into past\");"
    , "        assert(engine.lookup_fresh(shard, \"ttl|put\", now_before) == entry, \"newly inserted entry must be fresh\");"
    , "        dispose_the_cache_engine(engine);"
    , "    }"
    , "    foreach (i, vec : LEAN_POLICIES_TTL_VECTORS)"
    , "    {"
    , "        CacheEngine* engine = create_the_cache_engine(4, 60);"
    , "        assert(engine != null, \"ttl engine creation failed at vector %d\", i);"
    , "        CacheEntry*? created = create_the_cache_entry(\"ttl|key\", \"ttl-body\");"
    , "        if (catch created)"
    , "        {"
    , "            dispose_the_cache_engine(engine);"
    , "            assert(false, \"create_the_cache_entry failed at ttl vector %d\", i);"
    , "        }"
    , "        CacheEntry* entry = created;"
    , "        entry.owner = engine;"
    , "        CacheShard* shard = engine.map.shard(\"ttl|key\");"
    , "        engine.put_entry(shard, entry);"
    , "        entry.expires_at = (Clock)vec.expires_at_ticks;"
    , "        CacheEntry* got = engine.lookup_fresh(shard, \"ttl|key\", (Clock)vec.now_ticks);"
    , "        assert((got != null) == vec.expected_fresh, \"lookup_fresh mismatch at ttl vector %d\", i);"
    , "        if (vec.expected_fresh)"
    , "        {"
    , "            assert(count_the_live_cache_entries(engine) == 1, \"fresh entry must stay live at ttl vector %d\", i);"
    , "        }"
    , "        else"
    , "        {"
    , "            assert(count_the_live_cache_entries(engine) == 0, \"expired entry must detach at ttl vector %d\", i);"
    , "        }"
    , "        dispose_the_cache_engine(engine);"
    , "    }"
    , "}"
    , ""
    , "fn void lean_policies_test_cached_and_ephemeral_compression() @test"
    , "{"
    , "    char[] buf_y = alloc::alloc_array(mem, char, 16384);"
    , "    char[] buf_pat = alloc::alloc_array(mem, char, 16384);"
    , "    char[] buf_rand = alloc::alloc_array(mem, char, 16384);"
    , "    defer"
    , "    {"
    , "        mem::free(buf_y.ptr);"
    , "        mem::free(buf_pat.ptr);"
    , "        mem::free(buf_rand.ptr);"
    , "    };"
    , "    mem::set(buf_y.ptr, 'y', buf_y.len);"
    , "    lean_policies_fill_pattern(buf_pat);"
    , "    lean_policies_fill_incompressible(buf_rand);"
    , "    char[] decoded_buf = alloc::alloc_array(mem, char, 16384);"
    , "    defer mem::free(decoded_buf.ptr);"
    , "    NullAllocator null_alloc = {};"
    , "    char[] null_slice = ((char*)null)[:1024];"
    , "    assert(@catch(compress_the_bytes_with_brotli(mem, null_slice)) == BROTLI_INVALID_INPUT, \"null ptr must return BROTLI_INVALID_INPUT\");"
    , "    foreach (i, vec : LEAN_POLICIES_CACHED_BROTLI_VECTORS)"
    , "    {"
    , "        char[] chosen = buf_y;"
    , "        if (vec.payload_kind == 1)"
    , "        {"
    , "            chosen = buf_pat;"
    , "        }"
    , "        else if (vec.payload_kind == 2)"
    , "        {"
    , "            chosen = buf_rand;"
    , "        }"
    , "        char[] input_slice = chosen[:vec.raw_len];"
    , "        Allocator use_alloc = mem;"
    , "        if (!vec.alloc_ok)"
    , "        {"
    , "            use_alloc = &null_alloc;"
    , "        }"
    , "        char[]? res = compress_the_bytes_with_brotli(use_alloc, input_slice);"
    , "        if (vec.expected_brotli_fault == 0)"
    , "        {"
    , "            assert(@ok(res), \"cached brotli must succeed at vector %d\", i);"
    , "            char[] comp = res!!;"
    , "            assert(comp.len > 0 && comp.len < input_slice.len, \"cached brotli must shrink strictly at vector %d\", i);"
    , "            CULongLong dec_len = (CULongLong)input_slice.len;"
    , "            CInt dec_res = brotli_decoder_decompress((CULongLong)comp.len, (void*)comp.ptr, &dec_len, (void*)decoded_buf.ptr);"
    , "            assert(dec_res == BROTLI_DECODER_RESULT_SUCCESS && (sz)dec_len == input_slice.len, \"cached brotli must decode at vector %d\", i);"
    , "            assert(mem::equals(decoded_buf.ptr, (void*)input_slice.ptr, input_slice.len), \"cached brotli roundtrip mismatch at vector %d\", i);"
    , "            mem::free(comp.ptr);"
    , "        }"
    , "        else if (vec.expected_brotli_fault == 1)"
    , "        {"
    , "            assert(@catch(res) == BROTLI_INVALID_INPUT, \"expected BROTLI_INVALID_INPUT at cached vector %d\", i);"
    , "        }"
    , "        else if (vec.expected_brotli_fault == 2)"
    , "        {"
    , "            assert(@catch(res) == BROTLI_NOT_SMALLER, \"expected BROTLI_NOT_SMALLER at cached vector %d\", i);"
    , "        }"
    , "        else"
    , "        {"
    , "            assert(@catch(res) == mem::OUT_OF_MEMORY, \"expected OUT_OF_MEMORY at cached vector %d\", i);"
    , "        }"
    , "        if (vec.alloc_ok)"
    , "        {"
    , "            CacheEntry*? created = create_the_cache_entry(\"cb|k\", (String)input_slice);"
    , "            assert(@ok(created) == vec.expected_entry_accepted, \"create_the_cache_entry acceptance mismatch at vector %d\", i);"
    , "            if (try e = created)"
    , "            {"
    , "                assert((e.brotli.len > 0) == vec.expected_has_brotli, \"create_the_cache_entry brotli presence mismatch at vector %d\", i);"
    , "                dispose_the_cache_entry(e);"
    , "            }"
    , "        }"
    , "    }"
    , "    TrackingAllocator tracker;"
    , "    tracker.init(mem);"
    , "    defer tracker.free();"
    , "    LeanFailResizeAllocator fail_resize = { .inner = &tracker };"
    , "    char[]? leak_test = compress_the_bytes_with_brotli(&fail_resize, buf_y[:4096]);"
    , "    assert(@catch(leak_test) == mem::OUT_OF_MEMORY, \"realloc failure must propagate OUT_OF_MEMORY\");"
    , "    assert(tracker.allocation_count() == 0, \"realloc failure must not leak allocated scratch buffer\");"
    , "    char[] tiny_out = buf_y[:4];"
    , "    assert(@catch(encode_the_bytes_with_brotli(EPHEMERAL_BROTLI_QUALITY, EPHEMERAL_BROTLI_WINDOW, buf_y[:2048], tiny_out)) == BROTLI_COMPRESSION_FAILED, \"tiny buffer must yield BROTLI_COMPRESSION_FAILED\");"
    , "    assert(@catch(encode_the_bytes_with_brotli(EPHEMERAL_BROTLI_QUALITY, EPHEMERAL_BROTLI_WINDOW, buf_rand[:2048], decoded_buf[:2048])) == BROTLI_COMPRESSION_FAILED || @catch(encode_the_bytes_with_brotli(EPHEMERAL_BROTLI_QUALITY, EPHEMERAL_BROTLI_WINDOW, buf_rand[:2048], decoded_buf[:4096])) == BROTLI_NOT_SMALLER, \"incompressible buffer must yield BROTLI_NOT_SMALLER\");"
    , "    foreach (i, vec : LEAN_POLICIES_EPHEMERAL_VECTORS)"
    , "    {"
    , "        char[] chosen = buf_y;"
    , "        if (vec.payload_kind == 1)"
    , "        {"
    , "            chosen = buf_pat;"
    , "        }"
    , "        else if (vec.payload_kind == 2)"
    , "        {"
    , "            chosen = buf_rand;"
    , "        }"
    , "        String raw = (String)chosen[:vec.raw_len];"
    , "        Allocator use_alloc = mem;"
    , "        if (!vec.alloc_ok)"
    , "        {"
    , "            use_alloc = &null_alloc;"
    , "        }"
    , "        CompressedBody answer = compress_the_ephemeral_body(use_alloc, raw, vec.wants_brotli);"
    , "        assert(answer.is_brotli == vec.expected_is_brotli, \"compress_the_ephemeral_body is_brotli mismatch at vector %d\", i);"
    , "        if (answer.is_brotli)"
    , "        {"
    , "            assert(answer.bytes.len > 0 && answer.bytes.len < raw.len, \"ephemeral brotli must shrink strictly at vector %d\", i);"
    , "            CULongLong decoded_len = (CULongLong)raw.len;"
    , "            CInt dec_res = brotli_decoder_decompress((CULongLong)answer.bytes.len, (void*)answer.bytes.ptr, &decoded_len, (void*)decoded_buf.ptr);"
    , "            assert(dec_res == BROTLI_DECODER_RESULT_SUCCESS, \"ephemeral brotli must decode at vector %d\", i);"
    , "            assert((sz)decoded_len == raw.len, \"ephemeral brotli decoded len mismatch at vector %d\", i);"
    , "            assert(mem::equals(decoded_buf.ptr, (void*)raw.ptr, raw.len), \"ephemeral brotli roundtrip mismatch at vector %d\", i);"
    , "            mem::free((void*)answer.bytes.ptr);"
    , "        }"
    , "        else"
    , "        {"
    , "            assert(answer.bytes.ptr == raw.ptr && answer.bytes.len == raw.len, \"non-brotli ephemeral body must return input slice at vector %d\", i);"
    , "        }"
    , "    }"
    , "}"
    , ""
    , "fn void lean_policies_test_clock_eviction() @test"
    , "{"
    , "    String[128] shard_keys;"
    , "    int filled_shards = 0;"
    , "    ulong probe_idx = 0;"
    , "    while (filled_shards < SHARD_COUNT)"
    , "    {"
    , "        String candidate = string::format(mem, \"lp_k_%d\", probe_idx);"
    , "        sz shard_idx = (sz)(candidate.hash() % SHARD_COUNT);"
    , "        if (shard_keys[shard_idx].len == 0)"
    , "        {"
    , "            shard_keys[shard_idx] = candidate;"
    , "            filled_shards += 1;"
    , "        }"
    , "        else"
    , "        {"
    , "            candidate.free(mem);"
    , "        }"
    , "        probe_idx += 1;"
    , "    }"
    , "    defer"
    , "    {"
    , "        foreach (k : shard_keys)"
    , "        {"
    , "            k.free(mem);"
    , "        }"
    , "    };"
    , "    foreach (i, vec : LEAN_POLICIES_EVICT_VECTORS)"
    , "    {"
    , "        CacheEngine* engine = create_the_cache_engine(256, 60);"
    , "        assert(engine != null, \"evict engine creation failed at vector %d\", i);"
    , "        Clock base_now = clock::now();"
    , "        LeanPoliciesEvictEntry[] specs = LEAN_POLICIES_EVICT_ENTRIES[vec.offset : vec.entry_count];"
    , "        foreach (j, e_spec : specs)"
    , "        {"
    , "            CacheEntry*? created = create_the_cache_entry(shard_keys[j], \"evict-val\");"
    , "            if (catch created)"
    , "            {"
    , "                dispose_the_cache_engine(engine);"
    , "                assert(false, \"create_the_cache_entry failed at evict vector %d\", i);"
    , "            }"
    , "            CacheEntry* entry = created;"
    , "            entry.owner = engine;"
    , "            CacheShard* shard = engine.map.shard(shard_keys[j]);"
    , "            engine.put_entry(shard, entry);"
    , "            if (e_spec.expiry_mode == 0)"
    , "            {"
    , "                long rank_capped = e_spec.ttl_rank_sec;"
    , "                if (rank_capped > 200)"
    , "                {"
    , "                    rank_capped = 200;"
    , "                }"
    , "                if (base_now > (Clock)300_000_000_000UL)"
    , "                {"
    , "                    entry.expires_at = base_now - time::sec(250 - rank_capped);"
    , "                }"
    , "                else"
    , "                {"
    , "                    entry.expires_at = (Clock)(rank_capped + 1);"
    , "                }"
    , "            }"
    , "            else if (e_spec.expiry_mode == 1)"
    , "            {"
    , "                entry.expires_at = base_now;"
    , "            }"
    , "            else if (e_spec.expiry_mode == 3)"
    , "            {"
    , "                entry.expires_at = (Clock)0;"
    , "            }"
    , "            else if (e_spec.expiry_mode == 4)"
    , "            {"
    , "                entry.expires_at = (Clock)ulong::max;"
    , "            }"
    , "            else"
    , "            {"
    , "                entry.expires_at = add_duration_saturating(base_now, time::sec(1000 + e_spec.ttl_rank_sec));"
    , "            }"
    , "        }"
    , "        engine.sweep_cursor = vec.sweep_cursor;"
    , "        engine.evict_one();"
    , "        assert(engine.sweep_cursor == vec.expected_next_cursor, \"evict_one next_cursor mismatch at vector %d\", i);"
    , "        if (vec.has_victim)"
    , "        {"
    , "            assert(count_the_live_cache_entries(engine) == (long)(vec.entry_count - 1), \"evict_one live count mismatch at vector %d\", i);"
    , "            foreach (j, e_spec : specs)"
    , "            {"
    , "                CacheShard* shard = engine.map.shard(shard_keys[j]);"
    , "                bool alive = false;"
    , "                if (try slot = shard.table.get(shard_keys[j]) && slot.entry != null)"
    , "                {"
    , "                    alive = true;"
    , "                }"
    , "                if ((sz)j == vec.expected_victim_idx)"
    , "                {"
    , "                    assert(!alive, \"expected victim was not detached at evict vector %d\", i);"
    , "                }"
    , "                else"
    , "                {"
    , "                    assert(alive, \"non-victim entry was detached at evict vector %d\", i);"
    , "                }"
    , "            }"
    , "        }"
    , "        else"
    , "        {"
    , "            assert(count_the_live_cache_entries(engine) == (long)vec.entry_count, \"evict_one empty live count mismatch at vector %d\", i);"
    , "        }"
    , "        dispose_the_cache_engine(engine);"
    , "    }"
    , "}"
    , ""
    ]

def generated : List (String × String) :=
  [("lean_policies_conformance_test.c3", generatedC3Source)]

end MokaSpec.Policies
