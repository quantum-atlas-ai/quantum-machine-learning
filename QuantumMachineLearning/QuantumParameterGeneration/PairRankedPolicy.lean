module

public import QuantumMachineLearning.QuantumParameterGeneration.PairPayloadBytes
public import QuantumMachineLearning.QuantumParameterGeneration.PairEligiblePolicy
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Prod.Lex

/-!
# Stable score / byte / family ranking of optional pair candidates

The key uses byte-list lexicographic order, not the little-endian integer.
The implementation is the actual left-to-right List.argmin fold: an equal
key retains the first list occurrence. Missing candidates or certificates are
skipped; execution errors belong to a separate Except layer.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

structure PairRankedItem (α κ : Type*) where
  index : κ
  score : α
  payload : List PairPayloadByte
  family : ℕ
  deriving DecidableEq, Repr

abbrev PairRankedKey (α : Type*) := α ×ₗ (List PairPayloadByte ×ₗ ℕ)

def pairRankedKey {α κ : Type*} (a : PairRankedItem α κ) : PairRankedKey α :=
  toLex (a.score, toLex (a.payload, a.family))

theorem pairRankedKey_lt_iff {α κ : Type*} [LinearOrder α]
    (a b : PairRankedItem α κ) :
    pairRankedKey a < pairRankedKey b ↔
      a.score < b.score ∨ a.score = b.score ∧
        (a.payload < b.payload ∨ a.payload = b.payload ∧ a.family < b.family) := by
  simp only [pairRankedKey, Prod.Lex.toLex_lt_toLex]

theorem pairRankedKey_eq_iff {α κ : Type*} (a b : PairRankedItem α κ) :
    pairRankedKey a = pairRankedKey b ↔
      a.score = b.score ∧ a.payload = b.payload ∧ a.family = b.family := by
  change (a.score, (a.payload, a.family)) = (b.score, (b.payload, b.family)) ↔ _
  simp only [Prod.mk.injEq]

theorem pairRankedKey_score_le {α κ : Type*} [LinearOrder α]
    {a b : PairRankedItem α κ} (h : pairRankedKey a ≤ pairRankedKey b) :
    a.score ≤ b.score :=
  Prod.Lex.monotone_fst _ _ h

/-- Strict replacement in the fold preserves the first occurrence on exact key ties. -/
def pairRankedBest {α κ : Type*} [LinearOrder α]
    (items : List (PairRankedItem α κ)) : Option (PairRankedItem α κ) :=
  items.argmin pairRankedKey

theorem pairRankedBest_eq_none {α κ : Type*} [LinearOrder α]
    (items : List (PairRankedItem α κ)) :
    pairRankedBest items = none ↔ items = [] :=
  List.argmin_eq_none

theorem pairRankedBest_mem {α κ : Type*} [LinearOrder α]
    {items : List (PairRankedItem α κ)} {a : PairRankedItem α κ}
    (h : pairRankedBest items = some a) : a ∈ items :=
  List.argmin_mem h

theorem pairRankedBest_key_le {α κ : Type*} [LinearOrder α]
    {items : List (PairRankedItem α κ)} {a : PairRankedItem α κ}
    (h : pairRankedBest items = some a) {b : PairRankedItem α κ} (hb : b ∈ items) :
    pairRankedKey a ≤ pairRankedKey b :=
  List.le_of_mem_argmin hb h

theorem pairRankedBest_score_le {α κ : Type*} [LinearOrder α]
    {items : List (PairRankedItem α κ)} {a : PairRankedItem α κ}
    (h : pairRankedBest items = some a) {b : PairRankedItem α κ} (hb : b ∈ items) :
    a.score ≤ b.score :=
  pairRankedKey_score_le (pairRankedBest_key_le h hb)

theorem pairRankedBest_eq_some_iff {α κ : Type*} [LinearOrder α] [DecidableEq κ]
    (items : List (PairRankedItem α κ)) (a : PairRankedItem α κ) :
    pairRankedBest items = some a ↔
      a ∈ items ∧ (∀ b ∈ items, pairRankedKey a ≤ pairRankedKey b) ∧
        ∀ b ∈ items, pairRankedKey b ≤ pairRankedKey a →
          items.idxOf a ≤ items.idxOf b :=
  List.argmin_eq_some_iff

theorem pairRankedBest_first_equal_key {α κ : Type*} [LinearOrder α] [DecidableEq κ]
    {items : List (PairRankedItem α κ)} {a b : PairRankedItem α κ}
    (h : pairRankedBest items = some a) (hb : b ∈ items)
    (he : pairRankedKey b = pairRankedKey a) :
    items.idxOf a ≤ items.idxOf b :=
  ((pairRankedBest_eq_some_iff items a).mp h).2.2 b hb he.le

theorem pairRankedBest_cons {α κ : Type*} [LinearOrder α]
    (a : PairRankedItem α κ) (items : List (PairRankedItem α κ)) :
    pairRankedBest (a :: items) =
      match pairRankedBest items with
      | none => some a
      | some b => if pairRankedKey b < pairRankedKey a then some b else some a :=
  by
    unfold pairRankedBest
    rw [List.argmin_cons]
    cases List.argmin pairRankedKey items <;> rfl

/-- The blended production order: choose the best available item, then test its score. -/
def pairRankedChoose {α κ : Type*} [LinearOrder α]
    (cut : α) (items : List (PairRankedItem α κ)) : Option (PairRankedItem α κ) :=
  match pairRankedBest items with
  | none => none
  | some a => if a.score ≤ cut then some a else none

theorem pairRankedChoose_eq_some_iff {α κ : Type*} [LinearOrder α]
    (cut : α) (items : List (PairRankedItem α κ)) (a : PairRankedItem α κ) :
    pairRankedChoose cut items = some a ↔
      pairRankedBest items = some a ∧ a.score ≤ cut := by
  unfold pairRankedChoose
  cases h : pairRankedBest items with
  | none => simp
  | some b =>
    by_cases hb : b.score ≤ cut
    · simp only [if_pos hb, Option.some.injEq]
      constructor
      · intro hba; subst b; exact ⟨rfl,hb⟩
      · rintro ⟨rfl,_⟩; rfl
    · simp only [if_neg hb, reduceCtorEq, false_iff, Option.some.injEq]
      rintro ⟨rfl,ha⟩
      exact hb ha

theorem pairRankedChoose_mem {α κ : Type*} [LinearOrder α]
    {cut : α} {items : List (PairRankedItem α κ)} {a : PairRankedItem α κ}
    (h : pairRankedChoose cut items = some a) : a ∈ items :=
  pairRankedBest_mem ((pairRankedChoose_eq_some_iff cut items a).mp h).1

theorem pairRankedChoose_key_le {α κ : Type*} [LinearOrder α]
    {cut : α} {items : List (PairRankedItem α κ)} {a : PairRankedItem α κ}
    (h : pairRankedChoose cut items = some a) {b : PairRankedItem α κ} (hb : b ∈ items) :
    pairRankedKey a ≤ pairRankedKey b :=
  pairRankedBest_key_le ((pairRankedChoose_eq_some_iff cut items a).mp h).1 hb

theorem pairRankedChoose_eq_none {α κ : Type*} [LinearOrder α]
    (cut : α) (items : List (PairRankedItem α κ)) :
    pairRankedChoose cut items = none ↔ ∀ a ∈ items, cut < a.score := by
  cases h : pairRankedBest items with
  | none =>
    have he := (pairRankedBest_eq_none items).mp h
    subst items
    simp [pairRankedChoose, pairRankedBest]
  | some a =>
    constructor
    · intro hn b hb
      have hcut : cut < a.score := by
        by_contra hc
        have hs : a.score ≤ cut := le_of_not_gt hc
        simp [pairRankedChoose,h,hs] at hn
      exact hcut.trans_le (pairRankedBest_score_le h hb)
    · intro hall
      have hs := hall a (pairRankedBest_mem h)
      simp [pairRankedChoose,h,not_le_of_gt hs]

theorem pairRankedChoose_mono_cut {α κ : Type*} [LinearOrder α]
    {cut cut' : α} {items : List (PairRankedItem α κ)} {a : PairRankedItem α κ}
    (hcut : cut ≤ cut') (h : pairRankedChoose cut items = some a) :
    pairRankedChoose cut' items = some a := by
  rcases (pairRankedChoose_eq_some_iff cut items a).mp h with ⟨hb,ha⟩
  exact (pairRankedChoose_eq_some_iff cut' items a).mpr ⟨hb,ha.trans hcut⟩

/-- Filtering acceptable scores before min gives the same item and tie behavior. -/
theorem pairRankedChoose_eq_filter {α κ : Type*} [LinearOrder α]
    (cut : α) (items : List (PairRankedItem α κ)) :
    pairRankedChoose cut items =
      pairRankedBest (items.filter (fun a => decide (a.score ≤ cut))) := by
  induction items with
  | nil => simp [pairRankedChoose,pairRankedBest]
  | cons a items ih =>
    cases hb : pairRankedBest items with
    | none =>
      have he := (pairRankedBest_eq_none items).mp hb
      subst items
      by_cases ha : a.score ≤ cut <;>
        simp [pairRankedChoose,pairRankedBest,ha]
    | some b =>
      have hf : pairRankedBest (items.filter (fun a => decide (a.score ≤ cut))) =
          if b.score ≤ cut then some b else none := by
        rw [← ih]
        simp only [pairRankedChoose,hb]
      by_cases ha : a.score ≤ cut
      · by_cases hc : b.score ≤ cut
        · by_cases hk : pairRankedKey b < pairRankedKey a <;>
            simp [pairRankedChoose,pairRankedBest_cons,hb,ha,hf,hc,hk]
        · have hk : ¬pairRankedKey b < pairRankedKey a := by
            intro h
            exact hc ((pairRankedKey_score_le h.le).trans ha)
          simp [pairRankedChoose,pairRankedBest_cons,hb,ha,hf,hc,hk]
      · by_cases hc : b.score ≤ cut
        · have hk : pairRankedKey b < pairRankedKey a :=
            (pairRankedKey_lt_iff b a).mpr (Or.inl (hc.trans_lt (lt_of_not_ge ha)))
          simp [pairRankedChoose,pairRankedBest_cons,hb,ha,hf,hc,hk]
        · by_cases hk : pairRankedKey b < pairRankedKey a <;>
            simp [pairRankedChoose,pairRankedBest_cons,hb,ha,hf,hc,hk]

/-- A lawful row and an available score together produce the actual serialized item. -/
def pairRankedRowsItem {α : Type*} {b m : ℕ} (j : Fin m)
    (rows : Option (Fin b → PairDyadicRow)) (certificate : Option α) :
    Option (PairRankedItem α (Fin m)) :=
  match rows, certificate with
  | some q, some score => some ⟨j,score,pairPayloadBytes (List.ofFn q),j.val⟩
  | _, _ => none

def pairRankedItems {α : Type*} {b m : ℕ}
    (rows : Fin m → Option (Fin b → PairDyadicRow))
    (certificate : Fin m → Option α) (allowed : Fin m → Bool) :
    List (PairRankedItem α (Fin m)) :=
  (List.finRange m).filterMap fun j =>
    if allowed j then pairRankedRowsItem j (rows j) (certificate j) else none

theorem pairRankedRowsItem_eq_some {α : Type*} {b m : ℕ} (j : Fin m)
    (rows : Option (Fin b → PairDyadicRow)) (certificate : Option α)
    (a : PairRankedItem α (Fin m)) :
    pairRankedRowsItem j rows certificate = some a ↔
      ∃ q score, rows = some q ∧ certificate = some score ∧
        a = ⟨j,score,pairPayloadBytes (List.ofFn q),j.val⟩ := by
  cases rows with
  | none => simp [pairRankedRowsItem]
  | some q =>
    cases certificate with
    | none => simp [pairRankedRowsItem]
    | some score => simp [pairRankedRowsItem,eq_comm]

theorem pairRankedItems_mem_iff {α : Type*} {b m : ℕ}
    (rows : Fin m → Option (Fin b → PairDyadicRow))
    (certificate : Fin m → Option α) (allowed : Fin m → Bool)
    (a : PairRankedItem α (Fin m)) :
    a ∈ pairRankedItems rows certificate allowed ↔
      allowed a.index = true ∧ ∃ q, rows a.index = some q ∧
        certificate a.index = some a.score ∧
        a.payload = pairPayloadBytes (List.ofFn q) ∧ a.family = a.index.val := by
  unfold pairRankedItems
  simp only [List.mem_filterMap,List.mem_finRange,true_and]
  constructor
  · rintro ⟨j,hj⟩
    by_cases ha : allowed j = true
    · rw [if_pos ha,pairRankedRowsItem_eq_some] at hj
      rcases hj with ⟨q,score,hq,hs,rfl⟩
      exact ⟨ha,q,hq,hs,rfl,rfl⟩
    · simp [ha] at hj
  · rintro ⟨ha,q,hq,hs,hp,hf⟩
    refine ⟨a.index,?_⟩
    rw [if_pos ha,pairRankedRowsItem_eq_some]
    refine ⟨q,a.score,hq,hs,?_⟩
    cases a
    simp_all

/-- Original positions supply the production family/alpha order, even for restricted policies. -/
noncomputable def pairRankedLookItems {X Y : Type*} {b m : ℕ}
    (e : X ≃ (Fin b → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X (Fin b) m) (allowed : Fin m → Bool)
    (ω : ℕ → X) (t : Option (Fin 15)) : List (PairRankedItem ℝ (Fin m)) :=
  pairRankedItems (pairEligibleRowsAt rows ω t)
    (pairEligibleCertificate e r rows ω t) allowed

noncomputable def pairRankedLookChoose {X Y : Type*} {b m : ℕ}
    (e : X ≃ (Fin b → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X (Fin b) m) (allowed : Fin m → Bool)
    (η : ℝ) (ω : ℕ → X) (t : Option (Fin 15)) :
    Option (PairRankedItem ℝ (Fin m)) :=
  pairRankedChoose (η^2) (pairRankedLookItems e r rows allowed ω t)

theorem pairRankedLookChoose_returned {X Y : Type*} {b m : ℕ}
    (e : X ≃ (Fin b → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X (Fin b) m) (allowed : Fin m → Bool)
    (η : ℝ) (ω : ℕ → X) (t : Option (Fin 15))
    (a : PairRankedItem ℝ (Fin m))
    (h : pairRankedLookChoose e r rows allowed η ω t = some a) :
    allowed a.index = true ∧ ∃ q, pairEligibleRowsAt rows ω t a.index = some q ∧
      pairEligibleCertificate e r rows ω t a.index = some a.score ∧
      a.payload = pairPayloadBytes (List.ofFn q) ∧ a.family = a.index.val ∧
      a.score ≤ η^2 := by
  have hm := pairRankedChoose_mem h
  rcases (pairRankedItems_mem_iff _ _ allowed a).mp hm with ⟨ha,q,hq,hs,hp,hf⟩
  exact ⟨ha,q,hq,hs,hp,hf,((pairRankedChoose_eq_some_iff _ _ a).mp h).2⟩

theorem pairRankedLookChoose_key_le {X Y : Type*} {b m : ℕ}
    (e : X ≃ (Fin b → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X (Fin b) m) (allowed : Fin m → Bool)
    (η : ℝ) (ω : ℕ → X) (t : Option (Fin 15))
    (a c : PairRankedItem ℝ (Fin m))
    (h : pairRankedLookChoose e r rows allowed η ω t = some a)
    (hc : c ∈ pairRankedLookItems e r rows allowed ω t) :
    pairRankedKey a ≤ pairRankedKey c :=
  pairRankedChoose_key_le h hc

theorem pairRankedLookItems_congr {X Y : Type*} {b m : ℕ}
    (e : X ≃ (Fin b → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X (Fin b) m) (allowed : Fin m → Bool)
    (t : Option (Fin 15)) {ω ω' : ℕ → X}
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairRankedLookItems e r rows allowed ω t = pairRankedLookItems e r rows allowed ω' t := by
  have hp : pairRecordPrefix (pairLookSampleSize t) ω =
      pairRecordPrefix (pairLookSampleSize t) ω' := by
    funext z
    exact h z.val z.isLt
  have hr : pairEligibleRowsAt rows ω t = pairEligibleRowsAt rows ω' t := by
    funext j
    simp only [pairEligibleRowsAt,hp]
  have hc : pairEligibleCertificate e r rows ω t = pairEligibleCertificate e r rows ω' t := by
    funext j
    exact pairEligibleCertificate_congr e r rows t j h
  simp only [pairRankedLookItems,hr,hc]

theorem pairRankedLookChoose_congr {X Y : Type*} {b m : ℕ}
    (e : X ≃ (Fin b → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X (Fin b) m) (allowed : Fin m → Bool)
    (η : ℝ) (t : Option (Fin 15)) {ω ω' : ℕ → X}
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairRankedLookChoose e r rows allowed η ω t =
      pairRankedLookChoose e r rows allowed η ω' t := by
  unfold pairRankedLookChoose
  rw [pairRankedLookItems_congr e r rows allowed t h]

end Qatlib.QuantumParameterGeneration
