module

public import QuantumMachineLearning.Papers.MassiveData26.DensityRestoringPartition
public import QuantumMachineLearning.Papers.MassiveData26.NoisyEncoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Encoding deficiency for the NOPE simulation

The current encoding law is uniform on full tables. Its marginal on
the free coordinates need not be uniform. Its largest atom is the
largest projection fiber divided by the support size. This gives
Definition E.23 and the conditioning and projection bounds used in
Equation (479) of arXiv:2604.07639v2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open scoped Classical

noncomputable section
@[expose] public section

variable {I C : Type*} [Fintype I] [Fintype C]

/-- The largest multiplicity of a value on the designated coordinates
among the full tables in the support. -/
def maxFiberCount (S : Finset (I → C)) (F : Finset I) : ℕ :=
  Finset.univ.sup fun y : I → C => (densityFiber S F y).card

/-- Every projection fiber is bounded by the largest fiber count. -/
theorem card_densityFiber_le_max (S : Finset (I → C)) (F : Finset I) (y : I → C) :
    (densityFiber S F y).card ≤ maxFiberCount S F :=
  Finset.le_sup (f := fun z : I → C => (densityFiber S F z).card) (Finset.mem_univ y)

/-- Every nonempty support has a positive largest fiber count. -/
theorem maxFiberCount_pos (S : Finset (I → C)) (F : Finset I) (hS : S.Nonempty) :
    0 < maxFiberCount S F := by
  obtain ⟨y, hy⟩ := hS
  have hp : 0 < (densityFiber S F y).card :=
    Finset.card_pos.mpr ⟨y, mem_densityFiber.mpr ⟨hy, fun _ _ => rfl⟩⟩
  exact hp.trans_le (card_densityFiber_le_max S F y)

/-- Enlarging the support can only increase the maximum multiplicity of
a free-coordinate pattern. -/
theorem maxFiberCount_mono {A B : Finset (I → C)} (hAB : A ⊆ B) (F : Finset I) :
    maxFiberCount A F ≤ maxFiberCount B F := by
  apply Finset.sup_le_iff.mpr
  intro y _
  refine (Finset.card_le_card ?_).trans (card_densityFiber_le_max B F y)
  intro x hx
  obtain ⟨hm, he⟩ := mem_densityFiber.mp hx
  exact mem_densityFiber.mpr ⟨hAB hm, he⟩

/-- A support with prescribed values outside a set of coordinates has
at most one old projection fiber per assignment to that set. -/
theorem card_le_assignment_count_mul_max {A B : Finset (I → C)} (hAB : A ⊆ B)
    (F J : Finset I) (hfixed : ∀ x ∈ A, ∀ y ∈ A, ∀ i ∈ F, i ∉ J → x i = y i) :
    A.card ≤ Fintype.card C ^ J.card * maxFiberCount B F := by
  classical
  let read : (I → C) → (J → C) := fun x i => x i.val
  have hc : A.card = ∑ z : J → C, (A.filter fun x => read x = z).card :=
    Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hf (z : J → C) : (A.filter fun x => read x = z).card ≤ maxFiberCount B F := by
    by_cases h : (A.filter fun x => read x = z).Nonempty
    · obtain ⟨y, hy⟩ := h
      refine (Finset.card_le_card ?_).trans (card_densityFiber_le_max B F y)
      intro x hx
      obtain ⟨hxA, hxz⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hyz⟩ := Finset.mem_filter.mp hy
      refine mem_densityFiber.mpr ⟨hAB hxA, ?_⟩
      intro i hi
      by_cases hj : i ∈ J
      · exact congrFun (hxz.trans hyz.symm) ⟨i, hj⟩
      · exact hfixed x hxA y hyA i hi hj
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _
  calc
    _ = ∑ z : J → C, (A.filter fun x => read x = z).card := hc
    _ ≤ ∑ _ : J → C, maxFiberCount B F := Finset.sum_le_sum (fun z _ => hf z)
    _ = _ := by simp

/-- Pigeonhole bound for the possible values on the free coordinates. -/
theorem card_le_free_count_mul_max (S : Finset (I → C)) (F : Finset I) :
    S.card ≤ Fintype.card C ^ F.card * maxFiberCount S F :=
  card_le_assignment_count_mul_max (fun _ h => h) F F (fun _ _ _ _ _ hi hn => (hn hi).elim)

/-- Forgetting coordinates enlarges each marginal atom by at most
the number of assignments on those coordinates. This is Lemma E.7. -/
theorem maxFiberCount_remove_le [DecidableEq I] (S : Finset (I → C)) (F J : Finset I) :
    maxFiberCount S (F \ J) ≤ Fintype.card C ^ J.card * maxFiberCount S F := by
  apply Finset.sup_le_iff.mpr
  intro z _
  apply card_le_assignment_count_mul_max (fun _ h => (mem_densityFiber.mp h).1) F J
  intro x hx y hy i hi hj
  have hdiff := Finset.mem_sdiff.mpr ⟨hi, hj⟩
  exact ((mem_densityFiber.mp hx).2 i hdiff).trans ((mem_densityFiber.mp hy).2 i hdiff).symm

/-- When the active cell already fixes the forgotten coordinates, the
largest atom cannot grow. The old comparison support may be larger
than the chosen cell. -/
theorem maxFiberCount_remove_fixed_le [DecidableEq I] {A B : Finset (I → C)} (hAB : A ⊆ B)
    (F J : Finset I) (y : I → C) (hfixed : ∀ x ∈ A, ∀ i ∈ J, x i = y i) :
    maxFiberCount A (F \ J) ≤ maxFiberCount B F := by
  apply Finset.sup_le_iff.mpr
  intro z _
  let v : I → C := fun i => if i ∈ J then y i else z i
  refine (Finset.card_le_card ?_).trans (card_densityFiber_le_max B F v)
  intro x hx
  obtain ⟨hxA, hxz⟩ := mem_densityFiber.mp hx
  refine mem_densityFiber.mpr ⟨hAB hxA, ?_⟩
  intro i hi
  by_cases hj : i ∈ J
  · simpa only [v, ite_eq_left hj] using hfixed x hxA i hj
  · simpa only [v, ite_eq_right hj] using hxz i (Finset.mem_sdiff.mpr ⟨hi, hj⟩)

variable {b : ℕ}

/-- The deficiency contributed by one side: the number of free bits
minus the min-entropy of the uniform support projected to those bits. -/
def tableDeficiency (S : Finset (I → BitString b)) (F : Finset I) : ℝ :=
  (b : ℝ) * F.card + Real.logb 2 (maxFiberCount S F) - Real.logb 2 S.card

/-- The two-sided deficiency in Definition E.23. -/
def rectangleDeficiency (A B : Finset (I → BitString b)) (F : Finset I) : ℝ :=
  tableDeficiency A F + tableDeficiency B F

/-- A block of `b` bits has `2^b` possible values. -/
private theorem card_bitString : Fintype.card (BitString b) = 2 ^ b := by
  simp [BitString]

/-- The projected uniform support cannot have more entropy than its
free register. -/
theorem tableDeficiency_nonneg (S : Finset (I → BitString b)) (F : Finset I) (hS : S.Nonempty) :
    0 ≤ tableDeficiency S F := by
  have hm : (0 : ℝ) < maxFiberCount S F := by exact_mod_cast maxFiberCount_pos S F hS
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h := card_le_free_count_mul_max S F
  rw [card_bitString, ← pow_mul] at h
  have hr : (S.card : ℝ) ≤ (2 : ℝ) ^ (b * F.card) * (maxFiberCount S F : ℝ) := by
    exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hs hr
  rw [Real.logb_mul (by positivity) hm.ne', Real.logb_pow,
    show Real.logb 2 2 = 1 by norm_num [Real.logb], mul_one, Nat.cast_mul] at hl
  unfold tableDeficiency
  linarith

/-- With all full tables possible and all coordinates free, the
one-sided deficiency is zero for the caller's address enumeration. -/
theorem initial_tableDeficiency_of_decidableEq [DecidableEq I] :
    tableDeficiency (Finset.univ : Finset (I → BitString b)) (Finset.univ : Finset I) = 0 := by
  have hf (y : I → BitString b) :
      densityFiber Finset.univ Finset.univ y = {y} := by
    ext x
    simp only [mem_densityFiber, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      exact h i trivial
    · rintro rfl i _
      rfl
  have hm : maxFiberCount (Finset.univ : Finset (I → BitString b)) (Finset.univ : Finset I) = 1 := by
    apply le_antisymm
    · apply Finset.sup_le_iff.mpr
      intro y _
      rw [hf, Finset.card_singleton]
    · have h := card_densityFiber_le_max Finset.univ Finset.univ (fun (_ : I) (_ : Fin b) => false)
      simpa only [hf, Finset.card_singleton] using h
  have hcount : (Finset.univ : Finset (I → BitString b)).card = 2 ^ (b * Fintype.card I) := by
    rw [Finset.card_univ, Fintype.card_fun, card_bitString, ← pow_mul]
  unfold tableDeficiency
  rw [hm, hcount, Finset.card_univ, Nat.cast_pow]
  have htwo : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hone : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  rw [htwo, hone, Real.logb_one, Real.logb_pow, Nat.cast_mul,
    show Real.logb 2 2 = 1 by norm_num [Real.logb], mul_one, add_zero, sub_self]

/-- Zero initial deficiency for the classical enumeration of all tables,
as required in E.3.4. -/
theorem initial_tableDeficiency :
    tableDeficiency (Finset.univ : Finset (I → BitString b)) (Finset.univ : Finset I) = 0 :=
  initial_tableDeficiency_of_decidableEq

/-- The two-sided deficiency is nonnegative for nonempty encoding supports. -/
theorem rectangleDeficiency_nonneg (A B : Finset (I → BitString b)) (F : Finset I)
    (hA : A.Nonempty) (hB : B.Nonempty) : 0 ≤ rectangleDeficiency A B F :=
  add_nonneg (tableDeficiency_nonneg A F hA) (tableDeficiency_nonneg B F hB)

/-- The surprisal of retaining a nonempty uniform sub-support. -/
def supportSurprisal (A B : Finset (I → BitString b)) : ℝ :=
  Real.logb 2 ((A.card : ℝ) / B.card)

omit [Fintype I] in
/-- The conditioning charge is the difference of the two log cardinalities. -/
private theorem supportSurprisal_eq (A B : Finset (I → BitString b)) (hA : A.Nonempty) (hB : B.Nonempty) :
    supportSurprisal A B = Real.logb 2 A.card - Real.logb 2 B.card := by
  exact Real.logb_div (by exact_mod_cast hA.card_pos.ne') (by exact_mod_cast hB.card_pos.ne')

/-- Conditioning can increase deficiency by at most the surprisal of
the event. The projection fiber counts in a sub-support only shrink. -/
theorem tableDeficiency_condition_le {A B : Finset (I → BitString b)} (hBA : B ⊆ A)
    (hB : B.Nonempty) (F : Finset I) :
    tableDeficiency B F ≤ tableDeficiency A F + supportSurprisal A B := by
  have hA := hB.mono hBA
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast maxFiberCount_pos B F hB : (0 : ℝ) < maxFiberCount B F)
    (by exact_mod_cast maxFiberCount_mono hBA F : (maxFiberCount B F : ℝ) ≤ maxFiberCount A F)
  rw [supportSurprisal_eq A B hA hB]
  unfold tableDeficiency
  linarith

/-- Forgetting newly queried coordinates does not increase the inactive
side's deficiency before conditioning on the answers. -/
theorem tableDeficiency_remove_le [DecidableEq I] (S : Finset (I → BitString b)) (hS : S.Nonempty)
    {F J : Finset I} (hJF : J ⊆ F) :
    tableDeficiency S (F \ J) ≤ tableDeficiency S F := by
  have hcard : (((F \ J).card : ℕ) : ℝ) + (J.card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hJF
  have hm : (0 : ℝ) < maxFiberCount S F := by exact_mod_cast maxFiberCount_pos S F hS
  have h := maxFiberCount_remove_le S F J
  rw [card_bitString, ← pow_mul] at h
  have hr : (maxFiberCount S (F \ J) : ℝ) ≤ (2 : ℝ) ^ (b * J.card) * maxFiberCount S F := by
    exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast maxFiberCount_pos S (F \ J) hS : (0 : ℝ) < maxFiberCount S (F \ J)) hr
  rw [Real.logb_mul (by positivity) hm.ne', Real.logb_pow,
    show Real.logb 2 2 = 1 by norm_num [Real.logb], mul_one, Nat.cast_mul] at hl
  unfold tableDeficiency
  nlinarith only [hl, congrArg (fun z : ℝ => (b : ℝ) * z) hcard]

/-- On the active side, the selected cell fixes all revealed values.
Their removal decreases deficiency by one block of bits per query,
up to the surprisal of retaining the cell. -/
theorem tableDeficiency_select_fixed_le [DecidableEq I] {A B : Finset (I → BitString b)}
    (hBA : B ⊆ A) (hB : B.Nonempty) {F J : Finset I} (hJF : J ⊆ F)
    (y : I → BitString b) (hfixed : ∀ x ∈ B, ∀ i ∈ J, x i = y i) :
    tableDeficiency B (F \ J) ≤ tableDeficiency A F + supportSurprisal A B - (b : ℝ) * J.card := by
  have hA := hB.mono hBA
  have hcard : (((F \ J).card : ℕ) : ℝ) + (J.card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hJF
  have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by exact_mod_cast maxFiberCount_pos B (F \ J) hB : (0 : ℝ) < maxFiberCount B (F \ J))
    (by exact_mod_cast maxFiberCount_remove_fixed_le hBA F J y hfixed :
      (maxFiberCount B (F \ J) : ℝ) ≤ maxFiberCount A F)
  rw [supportSurprisal_eq A B hA hB]
  unfold tableDeficiency
  nlinarith only [hl, congrArg (fun z : ℝ => (b : ℝ) * z) hcard]

end
end
end QuantumMachineLearning.Papers.MassiveData26
