module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!

# Density-restoring partitions

Lemma E.20 of arXiv:2604.07639v2 is stated here in the equivalent
probability-mass form. Each part consists of a single fiber inside the
remaining support. After the fixed coordinates have been removed,
every fiber of the conditional law has the required mass bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {I C : Type*}

/-- The unnormalized mass of a finite part of a distribution. -/
def supportMass (weight : (I → C) → ℝ) (S : Finset (I → C)) : ℝ :=
  ∑ x ∈ S, weight x

/-- The part of the remaining support with prescribed values on fixed coordinates. -/
def densityFiber (S : Finset (I → C)) (fixed : Finset I) (value : I → C) : Finset (I → C) :=
  S.filter fun x => ∀ i ∈ fixed, x i = value i

@[simp] theorem mem_densityFiber {S : Finset (I → C)} {fixed : Finset I}
    {value x : I → C} :
    x ∈ densityFiber S fixed value ↔ x ∈ S ∧ ∀ i ∈ fixed, x i = value i :=
  Finset.mem_filter

/-- A part of the partition fixes its designated coordinates and leaves every
disjoint restriction dense. The lower mass bound is relative to the suffix
support, yielding the suffix penalty in Equation (434). -/
structure RestoredDensityPart (weight : (I → C) → ℝ) (rate : ℝ) (S : Finset (I → C)) where
  fixed : Finset I
  value : I → C
  nonempty : (densityFiber S fixed value).Nonempty
  mass_lower : rate ^ fixed.card * supportMass weight S ≤
    supportMass weight (densityFiber S fixed value)
  dense : ∀ (J : Finset I) (y : I → C), Disjoint fixed J →
    supportMass weight (densityFiber (densityFiber S fixed value) J y) ≤
      rate ^ J.card * supportMass weight (densityFiber S fixed value)

/-- The unassigned support after removing a density-restored part. -/
def densityRemainder (S B : Finset (I → C)) : Finset (I → C) :=
  S.filter fun x => x ∉ B

@[simp] theorem mem_densityRemainder {S B : Finset (I → C)} {x : I → C} :
    x ∈ densityRemainder S B ↔ x ∈ S ∧ x ∉ B :=
  Finset.mem_filter

/-- An ordered partition that repeatedly removes one density-restored part.
Each constructor carries the actual remaining support for its bound. -/
inductive DensityRestoringPartition (weight : (I → C) → ℝ) (rate : ℝ) :
    Finset (I → C) → Type _
  | nil : DensityRestoringPartition weight rate ∅
  | cons {S : Finset (I → C)} (part : RestoredDensityPart weight rate S)
      (tail : DensityRestoringPartition weight rate (densityRemainder S (densityFiber S part.fixed part.value))) :
        DensityRestoringPartition weight rate S

private theorem densityFiber_union [DecidableEq I] {S : Finset (I → C)} {A B : Finset I}
    (x y : I → C) (hAB : Disjoint A B) :
    densityFiber S (A ∪ B) (fun i => if i ∈ A then x i else y i) =
      densityFiber (densityFiber S A x) B y := by
  ext z
  simp only [densityFiber, Finset.mem_filter]
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨⟨hz, ?_⟩, ?_⟩
    · intro i hi
      simpa only [ite_eq_left hi] using h i (Finset.mem_union_left _ hi)
    · intro i hi
      have hnot : i ∉ A := fun ha => Finset.disjoint_left.mp hAB ha hi
      simpa only [ite_eq_right hnot] using h i (Finset.mem_union_right _ hi)
  · rintro ⟨⟨hz, ha⟩, hb⟩
    refine ⟨hz, fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with hia | hib
    · simpa only [ite_eq_left hia] using ha i hia
    · have hnot : i ∉ A := fun hia => Finset.disjoint_left.mp hAB hia hib
      simpa only [ite_eq_right hnot] using hb i hib

/-- Choose a maximum-size heavy fiber of the remaining support. Failing
density on a disjoint set would produce a larger heavy fiber by union. -/
theorem exists_restoredDensityPart [Fintype I] [Fintype C]
    (weight : (I → C) → ℝ) (rate : ℝ) (hr : 0 < rate) (S : Finset (I → C))
    (hS : S.Nonempty) (hweight : ∀ x ∈ S, 0 < weight x) :
    Nonempty (RestoredDensityPart weight rate S) := by
  classical
  let heavy (q : Finset I × (I → C)) : Prop :=
    rate ^ q.1.card * supportMass weight S ≤ supportMass weight (densityFiber S q.1 q.2)
  let choices := Finset.univ.filter heavy
  obtain ⟨s₀, hs₀⟩ := hS
  have hchoices : choices.Nonempty := by
    refine ⟨(∅, s₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [heavy, densityFiber]
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image choices (fun p => p.1.card) hchoices
  have hmass : 0 < supportMass weight S := by
    exact Finset.sum_pos (fun x hx => hweight x hx) ⟨s₀, hs₀⟩
  have hqmass := (Finset.mem_filter.mp hq).2
  let B := densityFiber S q.1 q.2
  have hm : 0 < supportMass weight B := (mul_pos (pow_pos hr _) hmass).trans_le hqmass
  have hB : B.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro hz
    simp [hz, supportMass] at hm
  refine ⟨⟨q.1, q.2, hB, hqmass, ?_⟩⟩
  intro J y hJ
  by_cases hz : J = ∅
  · simp [hz, densityFiber]
  by_contra! hbad
  let z : I → C := fun i => if i ∈ q.1 then q.2 i else y i
  have hjoin := densityFiber_union (S := S) q.2 y hJ
  have hheavier : heavy (q.1 ∪ J, z) := by
    change rate ^ (q.1 ∪ J).card * supportMass weight S ≤
      supportMass weight (densityFiber S (q.1 ∪ J) z)
    rw [Finset.card_union_of_disjoint hJ, pow_add, hjoin]
    calc
      _ = rate ^ J.card * (rate ^ q.1.card * supportMass weight S) := by ring
      _ ≤ rate ^ J.card * supportMass weight B :=
        mul_le_mul_of_nonneg_left hqmass (pow_nonneg hr.le _)
      _ ≤ _ := hbad.le
  have hcount := hmax (q.1 ∪ J, z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hheavier⟩)
  change (q.1 ∪ J).card ≤ q.1.card at hcount
  rw [Finset.card_union_of_disjoint hJ] at hcount
  have hc := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  omega

/-- Every finite positive support admits the ordered density-restoring
partition in Lemma E.20. -/
theorem exists_densityRestoringPartition [Fintype I] [Fintype C]
    (weight : (I → C) → ℝ) (rate : ℝ) (hr : 0 < rate) (S : Finset (I → C))
    (hweight : ∀ x ∈ S, 0 < weight x) :
    Nonempty (DensityRestoringPartition weight rate S) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hS : S.Nonempty
  · obtain ⟨part⟩ := exists_restoredDensityPart weight rate hr S hS hweight
    have hss : densityRemainder S (densityFiber S part.fixed part.value) ⊂ S := by
      obtain ⟨a, ha⟩ := part.nonempty
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun _ hx => (mem_densityRemainder.mp hx).1, ?_⟩
      intro he
      have hm : a ∈ densityRemainder S (densityFiber S part.fixed part.value) :=
        he.symm ▸ (mem_densityFiber.mp ha).1
      exact (mem_densityRemainder.mp hm).2 ha
    obtain ⟨tail⟩ := ih _ hss (fun x hx => hweight x (mem_densityRemainder.mp hx).1)
    exact ⟨.cons part tail⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    exact he.symm ▸ ⟨.nil⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
