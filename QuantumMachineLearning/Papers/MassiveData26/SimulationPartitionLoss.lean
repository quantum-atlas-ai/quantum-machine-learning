module

public import QuantumMachineLearning.Papers.MassiveData26.DensityRestoringPartition
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!

# The suffix mass in a density-restoring partition

The factor used in Equation (464) of arXiv:2604.07639v2 is the inverse
square root of the mass of the remaining suffix. Its expectation
telescopes over the actual ordered parts of the partition.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

/-- For each cell, divide its mass by the square root of the total mass
of that cell and the following cells. Zero-mass cells contribute zero. -/
def suffixHalfMoment : List ℝ → ℝ
  | [] => 0
  | a :: tail => a / Real.sqrt (a + tail.sum) + suffixHalfMoment tail

/-- The one-cell contribution is bounded by the difference of successive
square roots of suffix masses. -/
private theorem suffix_term_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / Real.sqrt (a + b) ≤ 2 * (Real.sqrt (a + b) - Real.sqrt b) := by
  by_cases hz : a + b = 0
  · have h0 : a = 0 := by linarith
    have h1 : b = 0 := by linarith
    simp [h0, h1]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (fun h => hz h.symm)
    apply (div_le_iff₀ (Real.sqrt_pos.2 hpos)).2
    nlinarith only [Real.sq_sqrt hpos.le, Real.sq_sqrt hb,
      sq_nonneg (Real.sqrt (a + b) - Real.sqrt b)]

/-- Equation (464) telescopes even when some of the finite cell weights
are zero. -/
theorem suffixHalfMoment_le (a : List ℝ) (ha : ∀ x ∈ a, 0 ≤ x) :
    suffixHalfMoment a ≤ 2 * Real.sqrt a.sum := by
  induction a with
  | nil => simp [suffixHalfMoment]
  | cons x xs ih =>
    have hx : 0 ≤ x := ha x (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => ha y (List.mem_cons_of_mem _ hy)
    have hb : 0 ≤ xs.sum := List.sum_nonneg hxs
    simp only [suffixHalfMoment, List.sum_cons]
    linarith [suffix_term_le x xs.sum hx hb, ih hxs]

namespace DensityRestoringPartition

variable {I C : Type*} {w : (I → C) → ℝ} {rate : ℝ} {S : Finset (I → C)}

/-- The cell masses in the actual removal order of density restoration. -/
def cellWeights : {S : Finset (I → C)} → DensityRestoringPartition w rate S → List ℝ
  | _, .nil => []
  | S, .cons part tail => supportMass w (densityFiber S part.fixed part.value) :: tail.cellWeights

/-- The ordered cell weights sum to the total weight of the original
support. -/
theorem cellWeights_sum (P : DensityRestoringPartition w rate S) :
    P.cellWeights.sum = supportMass w S := by
  classical
  induction P with
  | nil => simp [cellWeights, supportMass]
  | @cons S part tail ih =>
    let cell := densityFiber S part.fixed part.value
    have hcell : S.filter (fun x => x ∈ cell) = cell := by
      ext x
      refine ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => ?_⟩
      exact Finset.mem_filter.mpr ⟨(mem_densityFiber.mp hx).1, hx⟩
    have h := Finset.sum_filter_add_sum_filter_not S (fun x => x ∈ cell) w
    rw [hcell] at h
    rw [cellWeights, List.sum_cons, ih]
    exact h

/-- For a nonnegative input weight, each ordered cell has nonnegative mass. -/
theorem cellWeights_nonneg (P : DensityRestoringPartition w rate S) (hn : ∀ x, 0 ≤ w x) :
    ∀ x ∈ P.cellWeights, 0 ≤ x := by
  induction P with
  | nil => simp [cellWeights]
  | cons part tail ih =>
    intro x hx
    simp only [cellWeights, List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact Finset.sum_nonneg (fun y _ => hn y)
    · exact ih x ht

/-- On a normalized density-restoring partition, the conditional
inverse-square-root moment is at most two. -/
theorem suffix_moment_le_two (P : DensityRestoringPartition w rate S)
    (hn : ∀ x, 0 ≤ w x) (hs : supportMass w S = 1) :
    suffixHalfMoment P.cellWeights ≤ 2 := by
  have h := suffixHalfMoment_le P.cellWeights (P.cellWeights_nonneg hn)
  simpa only [cellWeights_sum, hs, Real.sqrt_one, mul_one] using h

end DensityRestoringPartition
end
end
end QuantumMachineLearning.Papers.MassiveData26
