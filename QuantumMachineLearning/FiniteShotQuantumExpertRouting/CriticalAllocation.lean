module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal clipped allocation for finite critical routing

The objective is a weighted sum of negative exponentials. The log multiplier
chooses a common marginal return, with the coordinate bounds enforced by clipping.

-/

open scoped BigOperators

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- An exposure chosen using a common log multiplier `x`. -/
@[expose] public noncomputable def clippedExposure (w A x : ℝ) : ℝ :=
  min A (max 0 (Real.log w - x))

/-- The exponential risk objective of the finite allocation. -/
@[expose] public noncomputable def exposureRisk {J : Type} [Fintype J] (w z : J → ℝ) : ℝ :=
  ∑ j, w j * Real.exp (-z j)

private theorem clippedExposure_bounds (w A x : ℝ) (hA : 0 ≤ A) :
    0 ≤ clippedExposure w A x ∧ clippedExposure w A x ≤ A :=
  ⟨le_min hA (le_max_left _ _), min_le_left _ _⟩

private theorem coordinate_tangent (w : ℝ) (hw : 0 ≤ w) (y z : ℝ) :
    w * Real.exp (-z) + w * Real.exp (-z) * (z - y) ≤ w * Real.exp (-y) := by
  calc
    _ = (w * Real.exp (-z)) * (z - y + 1) := by ring
    _ ≤ (w * Real.exp (-z)) * Real.exp (z - y) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (mul_nonneg hw (Real.exp_pos _).le)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show -z + (z - y) = -y by ring]

private theorem clippedExposure_coordinate (w A x y : ℝ) (hw : 0 < w)
    (hA : 0 ≤ A) (hy₀ : 0 ≤ y) (hyA : y ≤ A) :
    w * Real.exp (-clippedExposure w A x) + Real.exp x * (clippedExposure w A x - y) ≤
      w * Real.exp (-y) := by
  suffices h :
      Real.exp x * (clippedExposure w A x - y) ≤
        w * Real.exp (-clippedExposure w A x) * (clippedExposure w A x - y) by
    exact (add_le_add le_rfl h).trans (coordinate_tangent w hw.le y _)
  have hexp (z : ℝ) : w * Real.exp (-z) = Real.exp (Real.log w - z) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hw]
  unfold clippedExposure
  by_cases hlo : Real.log w - x ≤ 0
  · rw [max_eq_left hlo, min_eq_right hA, hexp]
    exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr (by linarith))
      (sub_nonpos.mpr hy₀)
  rw [max_eq_right (le_of_not_ge hlo)]
  by_cases hhi : A ≤ Real.log w - x
  · rw [min_eq_left hhi, hexp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (sub_nonneg.mpr hyA)
  rw [min_eq_right (le_of_not_ge hhi), hexp, show Real.log w - (Real.log w - x) = x by ring]

/-- A common multiplier minimizes risk among allocations with no larger total exposure. -/
public theorem clippedExposure_optimal {J : Type} [Fintype J] (w A y : J → ℝ) (x : ℝ)
    (hw : ∀ j, 0 < w j) (hA : ∀ j, 0 ≤ A j) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ A j)
    (hcost : (∑ j, y j) ≤ ∑ j, clippedExposure (w j) (A j) x) :
    exposureRisk w (fun j => clippedExposure (w j) (A j) x) ≤ exposureRisk w y := by
  classical
  have h := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    clippedExposure_coordinate (w j) (A j) x (y j) (hw j) (hA j) (hy j).1 (hy j).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  exact (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos x).le (sub_nonneg.mpr hcost))).trans h

/-- Every feasible total exposure is attained by a common log multiplier. -/
public theorem exists_clippedExposure_sum {J : Type} [Fintype J] (w A : J → ℝ) {U : ℝ}
    (hA : ∀ j, 0 ≤ A j) (hU : 0 ≤ U) (hU' : U ≤ ∑ j, A j) :
    ∃ x : ℝ, (∑ j, clippedExposure (w j) (A j) x) = U := by
  classical
  let H := ∑ j, (|Real.log (w j)| + A j)
  have hH₀ : 0 ≤ H := Finset.sum_nonneg fun j _ => add_nonneg (abs_nonneg _) (hA j)
  have hH (j : J) : |Real.log (w j)| + A j ≤ H :=
    Finset.single_le_sum (f := fun i => |Real.log (w i)| + A i)
      (fun i _ => add_nonneg (abs_nonneg _) (hA i)) (Finset.mem_univ j)
  let S (x : ℝ) := ∑ j, clippedExposure (w j) (A j) x
  have htop : S H = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hlog := le_abs_self (Real.log (w j))
    have hclip : Real.log (w j) - H ≤ 0 := by linarith [hH j, hA j]
    rw [clippedExposure, max_eq_left hclip, min_eq_right (hA j)]
  have hbottom : S (-H) = ∑ j, A j := by
    apply Finset.sum_congr rfl
    intro j _
    have hlog := neg_abs_le (Real.log (w j))
    have hclip : A j ≤ Real.log (w j) - (-H) := by linarith [hH j]
    rw [clippedExposure, min_eq_left (hclip.trans (le_max_right _ _))]
  have hc : Continuous S := by
    unfold S clippedExposure
    exact continuous_finsetSum _ fun _ _ =>
      continuous_const.min (continuous_const.max (continuous_const.sub continuous_id))
  have hU'' : U ∈ Set.Icc (S H) (S (-H)) := by simpa [htop, hbottom] using And.intro hU hU'
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc' (by linarith : -H ≤ H) hc.continuousOn hU''
  exact ⟨x, hx⟩

/-- The finite capped frontier is attained by clipped logarithmic exposures. -/
public theorem exists_clippedExposure_optimal {J : Type} [Fintype J] (w A : J → ℝ) {U : ℝ}
    (hw : ∀ j, 0 < w j) (hA : ∀ j, 0 ≤ A j) (hU : 0 ≤ U) :
    ∃ x : ℝ, (∀ j, 0 ≤ clippedExposure (w j) (A j) x ∧ clippedExposure (w j) (A j) x ≤ A j) ∧
      (∑ j, clippedExposure (w j) (A j) x) = min U (∑ j, A j) ∧
      ∀ y : J → ℝ, (∀ j, 0 ≤ y j ∧ y j ≤ A j) → (∑ j, y j) ≤ U →
        exposureRisk w (fun j => clippedExposure (w j) (A j) x) ≤ exposureRisk w y := by
  obtain ⟨x, hx⟩ := exists_clippedExposure_sum w A hA
    (le_min hU (Finset.sum_nonneg fun j _ => hA j)) (min_le_right _ _)
  refine ⟨x, fun j => clippedExposure_bounds (w j) (A j) x (hA j), hx, ?_⟩
  intro y hy hyU
  apply clippedExposure_optimal w A y x hw hA hy
  exact hx.symm ▸ le_min hyU (Finset.sum_le_sum fun j _ => (hy j).2)

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
