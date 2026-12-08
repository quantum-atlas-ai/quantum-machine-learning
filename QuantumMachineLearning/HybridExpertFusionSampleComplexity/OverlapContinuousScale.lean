module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapAllocationDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Scaling and summation of the finite capacities used in the continuous bound

At level k the entropy of a pair of neighboring nets is bounded by
2(k+2) times the base entropy. The dyadic loss radii make the resulting
capacity sum independent of the number of levels.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- Increasing the entropy threshold inflates the saturated column by
at most the square root of the increase. -/
public theorem columnProfile_scale_le {s t m : ℝ} (hs : 1 ≤ s) (hm : 0 ≤ m) :
    columnProfile (s * t) m ≤ Real.sqrt s * columnProfile t m := by
  have hroot : 1 ≤ Real.sqrt s := by simpa using Real.sqrt_le_sqrt hs
  rw [columnProfile, columnProfile, show m * (s * t) = s * (m * t) by ring,
    Real.sqrt_mul (by linarith : 0 ≤ s), mul_min_of_nonneg _ _ (Real.sqrt_nonneg _)]
  exact min_le_min (by simpa using mul_le_mul_of_nonneg_right hroot hm) le_rfl

variable {J G : Type} [Fintype J] [Fintype G]
variable {p : FinDist J} {incident : J → G → Prop}

/-- The same inflation bound holds on any feasible regional allocation. -/
public theorem overlapAllocationValue_scale_le (w : SupportedAllocation p incident)
    (threshold : G → ℝ) {s : ℝ} (hs : 1 ≤ s) :
    overlapAllocationValue (fun g => s * threshold g) w ≤
      Real.sqrt s * overlapAllocationValue threshold w := by
  unfold overlapAllocationValue
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun g _ => columnProfile_scale_le hs ((allocatedBlockLaw w).nonneg g))

/-- A finite dyadic sum has a closed form that is uniformly bounded by three. -/
private theorem dyadic_sum_exact (levels : ℕ) :
    (∑ k ∈ Finset.range levels, ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1)) =
      3 - ((levels : ℝ) + 3) / (2 : ℝ) ^ levels := by
  induction levels with
  | zero => norm_num
  | succ levels ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    field_simp
    ring

/-- A multiscale sum of saturated overlap capacities stays within three
times the optimum at the base entropy, even if each level uses its own allocation. -/
public theorem dyadicOverlapCapacity_le (levels : ℕ) (threshold : G → ℝ)
    (w : SupportedAllocation p incident)
    (hw : ∀ u : SupportedAllocation p incident,
      overlapAllocationValue threshold u ≤ overlapAllocationValue threshold w)
    (u : ℕ → SupportedAllocation p incident) :
    (∑ k ∈ Finset.range levels,
      overlapAllocationValue (fun g => (2 * ((k : ℝ) + 2)) * threshold g) (u k) /
        (2 : ℝ) ^ (k + 1)) ≤ 3 * overlapAllocationValue threshold w := by
  have hval (v : SupportedAllocation p incident) : 0 ≤ overlapAllocationValue threshold v := by
    unfold overlapAllocationValue
    exact Finset.sum_nonneg (fun g _ => le_min ((allocatedBlockLaw v).nonneg g)
      (Real.sqrt_nonneg _))
  have hscaled (k : ℕ) :
      overlapAllocationValue (fun g => (2 * ((k : ℝ) + 2)) * threshold g) (u k) ≤
        ((k : ℝ) + 2) * overlapAllocationValue threshold w := by
    have hk : (0 : ℝ) ≤ k := by positivity
    have hroot : Real.sqrt (2 * ((k : ℝ) + 2)) ≤ (k : ℝ) + 2 :=
      (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_nonneg (k : ℝ)])
    calc
      _ ≤ Real.sqrt (2 * ((k : ℝ) + 2)) * overlapAllocationValue threshold (u k) :=
        overlapAllocationValue_scale_le (u k) threshold (by linarith)
      _ ≤ _ := mul_le_mul hroot (hw (u k)) (hval (u k)) (by positivity)
  calc
    _ ≤ ∑ k ∈ Finset.range levels, (((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1)) *
        overlapAllocationValue threshold w := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [div_mul_eq_mul_div] using
        div_le_div_of_nonneg_right (hscaled k) (show 0 ≤ (2 : ℝ) ^ (k + 1) by positivity)
    _ ≤ _ := by
      rw [← Finset.sum_mul, dyadic_sum_exact]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (hval w)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
