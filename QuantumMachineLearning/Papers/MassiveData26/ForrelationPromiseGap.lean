module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPositive
public import QuantumMachineLearning.Papers.MassiveData26.Model
public import Qatlib.Papers.KForrelation20.MainResults.UniformInputMoment
import Mathlib.Tactic.Linarith

/-!
# From promise correctness to the difference of acceptance probabilities

The two source distributions of arXiv:2008.07003v3, Figure 1, have
explicit lower bounds on the masses assigned to their respective
promise regions. These bounds give the acceptance gap in (5.31).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open scoped Matrix

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (forrK theorem3_1_p0_uniform)

noncomputable section
@[expose] public section

/-- The uniform input law gives the negative-promise mass of Theorem 3.1. -/
theorem forrelation_uniform_negative_mass {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) :
    1 - 4 / (δ ^ 2 * (N : ℝ)) ≤
      ∑ z : Fin k → Fin N → Bool,
        if |forrK k H z| ≤ δ / 2 then (uniformLaw (Fin k → Fin N → Bool)).prob z else 0 := by
  rw [← Finset.sum_filter]
  simpa only [uniformLaw, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv] using
    theorem3_1_p0_uniform hN hk H hflat hδ

/-- Equation (5.31) before choosing the size and the amplification error.
The function can be the acceptance probability of any randomized query tree. -/
theorem forrelation_promise_acceptance_gap {N k : ℕ} (hN : 1 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) (ε : ℝ) (hε : 0 ≤ ε)
    (f : (Fin (k + 1) → Fin N → Bool) → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hzero : ∀ z, |forrK (k + 1) H z| ≤ ((32 : ℝ) ^ (k + 1))⁻¹ / 2 → f z ≤ ε)
    (hone : ∀ z, ((32 : ℝ) ^ (k + 1))⁻¹ ≤ forrK (k + 1) H z → 1 - ε ≤ f z) :
    let δ := ((32 : ℝ) ^ (k + 1))⁻¹
    6 * δ - 4 / (δ ^ 2 * (N : ℝ)) - 2 * ε ≤
      (forrelationGaussianPositive H k).expect f -
        (uniformLaw (Fin (k + 1) → Fin N → Bool)).expect f := by
  let δ := ((32 : ℝ) ^ (k + 1))⁻¹
  let p := forrelationGaussianPositive H k
  let u := uniformLaw (Fin (k + 1) → Fin N → Bool)
  let isOne := fun z => δ ≤ forrK (k + 1) H z
  let isZero := fun z => |forrK (k + 1) H z| ≤ δ / 2
  have hpos : 6 * δ ≤ ∑ z, if isOne z then p.prob z else 0 :=
    forrelation_gaussian_positive_high_mass hN H horth hflat
  have hneg : 1 - 4 / (δ ^ 2 * (N : ℝ)) ≤ ∑ z, if isZero z then u.prob z else 0 :=
    forrelation_uniform_negative_mass (by omega) (Nat.succ_pos _) H hflat (by positivity)
  have hp : (∑ z, if isOne z then p.prob z else 0) - ε ≤ p.expect f := by
    unfold FinDist.expect
    calc
      _ = ∑ z, ((if isOne z then p.prob z else 0) - p.prob z * ε) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hz : isOne z
        · rw [ite_eq_left hz]
          simpa only [mul_sub, mul_one] using mul_le_mul_of_nonneg_left (hone z hz) (p.nonneg z)
        · rw [ite_eq_right hz, zero_sub]
          exact (neg_nonpos.mpr (mul_nonneg (p.nonneg z) hε)).trans (mul_nonneg (p.nonneg z) (hf z).1)
  have hu : u.expect f ≤ 1 + ε - ∑ z, if isZero z then u.prob z else 0 := by
    unfold FinDist.expect
    calc
      _ ≤ ∑ z, (u.prob z * (1 + ε) - if isZero z then u.prob z else 0) := by
        apply Finset.sum_le_sum
        intro z _
        by_cases hz : isZero z
        · rw [ite_eq_left hz, mul_add, mul_one]
          have h := mul_le_mul_of_nonneg_left (hzero z hz) (u.nonneg z)
          linarith only [h]
        · rw [ite_eq_right hz, sub_zero]
          exact mul_le_mul_of_nonneg_left ((hf z).2.trans (by linarith)) (u.nonneg z)
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, u.sum_one, one_mul]
  change 6 * δ - 4 / (δ ^ 2 * (N : ℝ)) - 2 * ε ≤ p.expect f - u.expect f
  linarith only [hpos, hneg, hp, hu]

end
end
end QuantumMachineLearning.Papers.MassiveData26
