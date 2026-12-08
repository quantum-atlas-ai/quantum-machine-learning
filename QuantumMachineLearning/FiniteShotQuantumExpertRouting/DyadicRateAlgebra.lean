module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RateIngredients
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic algebra for the finite-shot rates

The schedule uses the terminal margin scale and a triangular charge at each
earlier stage. The error weights are summable and the shot weights are
bounded by the inverse-cube series for exponents strictly below two.

-/

open scoped BigOperators
open Filter

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- Every stage has a strictly positive dyadic margin threshold. -/
public theorem marginThreshold_pos (j : ℕ) : 0 < marginThreshold j := by
  unfold marginThreshold
  positivity

/-- The previous threshold is twice the next threshold. -/
public theorem marginThreshold_succ (j : ℕ) :
    marginThreshold j = 2 * marginThreshold (j + 1) := by
  unfold marginThreshold
  rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ (2 : ℝ) (j + 2)]
  field_simp

/-- The stage shot count times its squared threshold is the triangular multiplier. -/
public theorem stageShots_mul_threshold_sq (K j : ℕ) :
    (stageShots K j : ℝ) * marginThreshold j ^ 2 = (remainingWeight (K - j) : ℝ) := by
  unfold stageShots marginThreshold
  push_cast
  rw [show (4 : ℝ) ^ (j + 2) = ((2 : ℝ) ^ (j + 2)) ^ 2 by
    rw [← pow_mul, Nat.mul_comm (j + 2), pow_mul]
    norm_num]
  field_simp

/-- Every triangular multiplier is at least one. -/
public theorem stageWeight_one_le (K j : ℕ) : 1 ≤ (remainingWeight (K - j) : ℝ) := by
  exact_mod_cast remainingWeight_pos (K - j)

/-- The inverse-square threshold scale at a stage is no larger than its shot count. -/
public theorem normalizedMargin_sq_le (K j : ℕ) (g : ℝ) :
    (g / marginThreshold j) ^ 2 ≤ (stageShots K j : ℝ) * g ^ 2 := by
  have h : (stageShots K j : ℝ) * g ^ 2 =
      (remainingWeight (K - j) : ℝ) * (g / marginThreshold j) ^ 2 := by
    rw [← stageShots_mul_threshold_sq K j]
    field_simp [ne_of_gt (marginThreshold_pos j)]
  rw [h]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (stageWeight_one_le K j) (sq_nonneg _)

/-- The threshold at a stage is the terminal threshold times a dyadic factor. -/
public theorem marginThreshold_eq_terminal_mul (K j : ℕ) (hj : j ≤ K) :
    marginThreshold j = marginThreshold K * (2 : ℝ) ^ (K - j) := by
  unfold marginThreshold
  have hpow : (2 : ℝ) ^ (K + 2) = (2 : ℝ) ^ (j + 2) * (2 : ℝ) ^ (K - j) := by
    rw [← pow_add, show (j + 2) + (K - j) = K + 2 by omega]
  rw [hpow]
  field_simp

/-- Raising the dyadic threshold to a real exponent pulls out the terminal scale. -/
public theorem marginThreshold_rpow_eq_terminal_mul (K j : ℕ) (hj : j ≤ K) (s : ℝ) :
    marginThreshold j ^ s = marginThreshold K ^ s * ((2 : ℝ) ^ s) ^ (K - j) := by
  rw [marginThreshold_eq_terminal_mul K j hj,
    Real.mul_rpow (marginThreshold_pos K).le (by positivity)]
  congr 1
  rw [← Real.rpow_natCast (2 : ℝ) (K - j), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm ((K - j : ℕ) : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]

/-- The early crossing discount at a given distance from the terminal stage. -/
@[expose] public noncomputable def earlyDiscount (r : ℕ) : ℝ :=
  if r = 0 then 1 else Real.exp (-2 * (remainingWeight r : ℝ))

/-- Each early crossing has a discount in addition to the Gaussian margin tail. -/
public theorem stage_error_kernel_le (K j : ℕ) (g : ℝ) (hg : 0 ≤ g) :
    Real.exp (-2 * (stageShots K j : ℝ) * (g + if j < K then marginThreshold j else 0) ^ 2) ≤
      earlyDiscount (K - j) * Real.exp (-2 * (g / marginThreshold j) ^ 2) := by
  have hsq := normalizedMargin_sq_le K j g
  by_cases hlt : j < K
  · simp only [hlt, ite_true, earlyDiscount, Nat.sub_ne_zero_of_lt hlt, ite_false]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hsw := stageShots_mul_threshold_sq K j
    have hcross : g ^ 2 + marginThreshold j ^ 2 ≤ (g + marginThreshold j) ^ 2 := by
      nlinarith [mul_nonneg hg (marginThreshold_pos j).le]
    have hprod := mul_le_mul_of_nonneg_left hcross (Nat.cast_nonneg (α := ℝ) (stageShots K j))
    nlinarith
  · have he : K - j = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hlt)
    simp only [hlt, ite_false, add_zero, earlyDiscount, he, ite_true, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)

/-- The error weights after factoring out the terminal margin scale are summable. -/
public theorem summable_earlyDiscount_rpow (s : ℝ) :
    Summable (fun r : ℕ => earlyDiscount r * ((2 : ℝ) ^ s) ^ r) := by
  apply summable_of_ratio_norm_eventually_le (r := Real.exp (-1)) (by simp)
  obtain ⟨N, hN⟩ := exists_nat_ge (Real.log 2 * s + 1)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hn0 : n ≠ 0 := by omega
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have hpos (r : ℕ) : 0 ≤ earlyDiscount r * ((2 : ℝ) ^ s) ^ r := by
    unfold earlyDiscount
    split <;> positivity
  rw [Real.norm_of_nonneg (hpos _), Real.norm_of_nonneg (hpos _)]
  simp only [earlyDiscount, Nat.succ_ne_zero, hn0, ite_false]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [remainingWeight, Nat.cast_add, Nat.cast_succ]
  have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-- The finite discounted powers are controlled by a constant times the terminal power. -/
public theorem finite_error_power_le (K : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range (K + 1), earlyDiscount (K - j) * marginThreshold j ^ s) ≤
      marginThreshold K ^ s * ∑' r : ℕ, earlyDiscount r * ((2 : ℝ) ^ s) ^ r := by
  have he :
      (∑ j ∈ Finset.range (K + 1), earlyDiscount (K - j) * marginThreshold j ^ s) =
        marginThreshold K ^ s * ∑ r ∈ Finset.range (K + 1), earlyDiscount r * ((2 : ℝ) ^ s) ^ r := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun r : ℕ =>
      marginThreshold K ^ s * (earlyDiscount r * ((2 : ℝ) ^ s) ^ r))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [marginThreshold_rpow_eq_terminal_mul K j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [show K + 1 - 1 - j = K - j by omega]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (marginThreshold_pos K).le _)
  exact (summable_earlyDiscount_rpow s).sum_le_tsum _ (by
    intro j _
    unfold earlyDiscount
    split <;> positivity)

/-- The cumulative shot schedule summed against the power reach profile has the
inverse-cube coefficient for every margin exponent below two. -/
public theorem finite_shot_power_le (K : ℕ) (s : ℝ) (hs : s < 2) :
    (∑ j ∈ Finset.range (K + 1), (stageShots K j : ℝ) * marginThreshold j ^ s) ≤
      marginThreshold K ^ (s - 2) * (1 / (1 - (2 : ℝ) ^ (s - 2)) ^ 3) := by
  have he :
      (∑ j ∈ Finset.range (K + 1), (stageShots K j : ℝ) * marginThreshold j ^ s) =
        marginThreshold K ^ (s - 2) *
          ∑ r ∈ Finset.range (K + 1), (remainingWeight r : ℝ) * ((2 : ℝ) ^ (s - 2)) ^ r := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun r : ℕ =>
      marginThreshold K ^ (s - 2) * ((remainingWeight r : ℝ) * ((2 : ℝ) ^ (s - 2)) ^ r))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show K + 1 - 1 - j = K - j by omega]
    calc
      _ = ((stageShots K j : ℝ) * marginThreshold j ^ 2) *
          marginThreshold j ^ (s - 2) := by
        rw [Real.rpow_sub (marginThreshold_pos j), Real.rpow_two]
        field_simp [ne_of_gt (marginThreshold_pos j)]
      _ = _ := by
        rw [stageShots_mul_threshold_sq, marginThreshold_rpow_eq_terminal_mul K j
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
        ring
  rw [he]
  have hratio : (2 : ℝ) ^ (s - 2) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_left (sum_remainingWeight_mul_pow_le K (by positivity) hratio)
    (Real.rpow_nonneg (marginThreshold_pos K).le _)

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
