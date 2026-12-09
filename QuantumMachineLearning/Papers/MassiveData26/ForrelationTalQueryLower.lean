module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationDecisionTreeTalUniform
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-!
# A finite numerical depth obstruction for Walsh Forrelation

Every retained Fourier layer contributes a power of one depth-dependent
ratio. The log exponent uses the largest retained degree so that it
bounds all terms in the interpolation sum.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped Classical

noncomputable section
@[expose] public section

/-- The numerical ratio controlling all degrees of the Walsh interpolation sum.
Here k is one less than the number of Walsh blocks. -/
def forrelationTalDepthRatio (N k d : ℕ) : ℝ :=
  let H := Real.sqrt (4 + Real.log (((k + 1) * N : ℕ) : ℝ))
  let C := ((Real.sqrt (N : ℝ))⁻¹) ^ ((k : ℝ) / (k + 1))
  (360 * (4 * ((k : ℝ) + 1)) ^ (8 : ℕ) * Real.sqrt (d : ℝ) * C) *
    H ^ (1 - 1 / (((k + 1) * k : ℕ) : ℝ))

private theorem tal_dimension_level_factor (N k l : ℕ) :
    forrelationFourierLevelFactor N k l =
      ((((Real.sqrt (N : ℝ))⁻¹) ^ ((k : ℝ) / (k + 1))) *
        (4 * ((k : ℝ) + 1)) ^ (8 : ℕ) * 2) ^ l := by
  unfold forrelationFourierLevelFactor forrelationGaussianDimensionFactor
  rw [mul_comm (l : ℝ), Real.rpow_mul_natCast (by positivity)]
  simp only [pow_mul, mul_pow]

private theorem tal_log_power_le {H : ℝ} (hH : 1 ≤ H) {D l : ℕ} (hl : 0 < l) (hld : l ≤ D) :
    H ^ (l - 1 : ℕ) ≤ (H ^ (1 - 1 / (D : ℝ))) ^ l := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast hl.trans_le hld
  have hf : (l : ℝ) / D ≤ 1 := (div_le_one hD).mpr (by exact_mod_cast hld)
  have he : ((l - 1 : ℕ) : ℝ) ≤ (1 - 1 / (D : ℝ)) * (l : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ l from hl), Nat.cast_one, sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    linarith only [hf]
  rw [← Real.rpow_natCast H, ← Real.rpow_mul_natCast (zero_le_one.trans hH)]
  exact Real.rpow_le_rpow_of_exponent_le hH he

private theorem tal_geom_sum_le (s : ℕ) : (∑ i ∈ Finset.range s, (1 / 128 : ℝ) ^ i) ≤ 2 := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left ih (by norm_num : 0 ≤ (1 / 128 : ℝ))
    linarith only [h]

private theorem tal_geom_interval_le (a b : ℕ) :
    (∑ l ∈ Finset.Icc a b, 2 * (1 / 128 : ℝ) ^ l) ≤ 4 * (1 / 128 : ℝ) ^ a := by
  rw [← show Finset.Ico a (b + 1) = Finset.Icc a b from Finset.Ico_succ_right_eq_Icc a b,
    Finset.sum_Ico_eq_sum_range]
  have he (i : ℕ) : 2 * (1 / 128 : ℝ) ^ (a + i) = (2 * (1 / 128 : ℝ) ^ a) * (1 / 128 : ℝ) ^ i := by
    rw [pow_add, mul_assoc]
  simp_rw [he, ← Finset.mul_sum]
  calc
    _ ≤ (2 * (1 / 128 : ℝ) ^ a) * 2 := mul_le_mul_of_nonneg_left
      (tal_geom_sum_le (b + 1 - a)) (by positivity)
    _ = _ := by ring

/-- An amplified Walsh solver must exceed the indicated depth ratio.
The size condition compares the finite uniform false-positive term to the promise gap. -/
theorem forrelation_walsh_tree_tal_depth_ratio_gt {n k r d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (ε : ℝ) (hε : 0 ≤ ε)
    (hε' : ε ≤ ((32 : ℝ) ^ (k + 1))⁻¹)
    (hsize : 4 / ((((32 : ℝ) ^ (k + 1))⁻¹) ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤ ((32 : ℝ) ^ (k + 1))⁻¹)
    (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r d)
    (hsolve : ∀ x ∈ forrelationOraclePromise n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹,
      1 - ε ≤ A.correctProb (forrelationOracleLabel n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹) x) :
    1 / 128 < forrelationTalDepthRatio (2 ^ n) k d := by
  let N := (2 : ℕ) ^ n
  let D := (k + 1) * k
  let H := Real.sqrt (4 + Real.log (((k + 1) * N : ℕ) : ℝ))
  let δ := ((32 : ℝ) ^ (k + 1))⁻¹
  let C := ((Real.sqrt (N : ℝ))⁻¹) ^ ((k : ℝ) / (k + 1))
  let X := 360 * (4 * ((k : ℝ) + 1)) ^ (8 : ℕ) * Real.sqrt (d : ℝ) * C
  let R := forrelationTalDepthRatio N k d
  have hm : 0 < (k + 1) * N := by unfold N; positivity
  have hlog : 0 ≤ Real.log (((k + 1) * N : ℕ) : ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ (k + 1) * N from hm))
  have hH : 1 ≤ H := by
    unfold H
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ 4 + Real.log (((k + 1) * N : ℕ) : ℝ) by linarith only [hlog])
  have hR₀ : 0 ≤ R := by unfold R forrelationTalDepthRatio; positivity
  by_contra! hR
  have hs := forrelation_walsh_tree_promise_tal_log_bound hn hk ε hε A hsolve
  dsimp only at hs
  change 6 * δ - 4 / (δ ^ 2 * (N : ℝ)) - 2 * ε ≤
    ∑ l ∈ Finset.Icc (k + 1) D, forrelationFourierLevelFactor N k l *
      ((180 * Real.sqrt (d : ℝ)) ^ l * (2 * H ^ (l - 1))) at hs
  change R ≤ 1 / 128 at hR
  have hterm (l : ℕ) (hl : l ∈ Finset.Icc (k + 1) D) :
      forrelationFourierLevelFactor N k l * ((180 * Real.sqrt (d : ℝ)) ^ l * (2 * H ^ (l - 1))) ≤
        2 * (1 / 128 : ℝ) ^ l := by
    have hl' : 0 < l := (Nat.succ_pos k).trans_le (Finset.mem_Icc.mp hl).1
    have he : forrelationFourierLevelFactor N k l *
        ((180 * Real.sqrt (d : ℝ)) ^ l * (2 * H ^ (l - 1))) = 2 * X ^ l * H ^ (l - 1) := by
      rw [tal_dimension_level_factor, ← mul_assoc, ← mul_pow]
      have hb : C * (4 * ((k : ℝ) + 1)) ^ (8 : ℕ) * 2 * (180 * Real.sqrt (d : ℝ)) = X := by
        unfold X
        ring
      rw [show (((Real.sqrt (N : ℝ))⁻¹) ^ ((k : ℝ) / (k + 1))) = C from rfl, hb]
      ring
    rw [he]
    calc
      _ ≤ 2 * X ^ l * (H ^ (1 - 1 / (D : ℝ))) ^ l :=
        mul_le_mul_of_nonneg_left (tal_log_power_le hH hl' (Finset.mem_Icc.mp hl).2) (by positivity)
      _ = 2 * R ^ l := by
        change 2 * X ^ l * (H ^ (1 - 1 / (D : ℝ))) ^ l =
          2 * (X * H ^ (1 - 1 / (D : ℝ))) ^ l
        exact (mul_assoc _ _ _).trans (congrArg (fun x : ℝ => 2 * x) (mul_pow X _ l).symm)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀ hR _) (by norm_num)
  have hu := (hs.trans (Finset.sum_le_sum hterm)).trans (tal_geom_interval_le (k + 1) D)
  have hd : 0 < δ := by unfold δ; positivity
  have hpow : 4 * (1 / 128 : ℝ) ^ (k + 1) ≤ δ := by
    unfold δ
    rw [← inv_pow]
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 128 : ℝ))
      (by norm_num : (1 / 128 : ℝ) ≤ (32 : ℝ)⁻¹) k
    rw [pow_succ (1 / 128 : ℝ), pow_succ]
    nlinarith only [h, pow_nonneg (by norm_num : 0 ≤ (1 / 128 : ℝ)) k]
  change ε ≤ δ at hε'
  change 4 / (δ ^ 2 * (N : ℝ)) ≤ δ at hsize
  linarith only [hu.trans hpow, hε', hsize, hd]

/-- The ratio inequality gives a lower bound on the actual query depth. -/
theorem forrelation_walsh_tree_tal_depth_gt {n k r d : ℕ}
    (hn : 0 < n) (hk : 0 < k) (ε : ℝ) (hε : 0 ≤ ε)
    (hε' : ε ≤ ((32 : ℝ) ^ (k + 1))⁻¹)
    (hsize : 4 / ((((32 : ℝ) ^ (k + 1))⁻¹) ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤ ((32 : ℝ) ^ (k + 1))⁻¹)
    (A : RandDecisionTree (Fin ((k + 1) * 2 ^ n)) r d)
    (hsolve : ∀ x ∈ forrelationOraclePromise n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹,
      1 - ε ≤ A.correctProb (forrelationOracleLabel n (k + 1) ((32 : ℝ) ^ (k + 1))⁻¹) x) :
    ((1 / 128 : ℝ) / forrelationTalDepthRatio (2 ^ n) k 1) ^ 2 < (d : ℝ) := by
  let N := (2 : ℕ) ^ n
  let a := forrelationTalDepthRatio N k 1
  have hN : 0 < N := by unfold N; positivity
  have hm : 0 < (k + 1) * N := by positivity
  have hlog : 0 ≤ Real.log (((k + 1) * N : ℕ) : ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ (k + 1) * N from hm))
  have ha : 0 < a := by unfold a forrelationTalDepthRatio; positivity
  have hfactor : forrelationTalDepthRatio N k d = Real.sqrt (d : ℝ) * a := by
    unfold a forrelationTalDepthRatio
    simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    ring
  have h := forrelation_walsh_tree_tal_depth_ratio_gt hn hk ε hε hε' hsize A hsolve
  change 1 / 128 < forrelationTalDepthRatio N k d at h
  rw [hfactor] at h
  have hs : (1 / 128 : ℝ) / a < Real.sqrt (d : ℝ) := (div_lt_iff₀ ha).mpr h
  have hb : 0 < (1 / 128 : ℝ) / a := by positivity
  change ((1 / 128 : ℝ) / a) ^ 2 < (d : ℝ)
  have hpos := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg (d : ℝ)) hb
  nlinarith only [mul_pos (sub_pos.mpr hs) hpos, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)]

end
end
end QuantumMachineLearning.Papers.MassiveData26
