module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTalBalancedPrior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!

# The source logarithmic bound for two Forrelation blocks

For two blocks, the highest relevant Fourier level in the established Tal
bound is two. Its logarithmic power therefore agrees with the power in
Zhao et al., Lemma E.39. The finite balanced hard prior inherits this bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped Classical

noncomputable section
@[expose] public section

/-- A universal coefficient for the two-block constant-error depth bound. -/
def forrelationTwoBlockDepthConstant : ℝ := 1 / (5 * 721 * (128 * (360 * (8 : ℝ) ^ 8)) ^ 2)

/-- The verified Tal depth bound has the logarithmic power of E.39 at
source order two. -/
theorem forrelation_two_block_source_depth_le (n : ℕ)
    (hlog : 1 ≤ Real.log (2 * (2 : ℝ) ^ n)) :
    forrelationTwoBlockDepthConstant * Real.sqrt ((2 : ℝ) ^ n / Real.log (2 * (2 : ℝ) ^ n)) ≤
      forrelationTalConstantErrorDepth n 1 := by
  let N := (2 : ℝ) ^ n
  let L := Real.log (2 * N)
  let a := (360 : ℝ) * 8 ^ (8 : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hlog
  have ha : 0 < a := by dsimp [a]; positivity
  have h4L : 0 < 4 + L := by positivity
  have hratio : forrelationTalDepthRatio (2 ^ n) 1 1 =
      (a * ((Real.sqrt N)⁻¹) ^ (1 / 2 : ℝ)) * (Real.sqrt (4 + L)) ^ (1 / 2 : ℝ) := by
    norm_num [forrelationTalDepthRatio, N, L, a, Nat.cast_mul, Nat.cast_pow]
  have hC : ((((Real.sqrt N)⁻¹) ^ (1 / 2 : ℝ)) ^ (2 : ℕ)) = (Real.sqrt N)⁻¹ := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (inv_nonneg.mpr (Real.sqrt_nonneg N)) (n := 2) (by decide))
  have hH : ((Real.sqrt (4 + L)) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = Real.sqrt (4 + L) := by
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (Real.sqrt_nonneg (4 + L)) (n := 2) (by decide))
  have hratio_sq : forrelationTalDepthRatio (2 ^ n) 1 1 ^ (2 : ℕ) =
      a ^ 2 * (Real.sqrt (4 + L) / Real.sqrt N) := by
    rw [hratio, mul_pow, mul_pow, hC, hH]
    ring
  have hdepth : forrelationTalConstantErrorDepth n 1 =
      (721 * (128 * a) ^ 2)⁻¹ * (Real.sqrt N / Real.sqrt (4 + L)) := by
    rw [forrelationTalConstantErrorDepth, div_pow, hratio_sq]
    norm_num only [Nat.reduceAdd, Nat.reduceMul, Nat.cast_ofNat]
    field_simp [(Real.sqrt_pos.2 hN).ne', (Real.sqrt_pos.2 h4L).ne', ha.ne']
    ring
  have hroot : Real.sqrt (4 + L) ≤ 5 * Real.sqrt L := by
    calc
      _ ≤ Real.sqrt (5 * L) := Real.sqrt_le_sqrt (by linarith only [show 1 ≤ L from hlog])
      _ = Real.sqrt 5 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).2 (by norm_num))
        (Real.sqrt_nonneg L)
  change forrelationTwoBlockDepthConstant * Real.sqrt (N / L) ≤ _
  rw [hdepth, Real.sqrt_div hN.le, forrelationTwoBlockDepthConstant]
  change (1 / (5 * 721 * (128 * a) ^ 2)) * (Real.sqrt N / Real.sqrt L) ≤ _
  have hdenom : 0 < 721 * (128 * a) ^ 2 := by positivity
  have hscaled : Real.sqrt N / (5 * Real.sqrt L) ≤ Real.sqrt N / Real.sqrt (4 + L) :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg N) (Real.sqrt_pos.2 h4L) hroot
  calc
    _ = (721 * (128 * a) ^ 2)⁻¹ * (Real.sqrt N / (5 * Real.sqrt L)) := by
      field_simp [hdenom.ne', (Real.sqrt_pos.2 hL).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hdenom.le)

/-- With two blocks, every query budget below the source-shaped threshold
admits the balanced promise-supported hard distributions of E.39. -/
theorem forrelation_two_block_balanced_query_prior (n T b : ℕ) (hn : 0 < n)
    (hT : 0 < T) (hb : 0 < b) (hlog : 1 ≤ Real.log (2 * (2 : ℝ) ^ n))
    (hsize : 4 / ((((32 : ℝ) ^ 2)⁻¹) ^ 2 * ((2 ^ n : ℕ) : ℝ)) ≤ ((32 : ℝ) ^ 2)⁻¹)
    {q : ℕ} (hq : (q : ℝ) <
      forrelationTwoBlockDepthConstant * Real.sqrt ((2 : ℝ) ^ n / Real.log (2 * (2 : ℝ) ^ n))) :
    let task := forrelationNOPE n 2 T b (by decide) hT hb ((2 : ℝ) ^ (5 * 2))⁻¹
    ∃ p : Bool → FinDist task.Oracle,
      (∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ) ∧
      ∀ {r : ℕ} (A : RandDecisionTree (Fin (2 * 2 ^ n)) r q),
        ((p false).expect (fun o => A.correctProb task.property o.val) +
          (p true).expect (fun o => A.correctProb task.property o.val)) / 2 < 2 / 3 := by
  apply forrelation_tal_balanced_query_prior n 1 T b hn (by decide) hT hb _ hsize
  apply Nat.lt_succ_of_le
  exact Nat.le_floor (le_of_lt (hq.trans_le (forrelation_two_block_source_depth_le n hlog)))

end
end
end QuantumMachineLearning.Papers.MassiveData26
