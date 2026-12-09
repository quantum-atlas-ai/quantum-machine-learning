module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalFrequencies
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPhase
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Estimating the input norm of a state sketch

Equations (331)–(338) of arXiv:2604.07639v2 use the sample mean of the
observed squared entries. A pointwise Cauchy–Schwarz inequality passes the
one-address variance bound of Lemma C.4 to this estimator, with its original
relative-error threshold and sample dependence.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (chebyshev)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Papers.QRegression21.MainResults.FinDist (expect_const_mul expect_finset_sum)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The estimate is the dimension times the average of the observed squared entries. -/
def stateSketchSquaredNormEstimate {n M : ℕ} (b : Fin (2 ^ n) → ℝ) (w : Fin M → Fin (2 ^ n)) : ℝ :=
  (2 : ℝ) ^ n * FinDist.avg (fun j => b j ^ 2) w

/-- Under a uniform address marginal, the hierarchical stream's squared-norm
estimate has the exact mean and the variance scale of Eq. (336). -/
theorem state_sketch_hierarchical_norm_moments {A : Type} [Fintype A] {n cycles M : ℕ}
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (i₀ : Fin scales.prod)
    (select : Fin M ↪ Fin cycles × Fin scales.prod) (hM : 0 < M)
    (hp : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹) (b : Fin (2 ^ n) → ℝ) :
    let law := H.windowLaw select
    let s := ∑ j, b j ^ 2
    law.expect (stateSketchSquaredNormEstimate b) = s ∧
      law.variance (stateSketchSquaredNormEstimate b) ≤ H.repetitionNumber i₀ * (2 : ℝ) ^ n * s ^ 2 / M := by
  let N := (2 : ℝ) ^ n
  let s := ∑ j, b j ^ 2
  let law := H.windowLaw select
  let R := H.repetitionNumber i₀
  let μ (w : Fin M → Fin (2 ^ n)) (j : Fin (2 ^ n)) := stateSketchFrequency w j - N⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hread (j : Fin (2 ^ n)) :
      (fun w : Fin M → Fin (2 ^ n) => stateSketchFrequency w j) =
        FinDist.avg (fun v => @ite ℝ (v = j) (Classical.propDecidable _) 1 0) := by
    funext w
    simp only [stateSketchFrequency, FinDist.avg]
    apply congrArg (fun x : ℝ => x / (M : ℝ))
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : w i = j <;> simp [h]
  have hfreq (j : Fin (2 ^ n)) : law.expect (fun w => stateSketchFrequency w j) = N⁻¹ := by
    rw [hread]
    exact (H.window_frequency_expect hM select j).trans (hp j)
  have hfv (j : Fin (2 ^ n)) :
      law.variance (fun w => stateSketchFrequency w j) ≤ N⁻¹ * R / M := by
    rw [hread]
    simpa only [hp] using H.window_frequency_variance_le i₀ hM select j
  have hsum (w : Fin M → Fin (2 ^ n)) :
      stateSketchSquaredNormEstimate b w = N * ∑ j, b j ^ 2 * stateSketchFrequency w j := by
    rw [stateSketchSquaredNormEstimate, state_sketch_average_eq_frequency]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hmean : law.expect (stateSketchSquaredNormEstimate b) = s := by
    change law.expect (fun w => stateSketchSquaredNormEstimate b w) = s
    simp only [hsum, expect_const_mul, expect_finset_sum, hfreq]
    rw [← Finset.sum_mul, mul_left_comm, mul_inv_cancel₀ hN.ne', mul_one]
  refine ⟨hmean, ?_⟩
  have hcenter (w : Fin M → Fin (2 ^ n)) :
      stateSketchSquaredNormEstimate b w - s = N * ∑ j, b j ^ 2 * μ w j := by
    simp only [hsum, μ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change _ = N * (∑ j, b j ^ 2 * stateSketchFrequency w j) - N * (s * N⁻¹)
    rw [mul_left_comm N s, mul_inv_cancel₀ hN.ne', mul_one]
  have hcs (w : Fin M → Fin (2 ^ n)) :
      (∑ j, b j ^ 2 * μ w j) ^ 2 ≤ s * ∑ j, b j ^ 2 * (μ w j) ^ 2 := by
    convert Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b (fun j => b j * μ w j) using 2
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · exact Finset.sum_congr rfl fun _ _ => by rw [mul_pow]
  have hpoint (w : Fin M → Fin (2 ^ n)) :
      (stateSketchSquaredNormEstimate b w - s) ^ 2 ≤
        (N ^ 2 * s) * ∑ j, b j ^ 2 * (μ w j) ^ 2 := by
    rw [hcenter, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcs w) (sq_nonneg _)
  have hbound :
      law.variance (stateSketchSquaredNormEstimate b) ≤
        (N ^ 2 * s) * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j) := by
    rw [FinDist.variance, hmean]
    calc
      _ ≤ law.expect (fun w => (N ^ 2 * s) * ∑ j, b j ^ 2 * (μ w j) ^ 2) := by
        unfold FinDist.expect
        exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpoint w) (law.nonneg w)
      _ = _ := by
        simp only [expect_const_mul, expect_finset_sum, FinDist.variance, hfreq, μ]
  calc
    _ ≤ (N ^ 2 * s) * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j) := hbound
    _ ≤ (N ^ 2 * s) * ∑ j, b j ^ 2 * (N⁻¹ * R / M) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) hs)
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfv j) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; field_simp [hN.ne']; ring

/-- With a positive input norm, the empirical normalization misses its half-relative-error
window with probability at most four times the repetition number times the dimension over
the number of fresh sample positions. -/
theorem state_sketch_hierarchical_norm_tail {A : Type} [Fintype A] {n cycles M : ℕ}
    {scales : List ℕ} (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (i₀ : Fin scales.prod)
    (select : Fin M ↪ Fin cycles × Fin scales.prod) (hM : 0 < M)
    (hp : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹) (b : Fin (2 ^ n) → ℝ)
    (hb : 0 < ∑ j, b j ^ 2) :
    let s := ∑ j, b j ^ 2
    eventMass (H.windowLaw select) (fun w => s / 2 ≤ |stateSketchSquaredNormEstimate b w - s|) ≤
      4 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / M := by
  let s := ∑ j, b j ^ 2
  have hs : 0 < s := hb
  obtain ⟨hmean, hvar⟩ := state_sketch_hierarchical_norm_moments H i₀ select hM hp b
  have htail := chebyshev (H.windowLaw select) (stateSketchSquaredNormEstimate b) (s / 2) (by positivity)
  rw [hmean] at htail
  refine htail.trans ((div_le_div_of_nonneg_right hvar (sq_nonneg (s / 2))).trans_eq ?_)
  field_simp [hs.ne']
  ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
