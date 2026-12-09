module

public import Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Concentration of the two-copy magnitude estimator

The postprocessing in arXiv:2101.02464v2, Appendix E.1(a), and
arXiv:2112.00778v1, Appendix D.2. The outcome laws here are finite.
Each observable can be scored on the same record. The squared mean
identity for a concrete measurement is a separate input to this analysis.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)
open scoped BigOperators

noncomputable section
@[expose] public section

/-- Clipping a square estimate at zero and taking its square root turns
squared-expectation error into the square of the magnitude error. -/
theorem magnitude_error_sq_le (estimate target : ℝ) :
    (Real.sqrt (max 0 estimate) - |target|) ^ 2 ≤ |estimate - target ^ 2| := by
  let root := Real.sqrt (max 0 estimate)
  have hroot : 0 ≤ root := Real.sqrt_nonneg _
  have htarget : 0 ≤ |target| := abs_nonneg _
  have hroot_sq : root ^ 2 = max 0 estimate := Real.sq_sqrt (le_max_left _ _)
  have hs : (root - |target|) ^ 2 ≤ |root ^ 2 - target ^ 2| := by
    by_cases h : |target| ≤ root
    · calc
        _ ≤ root ^ 2 - |target| ^ 2 := by
          nlinarith [mul_nonneg htarget (sub_nonneg.mpr h)]
        _ ≤ _ := by rw [sq_abs]; exact le_abs_self _
    · have h' : root ≤ |target| := le_of_not_ge h
      calc
        _ ≤ |target| ^ 2 - root ^ 2 := by
          nlinarith [mul_nonneg hroot (sub_nonneg.mpr h')]
        _ ≤ _ := by rw [sq_abs, ← neg_sub]; exact neg_le_abs _
  refine hs.trans ?_
  rw [hroot_sq]
  by_cases he : 0 ≤ estimate
  · rw [max_eq_right he]
  · rw [max_eq_left (le_of_not_ge he), zero_sub, abs_neg, abs_of_nonneg (sq_nonneg target)]
    exact (by linarith : target ^ 2 ≤ -(estimate - target ^ 2)).trans (neg_le_abs _)

variable {O : Type} [Fintype O] [DecidableEq O]

/-- The empirical mean of one score on the common measurement record. -/
def empiricalScore {m : ℕ} (score : O → ℝ) (record : Fin m → O) : ℝ :=
  weightedSum (fun _ : Fin m => (m : ℝ)⁻¹) (fun _ => score) record

/-- The independent-record mean equals the expectation of a single score. -/
theorem empiricalScore_expect (law : FinDist O) (score : O → ℝ) {m : ℕ} (hm : 0 < m) :
    (independent (fun _ : Fin m => law)).expect (empiricalScore score) = law.expect score := by
  unfold empiricalScore
  rw [Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces.independent_weighted_expectation]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hr]

/-- An independent mean of scores in `[-1,1]` has the two-sided Hoeffding tail
used for the squared-expectation estimator in both source papers. -/
theorem empiricalScore_tail (law : FinDist O) (score : O → ℝ) {m : ℕ} (hm : 0 < m)
    (hscore : ∀ o, score o ∈ Set.Icc (-1 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    law.probEvent (fun record : Fin m → O => u ≤ |empiricalScore score record - law.expect score|)
      ≤ 2 * Real.exp (-(m : ℝ) * u ^ 2 / 2) := by
  classical
  have hr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hden : (∑ _ : Fin m, ((m : ℝ)⁻¹) ^ 2 * (1 - (-1 : ℝ)) ^ 2) = (4 : ℝ) / m := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hr.ne']
    ring
  have h := Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces.independent_weighted_hoeffding
    (fun _ : Fin m => law) (fun _ : Fin m => (m : ℝ)⁻¹) (fun _ => score)
    (fun _ => -1) (fun _ => 1) u (fun _ => by norm_num) (fun _ => hscore) hu
    (by rw [hden]; positivity)
  have hmean := empiricalScore_expect law score hm
  unfold empiricalScore at hmean
  rw [hmean, hden, show -2 * u ^ 2 / ((4 : ℝ) / m) = -(m : ℝ) * u ^ 2 / 2 by
    field_simp [hr.ne']
    ring] at h
  exact h

/-- The clipped square-root estimator has magnitude error below the tolerance
except with the displayed probability for a single observable. -/
theorem magnitude_estimate_tail (law : FinDist O) (score : O → ℝ) {m : ℕ} (hm : 0 < m)
    (hscore : ∀ o, score o ∈ Set.Icc (-1 : ℝ) 1) (target : ℝ)
    (hmean : law.expect score = target ^ 2) {ε : ℝ} (hε : 0 < ε) :
    law.probEvent (fun record : Fin m → O =>
      ε ≤ abs (Real.sqrt (max 0 (empiricalScore score record)) - abs target)) ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 4 / 2) := by
  classical
  have h := empiricalScore_tail law score hm hscore (pow_pos hε 2)
  rw [hmean, show (ε ^ 2) ^ 2 = ε ^ 4 by ring] at h
  refine le_trans (eventMass_mono (independent (fun _ : Fin m => law)) _ _ ?_) h
  intro record hrecord
  have h' := pow_le_pow_left₀ hε.le hrecord 2
  rw [sq_abs] at h'
  exact h'.trans (magnitude_error_sq_le _ _)

/-- The same Bell record suffices for many magnitude estimates. Only the shot records are
independent. Different observable estimates on a single record may be correlated. -/
theorem simultaneous_magnitude_tail (law : FinDist O) {M m : ℕ} (hm : 0 < m)
    (score : Fin M → O → ℝ) (hscore : ∀ j o, score j o ∈ Set.Icc (-1 : ℝ) 1)
    (target : Fin M → ℝ) (hmean : ∀ j, law.expect (score j) = (target j) ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    law.probEvent (fun record : Fin m → O => ∃ j,
      ε ≤ abs (Real.sqrt (max 0 (empiricalScore (score j) record)) - abs (target j))) ≤
      M * (2 * Real.exp (-(m : ℝ) * ε ^ 4 / 2)) := by
  classical
  refine (FinDist.union_bound law
    (fun j record => ε ≤ abs (Real.sqrt (max 0 (empiricalScore (score j) record)) - abs (target j)))).trans ?_
  calc
    _ ≤ ∑ _ : Fin M, 2 * Real.exp (-(m : ℝ) * ε ^ 4 / 2) :=
      Finset.sum_le_sum (fun j _ => magnitude_estimate_tail law (score j) hm (hscore j)
        (target j) (hmean j) hε)
    _ = _ := by simp

end
end
end QuantumMachineLearning.Papers.InformationBounds21
