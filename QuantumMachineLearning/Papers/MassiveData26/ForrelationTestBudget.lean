module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTask
public import QuantumMachineLearning.Papers.InformationBounds21.MagnitudeEstimation
public import Qatlib.Papers.KForrelation20.BornBaseline.ForrelationRangeKfor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!

# Constant-error readout of the Forrelation statistic

The Bansal–Sinha promise has a gap between δ/2 and δ. Independent
measurements with signed mean equal to the source statistic separate
the two classes at threshold 3δ/4 with an explicit sample count.
The result is an estimator guarantee for a supplied single-shot law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore empiricalScore_tail)

noncomputable section
@[expose] public section

/-- The locked Forrelation range theorem applies to the reindexed
source Walsh matrix at every block count. -/
theorem forrelationOracleScore_abs_le_one (n k : ℕ) (o : Fin (k * 2 ^ n) → Bool) :
    |forrelationOracleScore n k o| ≤ 1 := by
  have h := Qatlib.Papers.KForrelation20.BornBaseline.forrelationRange
  unfold Qatlib.Papers.KForrelation20.BornBaseline.ForrelationRange at h
  unfold forrelationOracleScore
  exact h (2 ^ n) k (forrelationHadamard n) (fun i j => o (finProdFinEquiv (i, j)))
    (forrelationHadamard_orthogonal n)

/-- If a single-shot bounded score has the exact Forrelation mean, the
probability of a wrong label is at most one third for the stated budget. -/
theorem forrelation_constant_error_of_signed_test {O : Type} [Fintype O] [DecidableEq O]
    {n k m : ℕ} (law : FinDist O) (score : O → ℝ) (o : Fin (k * 2 ^ n) → Bool)
    {δ : ℝ} (hδ : 0 < δ) (hm : 0 < m) (ho : o ∈ forrelationOraclePromise n k δ)
    (hs : ∀ a, score a ∈ Set.Icc (-1 : ℝ) 1) (hmean : law.expect score = forrelationOracleScore n k o)
    (hbudget : 32 * Real.log 6 ≤ (m : ℝ) * δ ^ 2) :
    law.probEvent (fun record : Fin m → O =>
      decide (3 * δ / 4 ≤ empiricalScore score record) ≠ forrelationOracleLabel n k δ o) ≤ 1 / 3 := by
  classical
  let wrong (record : Fin m → O) :=
    decide (3 * δ / 4 ≤ empiricalScore score record) ≠ forrelationOracleLabel n k δ o
  let bad (record : Fin m → O) := δ / 4 ≤ |empiricalScore score record - law.expect score|
  have hsub (record : Fin m → O) (hw : wrong record) : bad record := by
    change δ / 4 ≤ |empiricalScore score record - law.expect score|
    by_contra! hsmall
    rw [hmean] at hsmall
    have hnear := abs_lt.mp hsmall
    by_cases high : δ ≤ forrelationOracleScore n k o
    · have hdecision : 3 * δ / 4 ≤ empiricalScore score record := by linarith [hnear.1]
      exact hw (by simp [hdecision, forrelationOracleLabel, high])
    · have hp : δ ≤ forrelationOracleScore n k o ∨ |forrelationOracleScore n k o| ≤ δ / 2 := ho
      have hlow := hp.resolve_left high
      have hdecision : ¬ 3 * δ / 4 ≤ empiricalScore score record := by
        linarith [hnear.2, (abs_le.mp hlow).2]
      exact hw (by simp [hdecision, forrelationOracleLabel, high])
  have hprob : law.probEvent wrong ≤ law.probEvent bad := by
    unfold FinDist.probEvent
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun record hmem => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub record (Finset.mem_filter.mp hmem).2⟩)
      (fun record _ _ => Finset.prod_nonneg fun i _ => law.nonneg (record i))
  calc
    _ ≤ law.probEvent bad := hprob
    _ ≤ 2 * Real.exp (-(m : ℝ) * (δ / 4) ^ 2 / 2) :=
      empiricalScore_tail law score hm hs (by linarith)
    _ ≤ 2 * Real.exp (-Real.log 6) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith [hbudget]
    _ = _ := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

end
end
end QuantumMachineLearning.Papers.MassiveData26
