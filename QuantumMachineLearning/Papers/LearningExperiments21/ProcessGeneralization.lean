module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessProductDistance
public import QuantumMachineLearning.Papers.InformationBounds21.MagnitudeEstimation
import Mathlib.Tactic.Linarith

/-!
# Generalization from sampled product process outputs

Equations (F25)–(F27) of arXiv:2112.00778v1 use simultaneous scalar
concentration of trace distance over a finite channel net. A selector
that returns a sufficiently close product output then attains the
desired population prediction error.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore empiricalScore_tail)
open Qatlib.Concepts.MixedFidelity.FidelityMetric
  (one_sub_fidelity_le_trDistance trDistance_le_sqrt_one_sub_fidelity_sq)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (weightedSum)
open scoped BigOperators

noncomputable section
@[expose] public section

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

private theorem process_traceDistance_range (ρ σ : MState I) :
    TrDistance ρ σ ∈ Set.Icc (-1 : ℝ) 1 := by
  constructor
  · exact ((by norm_num : (-1 : ℝ) ≤ 0).trans
      (sub_nonneg.mpr (MState.fidelity_le_one ρ σ))).trans (one_sub_fidelity_le_trDistance ρ σ)
  · have h := Real.sqrt_le_sqrt
      (sub_le_self (1 : ℝ) (sq_nonneg (MState.fidelity ρ σ)))
    rw [Real.sqrt_one] at h
    exact (trDistance_le_sqrt_one_sub_fidelity_sq ρ σ).trans h

/-- The empirical half-trace-norm errors of all process candidates
concentrate simultaneously on the same input sample. -/
theorem process_uniform_input_tail {m k : ℕ} (law : FinDist X) (actual : X → MState I)
    (candidate : Fin k → X → MState I) (hm : 0 < m) {a : ℝ} (ha : 0 < a) :
    law.probEvent (fun record : Fin m → X => ∃ j,
      a ≤ |empiricalScore (fun x => TrDistance (actual x) (candidate j x)) record -
        law.expect (fun x => TrDistance (actual x) (candidate j x))|) ≤
      k * (2 * Real.exp (-(m : ℝ) * a ^ 2 / 2)) := by
  classical
  let distAt (j : Fin k) (x : X) := TrDistance (actual x) (candidate j x)
  refine (FinDist.union_bound law (fun j record =>
    a ≤ |empiricalScore (distAt j) record - law.expect (distAt j)|)).trans ?_
  calc
    _ ≤ ∑ _ : Fin k, 2 * Real.exp (-(m : ℝ) * a ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact empiricalScore_tail law (distAt j) hm
        (fun x => process_traceDistance_range (actual x) (candidate j x)) ha
    _ = _ := by simp

omit [DecidableEq X] in
/-- A close product-state hypothesis after the input concentration event
has small population trace-distance error. The conclusion uses the
half-trace-norm convention on both sides. -/
theorem process_generalization_of_product_close {m : ℕ} (law : FinDist X)
    (actual candidate : X → MState I) (record : Fin m → X) (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε)
    (hsampling : |empiricalScore (fun x => TrDistance (actual x) (candidate x)) record -
      law.expect (fun x => TrDistance (actual x) (candidate x))| ≤ ε / 2)
    (hjoint : TrDistance (MState.piProd (fun i => actual (record i)))
      (MState.piProd (fun i => candidate (record i))) <
        1 - Real.exp (-(m : ℝ) * (ε / 2) ^ 2 / 2)) :
    law.expect (fun x => TrDistance (actual x) (candidate x)) ≤ ε := by
  by_contra! hbad
  have hsample : ε / 2 ≤ empiricalScore (fun x => TrDistance (actual x) (candidate x)) record := by
    linarith [(abs_le.mp hsampling).1]
  have hmean : ε / 2 ≤ (∑ i, TrDistance (actual (record i)) (candidate (record i))) / (m : ℝ) := by
    unfold empiricalScore weightedSum at hsample
    rw [← Finset.mul_sum, mul_comm, ← div_eq_mul_inv] at hsample
    exact hsample
  exact (not_le.mpr hjoint) (process_product_traceDistance_lower hm (fun i => actual (record i))
    (fun i => candidate (record i)) (by linarith) hmean)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
