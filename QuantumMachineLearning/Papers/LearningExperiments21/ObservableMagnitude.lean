module

public import QuantumMachineLearning.Papers.InformationBounds21.BellExperiment
import Mathlib.Tactic.Linarith

/-!
# Constant-size record for observable magnitudes

The finite-sample part of Corollary 1 in Appendix D.2 of arXiv:2112.00778v1.
The single-round distribution and its signed mean are explicit inputs.
One queried observable is scored after the record has been collected.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.Papers.InformationBounds21
open scoped ComplexOrder
@[expose] public section

/-- An explicit constant of 5120 independent two-copy rounds suffices for magnitude error
at most one quarter with probability at least four fifths. -/
theorem observableMagnitude_quarter_tail {O : Type} [Fintype O] [DecidableEq O]
    (law : FinDist O) (score : O → ℝ) (hscore : ∀ o, score o ∈ Set.Icc (-1 : ℝ) 1)
    (target : ℝ) (hmean : law.expect score = target ^ 2) :
    law.probEvent (fun record : Fin 5120 → O =>
      (1 : ℝ) / 4 ≤ abs (Real.sqrt (max 0 (empiricalScore score record)) - abs target)) ≤ 1 / 5 := by
  apply (magnitude_estimate_tail law score (by decide) hscore target hmean
    (by norm_num : 0 < (1 : ℝ) / 4)).trans
  simp only [Nat.cast_ofNat]
  rw [show -(5120 : ℝ) * ((1 : ℝ) / 4) ^ 4 / 2 = -10 by norm_num, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 10)]
  have h := Real.add_one_le_exp (10 : ℝ)
  linarith

/-- The two-copy Bell experiment on a trace-one positive state attains the constant
round bound of Appendix D.2 for a Pauli word selected after the experiment. -/
theorem bellObservableMagnitude_quarter_tail {n : ℕ}
    (ρ : Matrix (BellRegister n) (BellRegister n) ℂ) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1)
    (a : Fin n → Fin 4) :
    (bellWordLaw ρ hρ htrace).probEvent (fun record : Fin 5120 → (Fin n → Bool × Bool) =>
      (1 : ℝ) / 4 ≤ abs (Real.sqrt (max 0 (empiricalScore (bellWordScore a) record)) -
        abs (Matrix.trace (pauliWord a * ρ)).re)) ≤ 1 / 5 :=
  observableMagnitude_quarter_tail (bellWordLaw ρ hρ htrace) (bellWordScore a)
    (fun o => abs_le.mp (abs_bellWordScore a o).le) (Matrix.trace (pauliWord a * ρ)).re
    (bellWordLaw_score_mean ρ hρ htrace a)

end
end QuantumMachineLearning.Papers.LearningExperiments21
