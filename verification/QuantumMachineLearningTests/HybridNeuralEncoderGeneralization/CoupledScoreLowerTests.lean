module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.CoupledScoreLower
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The same controlled score class and finite signed supremum give both sides
of the sample-size rate at the radius in the paper. -/
example {d n m : ℕ} (hn : 0 < n) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 1 < R)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ ≤ 1) :
    1 / (4 * Real.sqrt (3 * (n : ℝ))) ≤
        empiricalSignedComplexity (coupledScoreClass (Fin d) m (1 / 12) Λ) x ∧
    empiricalSignedComplexity (coupledScoreClass (Fin d) m (1 / 12) Λ) x ≤
        (1 / 4 + Real.exp (R * (1 / 12)) *
          Real.exp (Real.exp (R * (1 / 12)) * Λ / 2)) *
          Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n :=
  ⟨empiricalSignedComplexity_coupledScore_ge hn (by norm_num) hΛ x,
    empiricalSignedComplexity_coupledScore_le hn (by norm_num) hΛ hR x hx⟩

#print axioms mean_signedCount_fourth
#print axioms mean_abs_signedCount_ge
#print axioms empiricalSignedComplexity_coupledScore_ge
