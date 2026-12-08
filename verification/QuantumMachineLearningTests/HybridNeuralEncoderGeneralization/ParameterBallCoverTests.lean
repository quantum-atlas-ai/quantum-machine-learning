module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ParameterBallCover

set_option autoImplicit false
set_option warningAsError true

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- Feasible finite weight centers keep the spectral bound and at most the stated volumetric count. -/
example (m n : ℕ) {S η : ℝ} (hS : 0 ≤ S) (hη : 0 < η) :
    ∃ W : Finset (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ a ∈ W, ‖a‖ ≤ S) ∧
      (∀ a : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n),
        ‖a‖ ≤ S → ∃ c ∈ W, ‖a - c‖ ≤ η) ∧
      (W.card : ℝ) ≤ (1 + 2 * S / η) ^ (m * n) :=
  (affineLayer_parameter_covers m n hS (show (0 : ℝ) ≤ 0 from le_rfl) hη hη).1

#print axioms parameterBall_internal_cover
#print axioms affineLayer_parameter_covers
