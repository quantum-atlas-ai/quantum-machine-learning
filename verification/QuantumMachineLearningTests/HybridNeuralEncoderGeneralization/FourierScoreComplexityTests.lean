module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ControlledFourier
import QuantumMachineLearning.HybridNeuralEncoderGeneralization.FourierScoreComplexity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped RealInnerProductSpace
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The exact two-quadrature computational-basis output realizes recursive
squared-amplitude Pauli-Z readout for an arbitrary control list. -/
example (t : ℝ) (controls : List (ℝ × ℝ)) :
    controlledPauliZ t controls =
      ((controlledBasisOutput (ryPrepared t) controls).map fun v => v.1 ^ 2 - v.2 ^ 2).sum :=
  controlledPauliZ_eq_basisContrast t controls

/-- The scored predictor uses the target and control gates on the encoded input. -/
example {d : ℕ} (a slope bias : ℝ) (w x : EuclideanSpace ℝ (Fin d))
    (controls : List (EuclideanSpace ℝ (Fin d) × ℝ)) :
    controlledRotationScore (Real.pi / 4) a w controls slope bias x =
      slope * ((controlledBasisOutput
        (ryAction a (ryPrepared (Real.pi / 4 + ⟪w, x⟫)))
        (controls.map fun c => (Real.pi / 4 + ⟪c.1, x⟫, c.2))).map
          fun v => v.1 ^ 2 - v.2 ^ 2).sum + bias :=
  controlledRotationScore_eq_basisContrast (Real.pi / 4) a w controls slope bias x

/-- A consumer with arbitrary width and input dimension uses the score class
with a jointly trainable bounded affine head and a signed coupling budget. -/
example {d n m : ℕ} (hn : 0 < n) {Λ R : ℝ} (hΛ : 0 ≤ Λ) (hR : 1 < R)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ ≤ 1) :
    empiricalSignedComplexity (coupledScoreClass (Fin d) m (1 / 12) Λ) x ≤
      (1 / 4 + Real.exp (R * (1 / 12)) *
          Real.exp (Real.exp (R * (1 / 12)) * Λ / 2)) *
        Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n :=
  empiricalSignedComplexity_coupledScore_le hn (by norm_num) hΛ hR x hx

#print axioms ryAction_prepared
#print axioms controlledPauliZ_eq_basisContrast
#print axioms controlledRotationScore_eq_basisContrast
#print axioms controlledRotationScore_fourier
#print axioms signed_sum_norm_second_moment
#print axioms empiricalSignedComplexity_le_of_feature
#print axioms empiricalSignedComplexity_coupledScore_le
