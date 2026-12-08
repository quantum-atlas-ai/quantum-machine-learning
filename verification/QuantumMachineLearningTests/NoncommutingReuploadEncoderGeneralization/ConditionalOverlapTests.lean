module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ConditionalOverlap

set_option autoImplicit false
set_option warningAsError true

/-! Strict consumers of the conditional overlap and one-hot Y score. -/

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

example (k : ℕ) (b : ℝ) :
    (((List.replicate (2*k+1) (factor 0 0 (Real.pi/2) (Real.pi/2))).prod) *
      factor b b (Real.pi/2) (Real.pi/2)).im = Real.sin b ^ 2 :=
  oneHotReadout k b

example (k : ℕ) :
    (((List.replicate (2*k+1) (factor 0 0 (Real.pi/2) (Real.pi/2))).prod) *
      factor (Real.pi/2) (Real.pi/2) (Real.pi/2) (Real.pi/2)).im = 1 := by
  rw [oneHotReadout, Real.sin_pi_div_two, one_pow]

#print axioms conditionalOverlap_split
#print axioms orderResidual
#print axioms oneHotReadout

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
