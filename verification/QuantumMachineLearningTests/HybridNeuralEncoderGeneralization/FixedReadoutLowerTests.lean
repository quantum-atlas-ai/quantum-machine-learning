module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.FixedReadoutLower

set_option autoImplicit false
set_option warningAsError true

/-!
# Coupling-dependent complexity of the physical fixed-readout class
-/

namespace QuantumMachineLearningTests.HybridNeuralEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- A repeated unit input gives a lower bound at every positive sample size. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (gates : List ℝ)
    (hbudget : (gates.map abs).sum ≤ 1 / 4) {r : ℝ} (hr : 0 ≤ r) (hrhi : r ≤ 1 / 12)
    {n : ℕ} (hn : 0 < n) (x : E) (hx : ‖x‖ = 1) :
    (r * (gates.map abs).sum / 8 * Real.sqrt ((n : ℝ) / 3)) / n ≤
      empiricalSignedComplexity (fixedAlignedControlClass E gates r) (fun _ : Fin n => x) :=
  empiricalSignedComplexity_fixedAligned_repeated_lower gates hbudget hr hrhi hn x hx

#print axioms empiricalSignedComplexity_fixedAligned_repeated_lower

end QuantumMachineLearningTests.HybridNeuralEncoderGeneralization
