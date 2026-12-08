module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.FixedReadoutControl

set_option autoImplicit false
set_option warningAsError true

/-!
# Fixed-gate control-only response consumers
-/

namespace QuantumMachineLearningTests.HybridNeuralEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- Opposite gate signs contribute through absolute coupling to the
physical Pauli-Z readout when the encoder displacements align with them. -/
example (gates : List ℝ) (hbudget : (gates.map abs).sum ≤ 1 / 4)
    {s t : ℝ} (hs : -(1 / 12) ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 12) :
    (t - s) * (gates.map abs).sum / 8 ≤
      controlledPauliZ (Real.pi / 4)
        (gates.map fun g => (Real.pi / 4 + (if 0 ≤ g then s else -s), g)) -
      controlledPauliZ (Real.pi / 4)
        (gates.map fun g => (Real.pi / 4 + (if 0 ≤ g then t else -t), g)) := by
  simpa only [orientedControlReadout, orientedControlAngle] using
    orientedControlReadout_secant gates hbudget hs hst ht

/-- The two encoder endpoints give opposite deviations from the same
fixed reference score as used in the bounded-loss lower example. -/
example (gates : List ℝ) (hbudget : (gates.map abs).sum ≤ 1 / 4)
    {r : ℝ} (hr : 0 ≤ r) (hrhi : r ≤ 1 / 12) :
    r * (gates.map abs).sum / 8 ≤
      orientedControlReadout gates (-r) - orientedControlReadout gates 0 ∧
    r * (gates.map abs).sum / 8 ≤
      orientedControlReadout gates 0 - orientedControlReadout gates r := by
  constructor
  · simpa only [zero_sub, neg_neg] using
      orientedControlReadout_secant gates hbudget (neg_le_neg hrhi) (neg_nonpos.mpr hr) (by norm_num)
  · simpa only [sub_zero] using
      orientedControlReadout_secant gates hbudget (by norm_num) hr hrhi

#print axioms orientedControlReadout_secant

end QuantumMachineLearningTests.HybridNeuralEncoderGeneralization
