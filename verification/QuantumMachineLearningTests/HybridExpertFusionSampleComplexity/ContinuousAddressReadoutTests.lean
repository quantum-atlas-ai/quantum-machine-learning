module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.ContinuousAddressReadout

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.HybridExpertFusionSampleComplexity

open QuantumMachineLearning.HybridExpertFusionSampleComplexity

/-- One feasible scalar setting realizes every bit of a supplied sign word at once. -/
example {b : ℕ} (hb : 0 < b) (word : Fin b → Bool) :
    ∃ u : Set.Icc (0 : ℝ) 1, ∀ k : Fin b,
      addressRotationZ (continuousBitAngle k u.val) = signValue (word k) :=
  ⟨⟨wordKnot word, wordKnot_mem_unitInterval hb word⟩, fun k => continuousBitReadout_at_knot hb k word⟩

/-- The decoder retains the specified Lipschitz bound outside the encoded knots. -/
example {b : ℕ} (hb : 0 < b) (k : Fin b) (u v : ℝ) :
    |addressRotationZ (continuousBitAngle k u) - addressRotationZ (continuousBitAngle k v)| ≤
      Real.pi * ((2 : ℝ) ^ b - 1) * |u - v| := by
  rw [← wordGridScale_eq]
  exact continuousBitReadout_abs_sub_le hb k u v

#print axioms addressRotation_mem_unitary
#print axioms continuousBitReadout_at_knot
#print axioms continuousBitReadout_abs_sub_le

end QuantumMachineLearningTests.HybridExpertFusionSampleComplexity
