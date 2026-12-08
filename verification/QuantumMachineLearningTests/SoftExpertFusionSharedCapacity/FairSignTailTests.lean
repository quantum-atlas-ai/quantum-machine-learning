module

import QuantumMachineLearning.SoftExpertFusionSharedCapacity.FairSignTail

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- An arbitrary real weight vector is used in both the threshold and the actual sign statistic. -/
example {n : ℕ} (w : Fin n → ℝ) (h : 0 < ∑ i, (w i)^2) :
    (1:ℝ)/24 ≤ 𝔼 σ : Fin n → Bool, if Real.sqrt ((∑ i, (w i)^2)/2) ≤
      ∑ i, fairSign (σ i)*w i then (1:ℝ) else 0 := weighted_sign_positive_tail w h

#print axioms symmetric_fourth_positive_tail
#print axioms weighted_sign_fourth
#print axioms weighted_sign_positive_tail
