import QuantumMachineLearning.QuantumBoltzmannTraining.FreeStateScalar

/-! Strict consumer for the scalar cores of Theorems 45 and 46(a) of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.FreeStateScalarRegression

open Real
open QuantumMachineLearning.QuantumBoltzmannTraining.FreeStateScalar

example {p η : ℝ} (hp : 0 < p) : p * (2 * η / p) / 2 = η := td_eq hp

example {p η β : ℝ} (hp : 0 < p) :
    β * (1 / 2 - p) * (2 * η / p) = 2 * β * η * (1 / (2 * p) - 1) := free_state_gap hp

example {B N : ℝ} (h : exp B = N - 1) : exp (B / 2) ≤ sqrt N := exp_half_le_sqrt h

end QuantumMachineLearningTests.QuantumBoltzmannTraining.FreeStateScalarRegression
