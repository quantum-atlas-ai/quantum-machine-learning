import QuantumMachineLearning.QuantumBoltzmannTraining.AuditHardnessScalar

/-! Strict consumer for the scalar cores of Theorem 42 and Proposition 43(b) of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.AuditHardnessScalarRegression

open Real
open QuantumMachineLearning.QuantumBoltzmannTraining.AuditHardnessScalar

example {A τ r t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (ht : (A + log (1 / τ)) / r ≤ t) : exp A * exp (-(r * t)) ≤ τ :=
  exp_budget hτ hr ht

example {Edev EG E0 L β : ℝ} (hβ : 0 < β) (hLβ : L ≤ β)
    (hdev : 4 ≤ Edev - E0) (hG : EG - E0 ≤ L / β) : 3 ≤ Edev - EG :=
  energy_bias_ge_three hβ hLβ hdev hG

end QuantumMachineLearningTests.QuantumBoltzmannTraining.AuditHardnessScalarRegression
