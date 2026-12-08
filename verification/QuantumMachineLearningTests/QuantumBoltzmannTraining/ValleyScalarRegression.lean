import QuantumMachineLearning.QuantumBoltzmannTraining.ValleyScalar

/-! Strict consumer for the scalar core of Lemma 36a (frozen-spin valley) of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.ValleyScalarRegression

open Real
open QuantumMachineLearning.QuantumBoltzmannTraining.ValleyScalar

example {p : ℝ} (x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    log (1 - p + p * exp x) ≤ p * (exp x - 1) :=
  log_one_sub_add_mul_exp_le x hp0 hp1

example {p Δ x : ℝ} (hp : 0 < p) (hΔ : 0 ≤ Δ)
    (hx : x ≤ log (1 + Δ / (2 * p))) : p * (exp x - 1 + x) ≤ Δ :=
  valley_budget hp hΔ hx

end QuantumMachineLearningTests.QuantumBoltzmannTraining.ValleyScalarRegression
