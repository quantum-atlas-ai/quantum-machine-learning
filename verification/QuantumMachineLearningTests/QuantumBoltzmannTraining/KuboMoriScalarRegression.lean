import QuantumMachineLearning.QuantumBoltzmannTraining.KuboMoriScalar

/-! Strict consumer for the scalar core of Theorem 25 (Kubo–Mori metric entries) of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.KuboMoriScalarRegression

open Real
open QuantumMachineLearning.QuantumBoltzmannTraining.KuboMoriScalar

example (x : ℝ) (hx : 1 ≤ x) : 2 * (x - 1) ≤ (x + 1) * log x :=
  two_mul_sub_one_le x hx

example {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    2 * (a - b) ≤ (a + b) * (log a - log b) :=
  two_mul_sub_le_add_mul_log_div hb hba

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ (a + b) / 2 * |log a - log b| :=
  abs_sub_le_half_add_mul_abs_log_sub ha hb

example {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ |a - b| / min a b :=
  abs_log_sub_le_abs_sub_div_min ha hb

end QuantumMachineLearningTests.QuantumBoltzmannTraining.KuboMoriScalarRegression
