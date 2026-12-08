import QuantumMachineLearning.QuantumBoltzmannTraining.AuditScalar

/-! Strict consumer for the scalar core of Proposition 39 (telescoping heat-bath audit) of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.AuditScalarRegression

open Real
open QuantumMachineLearning.QuantumBoltzmannTraining.AuditScalar

example {x : ℝ} (hx1 : x ≤ 1) (t : ℕ) :
    (1 - x) ^ t ≤ exp (-(x * t)) :=
  one_sub_pow_le_exp hx1 t

example {k κ c n : ℝ} (hk : 0 < k) (hκ : 0 < κ) (hc : 0 < c) (hcn : c ≤ n)
    (t : ℕ) (ht : n / c * log (4 * k / κ) ≤ t) : 2 * k * (1 - c / n) ^ t ≤ κ / 2 :=
  audit_tail_le hk hκ hc hcn t ht

example {m δ κ N : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hκ : 0 < κ)
    (hN : 32 / κ ^ 2 * log (2 * m / δ) ≤ N) : 2 * m * exp (-(N * κ ^ 2 / 32)) ≤ δ :=
  hoeffding_count hm hδ hκ hN

end QuantumMachineLearningTests.QuantumBoltzmannTraining.AuditScalarRegression
