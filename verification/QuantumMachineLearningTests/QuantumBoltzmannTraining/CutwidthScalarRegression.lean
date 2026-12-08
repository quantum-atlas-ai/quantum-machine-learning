import QuantumMachineLearning.QuantumBoltzmannTraining.CutwidthScalar

/-! Strict consumer for the scalar core of Proposition 34 (canonical-path Glauber gap) of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.CutwidthScalarRegression

open Real
open QuantumMachineLearning.QuantumBoltzmannTraining.CutwidthScalar

example (a b c d : ℝ) : a * d + c * b - c * d - a * b = -((a - c) * (b - d)) :=
  cross_eq a b c d

example {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a * d + c * b - c * d - a * b| ≤ 4 :=
  abs_cross_le_four ha hb hc hd

example {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p ≤ exp t * q) :
    1 / (1 + exp t) ≤ q / (p + q) :=
  inv_one_add_exp_le_div hp hq h

end QuantumMachineLearningTests.QuantumBoltzmannTraining.CutwidthScalarRegression
