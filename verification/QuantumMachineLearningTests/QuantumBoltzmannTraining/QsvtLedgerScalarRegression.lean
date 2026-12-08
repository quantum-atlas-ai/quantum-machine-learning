import QuantumMachineLearning.QuantumBoltzmannTraining.QsvtLedgerScalar

/-! Strict consumer for the scalar core of Proposition 44 (QSVT precision ledger) of
the research draft. Each `example` restates the literal type independently
of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.QsvtLedgerScalarRegression

open QuantumMachineLearning.QuantumBoltzmannTraining.QsvtLedgerScalar

example {q η ep e1 e2 : ℝ} (hq : 0 < q) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hep0 : 0 ≤ ep)
    (hep : ep ≤ η * q / 5) (he1 : e1 ≤ η * q ^ 2 / 36) (he2 : e2 ≤ η * q ^ 2 / 18) :
    (ep * (2 * q + ep) + 5 * (2 * e1 + e2)) / q ^ 2 ≤ η :=
  ledger_le hq hη0 hη1 hep0 hep he1 he2

example {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10) :
    (1 : ℝ) / 5 ≤ 1 / (4 * (1 + ε) ^ 2) :=
  subnormalisation_ge h0 h1

end QuantumMachineLearningTests.QuantumBoltzmannTraining.QsvtLedgerScalarRegression
