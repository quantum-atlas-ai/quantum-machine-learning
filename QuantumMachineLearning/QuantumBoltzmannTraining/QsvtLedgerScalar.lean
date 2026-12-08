module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!

# Scalar core of Proposition 44 (round 15)

Research draft `closed-loop-calibration`,
Section 2.6.6 (precision ledger for QSVT Gibbs preparation). With `q = √s` (`s` the normalised
success weight), Proposition 44 bounds the output trace distance by
`(ε_p (2q + ε_p) + 5 (2 ε_enc + ε_circ)) / q²` and needs:

* `ledger_le` — the budget `ε_p ≤ ηq/5`, `ε_enc ≤ ηq²/36`, `ε_circ ≤ ηq²/18` (with `0 ≤ η ≤ 1`)
  keeps that bound `≤ η`;
* `subnormalisation_ge` — `1/(4(1 + ε)²) ≥ 1/5` for `0 ≤ ε ≤ 1/10`.

Not formalised: the operator inequalities, GSLW Theorem 56 and the Chebyshev/Skellam tail.
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining.QsvtLedgerScalar

/-- The Proposition 44 budget keeps the trace-distance bound below `η`. -/
theorem ledger_le {q η ep e1 e2 : ℝ} (hq : 0 < q) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hep0 : 0 ≤ ep)
    (hep : ep ≤ η * q / 5) (he1 : e1 ≤ η * q ^ 2 / 36) (he2 : e2 ≤ η * q ^ 2 / 18) :
    (ep * (2 * q + ep) + 5 * (2 * e1 + e2)) / q ^ 2 ≤ η := by
  have hq2 : 0 < q ^ 2 := by positivity
  rw [div_le_iff₀ hq2]
  have h1 : ep * (2 * q + ep) ≤ (η * q / 5) * (2 * q + η * q / 5) := by
    have hA : 0 ≤ 2 * q + ep := by linarith
    calc ep * (2 * q + ep) ≤ (η * q / 5) * (2 * q + ep) := mul_le_mul_of_nonneg_right hep hA
      _ ≤ (η * q / 5) * (2 * q + η * q / 5) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (η * q / 5) * (2 * q + η * q / 5) ≤ η * q ^ 2 * (11 / 25) := by
    have : η * η ≤ η := by nlinarith
    nlinarith [sq_nonneg q]
  nlinarith

/-- The parity-LCU subnormalisation `1/(4(1+ε)²)` is at least `1/5` for `0 ≤ ε ≤ 1/10`. -/
theorem subnormalisation_ge {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10) :
    (1 : ℝ) / 5 ≤ 1 / (4 * (1 + ε) ^ 2) := by
  have hpos : 0 < 4 * (1 + ε) ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
  nlinarith

end QuantumMachineLearning.QuantumBoltzmannTraining.QsvtLedgerScalar
