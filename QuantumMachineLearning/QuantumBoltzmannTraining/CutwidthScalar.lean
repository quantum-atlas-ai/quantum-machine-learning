module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# Scalar core of Proposition 34 (round 10)

Research draft `closed-loop-calibration`,
Section 2.6.4 (canonical-path bound for heat-bath Glauber dynamics of diagonal Pauli-`Z` models).
Proposition 34 uses two scalar facts:

* `abs_cross_le_four` — for a term `θ_T Z_T` whose support crosses the cut, with `±1`-values
  `a, b` (the configuration `η` on the two sides) and `c, d` (the configuration `σ`), the energy
  of the pair `(x, y) = ((a, d), (c, b))` differs from that of `(σ, η) = ((c, d), (a, b))` by
  `θ_T (a d + c b - c d - a b)`, and `|a d + c b - c d - a b| ≤ 4` whenever all four lie in
  `[-1, 1]`;
* `inv_one_add_exp_le_div` — the heat-bath probability `q/(p + q)` is at least `1/(1 + e^t)`
  when `p ≤ e^t q` (with `t = 2βb`).

Not formalised: the canonical-path construction, the comparison theorem (Levin–Peres–Wilmer,
Theorem 13.23), and Proposition 34 itself.
-/

@[expose] public section

open Real

namespace QuantumMachineLearning.QuantumBoltzmannTraining.CutwidthScalar

/-- The cross term of a cut-crossing coupling: `a d + c b - c d - a b = -(a - c)(b - d)`. -/
theorem cross_eq (a b c d : ℝ) : a * d + c * b - c * d - a * b = -((a - c) * (b - d)) := by
  ring

/-- `|a d + c b - c d - a b| ≤ 4` for `a, b, c, d ∈ [-1, 1]`. -/
theorem abs_cross_le_four {a b c d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1)
    (hd : |d| ≤ 1) : |a * d + c * b - c * d - a * b| ≤ 4 := by
  rw [cross_eq, abs_neg, abs_mul]
  have h1 : |a - c| ≤ 2 := by
    calc |a - c| ≤ |a| + |c| := abs_sub _ _
      _ ≤ 2 := by linarith
  have h2 : |b - d| ≤ 2 := by
    calc |b - d| ≤ |b| + |d| := abs_sub _ _
      _ ≤ 2 := by linarith
  calc |a - c| * |b - d| ≤ 2 * 2 :=
        mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- Heat-bath lower bound: if `p ≤ e^t q` with `p, q > 0` then `1/(1 + e^t) ≤ q/(p + q)`. -/
theorem inv_one_add_exp_le_div {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (h : p ≤ exp t * q) :
    1 / (1 + exp t) ≤ q / (p + q) := by
  have he : 0 < exp t := exp_pos t
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end QuantumMachineLearning.QuantumBoltzmannTraining.CutwidthScalar
