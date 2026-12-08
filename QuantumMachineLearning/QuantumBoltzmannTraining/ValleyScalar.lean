module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!

# Scalar core of Lemma 36a (round 11)

Research draft `closed-loop-calibration`,
Section 2.6.2 (the frozen-spin valley). With `p` the probability of the rare value of a nearly frozen
spin and `x = 2βdt`, Lemma 36a bounds `D(ρ*‖ρ_{θ*+tu}) ≤ p (eˣ - 1 + x)` and then needs:

* `log_one_sub_add_mul_exp_le` — `log(1 - p + p eˣ) ≤ p (eˣ - 1)` for `p ∈ [0, 1]`;
* `valley_budget` — if `x ≤ log(1 + Δ/(2p))` then `p (eˣ - 1 + x) ≤ Δ`.

Not formalised: the relative-entropy identity along the valley direction and Lemma 36a itself.
-/

@[expose] public section

open Real

namespace QuantumMachineLearning.QuantumBoltzmannTraining.ValleyScalar

/-- `log(1 - p + p eˣ) ≤ p (eˣ - 1)` for `0 ≤ p ≤ 1`. -/
theorem log_one_sub_add_mul_exp_le {p : ℝ} (x : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    log (1 - p + p * exp x) ≤ p * (exp x - 1) := by
  have hpos : 0 < 1 - p + p * exp x := by
    have := exp_pos x
    rcases eq_or_lt_of_le hp1 with h | h
    · subst h; simpa using this
    · nlinarith
  have := log_le_sub_one_of_pos hpos
  linarith

/-- If `x ≤ log(1 + Δ/(2p))` with `p > 0`, `Δ ≥ 0`, then `p (eˣ - 1 + x) ≤ Δ`. -/
theorem valley_budget {p Δ x : ℝ} (hp : 0 < p) (hΔ : 0 ≤ Δ)
    (hx : x ≤ log (1 + Δ / (2 * p))) : p * (exp x - 1 + x) ≤ Δ := by
  have hpos : 0 < 1 + Δ / (2 * p) := by positivity
  have hexp : exp x ≤ 1 + Δ / (2 * p) := by
    calc exp x ≤ exp (log (1 + Δ / (2 * p))) := exp_le_exp.mpr hx
      _ = 1 + Δ / (2 * p) := exp_log hpos
  have hlin : x ≤ exp x - 1 := by linarith [add_one_le_exp x]
  have h2 : p * (exp x - 1 + x) ≤ p * (2 * (Δ / (2 * p))) := by
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith
  have h3 : p * (2 * (Δ / (2 * p))) = Δ := by
    field_simp
  linarith

end QuantumMachineLearning.QuantumBoltzmannTraining.ValleyScalar
