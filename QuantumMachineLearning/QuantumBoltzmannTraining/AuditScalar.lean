module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!

# Scalar core of Proposition 39 (round 13)

Research draft `closed-loop-calibration`,
Section 2.10 (telescoping heat-bath audit). With `γ = 1 - c/n` the per-step contraction of the total
oscillation under a Dobrushin condition (`c = 1 - α`), the audit needs:

* `one_sub_pow_le_exp` — `(1 - x)^t ≤ exp(-(x t))` for `x ≤ 1`;
* `audit_tail_le` — if `t ≥ (n/c) log(4k/κ)` then `2k (1 - c/n)^t ≤ κ/2`;
* `hoeffding_count` — if `N ≥ 32 κ⁻² log(2m/δ)` then `2m exp(-N κ²/32) ≤ δ`.

Not formalised: the oscillation contraction, Hoeffding's inequality, and Proposition 39 itself.
-/

@[expose] public section

open Real

namespace QuantumMachineLearning.QuantumBoltzmannTraining.AuditScalar

/-- `(1 - x)^t ≤ exp(-(x t))` for `x ≤ 1`. -/
theorem one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (t : ℕ) :
    (1 - x) ^ t ≤ exp (-(x * t)) := by
  have h1 : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have h2 : (1 - x) ^ t ≤ exp (-x) ^ t := pow_le_pow_left₀ (by linarith) h1 t
  have h3 : exp (-x) ^ t = exp (-(x * t)) := by
    rw [← exp_nat_mul]; ring_nf
  linarith

/-- If `t ≥ (n/c) log(4k/κ)` with `0 < c ≤ n`, `k, κ > 0`, then `2k (1 - c/n)^t ≤ κ/2`. -/
theorem audit_tail_le {k κ c n : ℝ} (hk : 0 < k) (hκ : 0 < κ) (hc : 0 < c) (hcn : c ≤ n)
    (t : ℕ) (ht : n / c * log (4 * k / κ) ≤ t) : 2 * k * (1 - c / n) ^ t ≤ κ / 2 := by
  have hn : 0 < n := lt_of_lt_of_le hc hcn
  have hx0 : 0 ≤ c / n := by positivity
  have hx1 : c / n ≤ 1 := (div_le_one hn).mpr hcn
  have hpow := one_sub_pow_le_exp hx1 t
  have hlog : log (4 * k / κ) ≤ c / n * t := by
    have := mul_le_mul_of_nonneg_left ht hx0
    have hcancel : c / n * (n / c * log (4 * k / κ)) = log (4 * k / κ) := by
      field_simp
    linarith
  have hexp : exp (-(c / n * t)) ≤ κ / (4 * k) := by
    have hq : 0 < 4 * k / κ := by positivity
    calc exp (-(c / n * t)) ≤ exp (-(log (4 * k / κ))) := exp_le_exp.mpr (by linarith)
      _ = κ / (4 * k) := by rw [exp_neg, exp_log hq]; field_simp
  have h2k : 0 ≤ 2 * k := by positivity
  calc 2 * k * (1 - c / n) ^ t ≤ 2 * k * (κ / (4 * k)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hexp) h2k
    _ = κ / 2 := by field_simp; ring

/-- If `N ≥ 32 κ⁻² log(2m/δ)` with `m, δ, κ > 0`, then `2m exp(-N κ²/32) ≤ δ`. -/
theorem hoeffding_count {m δ κ N : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hκ : 0 < κ)
    (hN : 32 / κ ^ 2 * log (2 * m / δ) ≤ N) : 2 * m * exp (-(N * κ ^ 2 / 32)) ≤ δ := by
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hlog : log (2 * m / δ) ≤ N * κ ^ 2 / 32 := by
    have := mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ κ ^ 2 / 32)
    have hcancel : κ ^ 2 / 32 * (32 / κ ^ 2 * log (2 * m / δ)) = log (2 * m / δ) := by
      field_simp
    nlinarith
  have hq : 0 < 2 * m / δ := by positivity
  have hexp : exp (-(N * κ ^ 2 / 32)) ≤ δ / (2 * m) := by
    calc exp (-(N * κ ^ 2 / 32)) ≤ exp (-(log (2 * m / δ))) := exp_le_exp.mpr (by linarith)
      _ = δ / (2 * m) := by rw [exp_neg, exp_log hq]; field_simp
  calc 2 * m * exp (-(N * κ ^ 2 / 32)) ≤ 2 * m * (δ / (2 * m)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = δ := by field_simp

end QuantumMachineLearning.QuantumBoltzmannTraining.AuditScalar
