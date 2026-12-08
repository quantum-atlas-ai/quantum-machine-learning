module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!

# Scalar cores of Theorem 42 and Proposition 43(b) (round 14)

Research draft `closed-loop-calibration`,
Sections 2.12–2.13.

* `exp_budget` — if `(A + log(1/τ))/r ≤ t` with `r, τ > 0`, then `e^A e^{-rt} ≤ τ` (`r` a rate). It is used with
  `A = n' log 2`, `r = 4` (the point-mass/Gibbs trace distance in Theorem 42) and with
  `A = (n + 1) log 2 + 2β‖H‖` and the RFA gap `r` (Proposition 43(b)).
* `energy_bias_ge_three` — if `E_dev - E₀ ≥ 4`, `E_G - E₀ ≤ L/β` and `L ≤ β` with `β > 0`, then
  `E_dev - E_G ≥ 3` (Theorem 42, soundness side).

Not formalised: the reductions, the Gibbs variational principle, and the RFA gap.
-/

@[expose] public section

open Real

namespace QuantumMachineLearning.QuantumBoltzmannTraining.AuditHardnessScalar

/-- If `(A + log(1/τ))/r ≤ t` with `r, τ > 0`, then `e^A e^{-rt} ≤ τ`. -/
theorem exp_budget {A τ r t : ℝ} (hτ : 0 < τ) (hr : 0 < r)
    (ht : (A + log (1 / τ)) / r ≤ t) : exp A * exp (-(r * t)) ≤ τ := by
  have h1 : A + log (1 / τ) ≤ r * t := by
    have := mul_le_mul_of_nonneg_left ht hr.le
    have hc : r * ((A + log (1 / τ)) / r) = A + log (1 / τ) := by field_simp
    linarith
  have hlog : log (1 / τ) = -log τ := by rw [one_div, log_inv]
  calc exp A * exp (-(r * t)) = exp (A - r * t) := by rw [← exp_add]; ring_nf
    _ ≤ exp (log τ) := exp_le_exp.mpr (by linarith)
    _ = τ := exp_log hτ

/-- Soundness side of Theorem 42: a gap of `4` survives the `L/β ≤ 1` thermal excess. -/
theorem energy_bias_ge_three {Edev EG E0 L β : ℝ} (hβ : 0 < β) (hLβ : L ≤ β)
    (hdev : 4 ≤ Edev - E0) (hG : EG - E0 ≤ L / β) : 3 ≤ Edev - EG := by
  have : L / β ≤ 1 := (div_le_one hβ).mpr hLβ
  linarith

end QuantumMachineLearning.QuantumBoltzmannTraining.AuditHardnessScalar
