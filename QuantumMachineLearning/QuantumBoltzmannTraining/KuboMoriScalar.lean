module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# Scalar core of Theorem 25 (round 8)

Research draft `closed-loop-calibration`,
Section 6.9. In the eigenbasis of `S`, the Kubo–Mori metric has entries
`ℓ(a, b) = (log a - log b)/(a - b)` and its inverse `Ω_S` has entries `(a - b)/(log a - log b)`
(the logarithmic mean). Theorem 25 uses exactly two scalar facts about them:

* `two_mul_sub_le_add_mul_log_div` / `abs_sub_le_half_add_mul_abs_log_sub` — logarithmic mean
  `≤` arithmetic mean: `|a - b| ≤ (a + b)/2 · |log a - log b|` (Lemma 25.0(iii));
* `abs_log_sub_le_abs_sub_div_min` — `ℓ(a, b) ≤ 1/min(a, b)`, in the form
  `|log a - log b| ≤ |a - b| / min a b` (the bound `γ_{σ_v}(X) ≤ κ ‖X‖₂²` in Theorem 25).

Not formalised: the matrix statements (monotonicity of the Kubo–Mori metric under partial trace,
the Hessian identity, operator concavity of `log`) and Theorem 25 itself.
-/

@[expose] public section

open Real

namespace QuantumMachineLearning.QuantumBoltzmannTraining.KuboMoriScalar

/-- `2(x - 1) ≤ (x + 1) log x` for `x ≥ 1`. -/
theorem two_mul_sub_one_le (x : ℝ) (hx : 1 ≤ x) : 2 * (x - 1) ≤ (x + 1) * log x := by
  let φ : ℝ → ℝ := fun y ↦ (y + 1) * log y - 2 * (y - 1)
  have hderiv : ∀ y : ℝ, 0 < y →
      HasDerivAt φ (log y + (y + 1) * y⁻¹ - 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ ↦ (y + 1) * log y) (1 * log y + (y + 1) * y⁻¹) y :=
      ((hasDerivAt_id y).add_const 1).mul (hasDerivAt_log hy.ne')
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * (y - 1)) (2 * 1) y :=
      ((hasDerivAt_id y).sub_const 1).const_mul 2
    have := h1.sub h2
    convert this using 1; ring
  have hmono : MonotoneOn φ (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · intro y hy
      have hy0 : 0 < y := by simp only [Set.mem_Ici] at hy; linarith
      exact (hderiv y hy0).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 < y := by simp only [Set.mem_Ioi] at hy; linarith
      exact (hderiv y hy0).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : 0 < y := by simp only [Set.mem_Ioi] at hy; linarith
      rw [(hderiv y hy0).deriv]
      have hl := one_sub_inv_le_log_of_pos hy0
      have : (y + 1) * y⁻¹ = 1 + y⁻¹ := by field_simp
      rw [this]; linarith
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  simp only [φ, log_one, mul_zero, sub_self] at h
  linarith

/-- Logarithmic mean `≤` arithmetic mean, ordered form: for `0 < b ≤ a`,
`2(a - b) ≤ (a + b)(log a - log b)`. -/
theorem two_mul_sub_le_add_mul_log_div {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    2 * (a - b) ≤ (a + b) * (log a - log b) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  have hx : 1 ≤ a / b := (one_le_div hb).mpr hba
  have h := two_mul_sub_one_le (a / b) hx
  rw [log_div ha.ne' hb.ne'] at h
  have e1 : 2 * (a / b - 1) = 2 * (a - b) / b := by field_simp
  have e2 : (a / b + 1) * (log a - log b) = (a + b) * (log a - log b) / b := by field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right hb] at h
  exact h

/-- Logarithmic mean `≤` arithmetic mean: `|a - b| ≤ (a + b)/2 · |log a - log b|`. -/
theorem abs_sub_le_half_add_mul_abs_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |a - b| ≤ (a + b) / 2 * |log a - log b| := by
  rcases le_total b a with h | h
  · have := two_mul_sub_le_add_mul_log_div hb h
    have hl : 0 ≤ log a - log b := sub_nonneg.mpr (log_le_log hb h)
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg hl]; linarith
  · have := two_mul_sub_le_add_mul_log_div ha h
    have hl : 0 ≤ log b - log a := sub_nonneg.mpr (log_le_log ha h)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm, abs_of_nonneg hl]
    linarith

/-- `ℓ(a, b) ≤ 1 / min(a, b)`: `|log a - log b| ≤ |a - b| / min a b`. -/
theorem abs_log_sub_le_abs_sub_div_min {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |log a - log b| ≤ |a - b| / min a b := by
  have key : ∀ {x y : ℝ}, 0 < y → y ≤ x → log x - log y ≤ (x - y) / y := by
    intro x y hy hyx
    have hx : 0 < x := lt_of_lt_of_le hy hyx
    have h := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h
    have : x / y - 1 = (x - y) / y := by field_simp
    linarith
  rcases le_total b a with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (log_le_log hb h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact key hb h
  · rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (log_le_log ha h)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact key ha h

end QuantumMachineLearning.QuantumBoltzmannTraining.KuboMoriScalar
