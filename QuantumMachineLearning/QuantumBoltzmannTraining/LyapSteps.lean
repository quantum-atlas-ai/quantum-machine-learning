module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The conservative clipped step and the backward accounting (round 71, Lemmas 54.1 and 69.2)

Theorem 69.1 uses two inequalities about a single Gauss-Seidel sweep that `PotentialLyapunov` takes
as hypotheses (`decrease` and `control`). This file derives them from the learner: from the
coordinate-wise descent lemma (curvature bound `Λ`), the bias and noise bound on the reported
residual (`|Φ̂ j - g j| ≤ binf + noise`), and the off-diagonal Lipschitz bound `Λ_off`.

The setting is the real scalar one. `F` is the objective, `g z j` the `j`-th gradient component at
`z`, `Φhat z j` the reported estimate of the residual `g z j + b_j`, and

`xi z j = sign (Φhat z j) * max (|Φhat z j| - R') 0`

is the clipped conservative step: the reported residual shrunk by the bandwidth `R'`, and the
resulting coordinate move is `Δ = -xi / Λ` (`x⁺ = update x j (x j - xi / Λ)`).

* `activated_residual` (A): at an activated coordinate the sign of the move is the sign of the true
  gradient and the true gradient dominates the move plus the gap `ρ_g = R' - binf - noise`:
  `xi ^ 2 + |xi| * ρ_g ≤ |xi| * |g j|`. (`activated_mul` is the sign identity
  `xi * g j = |xi| * |g j|` behind it.)
* `step_decrease` (A'): the one-step energy decrease
  `F (update z j (z j - xi / Λ)) ≤ F z - (xi ^ 2 / 2) / Λ`. Inactive coordinates give `xi = 0` and
  do not move at all.
* `query_residual` (B): `|g z j| ≤ R' + |xi| + binf + noise` at the query point.
* `backward_scalar` (C): if the true gradient is `Λ_off`-Lipschitz in the other coordinates and the
  query point differs from the sweep start by those moves, then
  `|g x j| ≤ c + Λ_off * ∑ l, |moves l|`.
* `sweep_start_excess` (C'): summing the per-coordinate bound over the sweep and taking the maximum
  gives the backward-accounting control `E' ≤ (1 + Λ_off / Λ) * S` of Lemma 69.2, with
  `S = ∑ l, |ξ l|` the total movement of the sweep and `E'` the excess of the sweep-start gradient
  over the floor `B_g = R' + binf + noise`.

The gap `ρ_g = R' - binf - noise` enters only as **nonnegative** (`hgap : 0 ≤ ρ_g`, weakened from
`0 < ρ_g` in round 73): the sign argument of `activated_mul` needs just `binf + noise ≤ R'`
(`bias_gap_le`), and `step_decrease` needs only `ρ_g ≥ 0`. Nothing below uses the strict form.

These are the two inputs `LyapSetup69.decrease` and `LyapSetup69.control` of `PotentialLyapunov`
(with `S = ∑ l, |ξ l|`, `A = m Λ` collecting the `1 / (2 Λ)` per coordinate, and the constant term
`β₀ = B_g`). Not covered: the off-diagonal Lipschitz bound itself, the identification of `Φ̂` with
the learner's report (the linearisation and the clipping map), and the stochastic part: everything
here is deterministic, the noise enters only through `bias_le`.

The bias bound is called `binf` and not `b∞`: `∞` is a notation symbol and cannot occur in a Lean
identifier (the same restriction that forces `binf` in `FuelMachine` and `lam` for `λ`).
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- The per-step energy decrease of the conservative clipped step and the backward-accounting
control of the sweep-start excess (Lemmas 54.1 and 69.2), proved from the coordinate-wise descent
lemma, the bias and noise bounds, and the off-diagonal Lipschitz bound (round 71). -/
structure LyapStepsSetup (m : ℕ) where
  /-- The objective. -/
  F : (Fin m → ℝ) → ℝ
  /-- The gradient components. -/
  g : (Fin m → ℝ) → Fin m → ℝ
  /-- The curvature upper bound of the coordinate-wise descent lemma. -/
  Λ : ℝ
  /-- The off-diagonal Lipschitz constant of the gradient. -/
  Λ_off : ℝ
  /-- The bias bound on the reported residual. -/
  binf : ℝ
  /-- The noise bound on the reported residual. -/
  noise : ℝ
  /-- The bandwidth. -/
  R' : ℝ
  hΛ : 0 < Λ
  hΛoff : 0 ≤ Λ_off
  hb : 0 ≤ binf
  hnoise : 0 ≤ noise
  hR' : 0 < R'
  /-- The gap `ρ_g = R' - binf - noise` is nonnegative. -/
  hgap : 0 ≤ R' - binf - noise
  /-- The coordinate-wise descent lemma: moving `Δ` along coordinate `j` costs at most
  `Δ g_j + (Λ / 2) Δ ^ 2`. -/
  coord_descent : ∀ (x : Fin m → ℝ) (j : Fin m) (Δ : ℝ),
      F (Function.update x j (x j + Δ)) ≤ F x + Δ * g x j + (Λ / 2) * Δ ^ 2
  /-- The learner's reported estimate of the residual at the query point. -/
  Φhat : (Fin m → ℝ) → Fin m → ℝ
  /-- Bias and noise folded together: the report is within `binf + noise` of the truth. -/
  bias_le : ∀ z j, |Φhat z j - g z j| ≤ binf + noise

namespace LyapStepsSetup

variable {m : ℕ}

/-- The clipped conservative move: the report shrunk by the bandwidth, with its sign. -/
noncomputable def xi (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) : ℝ :=
  Real.sign (h.Φhat z j) * max (|h.Φhat z j| - h.R') 0

/-- `sign a * a = |a|` for the real sign function. -/
lemma sign_mul_self_real (a : ℝ) : Real.sign a * a = |a| := by
  rcases lt_trichotomy a 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul, abs_of_neg hneg]
  · rw [hzero, Real.sign_zero, abs_zero, mul_zero]
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]

/-- The sign of two reals whose difference is smaller than the first one agrees. -/
lemma sign_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |a|) : Real.sign a = Real.sign b := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_sub, abs_neg, abs_zero] at h
    exact absurd h (not_lt.mpr (abs_nonneg b))
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · rw [Real.sign_of_neg ha]
    have hb : b < 0 := by
      by_contra hb
      have hb0 : 0 ≤ b := le_of_not_gt hb
      rw [abs_of_neg (by linarith : a - b < 0), abs_of_neg ha] at h
      linarith
    rw [Real.sign_of_neg hb]
  · rw [Real.sign_of_pos ha]
    have hb : 0 < b := by
      by_contra hb
      have hb0 : b ≤ 0 := le_of_not_gt hb
      rw [abs_of_pos (by linarith : (0 : ℝ) < a - b), abs_of_pos ha] at h
      linarith
    rw [Real.sign_of_pos hb]

/-- The gap `binf + noise` is at most the bandwidth. -/
lemma bias_gap_le (h : LyapStepsSetup m) : h.binf + h.noise ≤ h.R' := by
  linarith [h.hgap]

/-- The size of the move is the clipped report. -/
lemma abs_xi_eq (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    |h.xi z j| = max (|h.Φhat z j| - h.R') 0 := by
  rw [xi, abs_mul, abs_of_nonneg (le_max_right (|h.Φhat z j| - h.R') 0)]
  rcases lt_trichotomy (h.Φhat z j) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, abs_neg, abs_one, one_mul]
  · rw [hzero, Real.sign_zero, abs_zero, zero_mul, max_eq_right (by linarith [h.hR'])]
  · rw [Real.sign_of_pos hpos, abs_one, one_mul]

/-- Below the bandwidth the coordinate does not move at all. -/
lemma xi_eq_zero (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m}
    (hle : |h.Φhat z j| ≤ h.R') : h.xi z j = 0 := by
  rw [xi, max_eq_right (by linarith), mul_zero]

/-- Above the bandwidth the move is the report shrunk by the bandwidth, with its sign. -/
lemma xi_eq_of_lt (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m}
    (hact : h.R' < |h.Φhat z j|) :
    h.xi z j = Real.sign (h.Φhat z j) * (|h.Φhat z j| - h.R') := by
  rw [xi, max_eq_left (by linarith)]

/-- The report is at most the bandwidth plus the size of the move. -/
lemma abs_Φhat_le (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    |h.Φhat z j| ≤ h.R' + |h.xi z j| := by
  rw [abs_xi_eq]
  by_cases hle : |h.Φhat z j| ≤ h.R'
  · rw [max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith)]
    linarith

/-- The move and the true gradient have the same sign at an activated coordinate. -/
lemma activated_mul (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m}
    (hact : h.R' < |h.Φhat z j|) :
    h.xi z j * h.g z j = |h.xi z j| * |h.g z j| := by
  have hlt : |h.Φhat z j - h.g z j| < |h.Φhat z j| :=
    lt_of_le_of_lt (h.bias_le z j) (lt_of_le_of_lt (bias_gap_le h) hact)
  have hsign : Real.sign (h.Φhat z j) = Real.sign (h.g z j) := sign_eq_of_abs_sub_lt hlt
  have hp : |h.xi z j| = |h.Φhat z j| - h.R' := by
    rw [abs_xi_eq, max_eq_left (by linarith)]
  conv_lhs => rw [xi_eq_of_lt h hact]
  rw [hp]
  calc Real.sign (h.Φhat z j) * (|h.Φhat z j| - h.R') * h.g z j
      = (|h.Φhat z j| - h.R') * (Real.sign (h.Φhat z j) * h.g z j) := by ring
    _ = (|h.Φhat z j| - h.R') * (Real.sign (h.g z j) * h.g z j) := by rw [hsign]
    _ = (|h.Φhat z j| - h.R') * |h.g z j| := by rw [sign_mul_self_real]

/-- (A) sign and magnitude of the true residual at an activated coordinate. -/
lemma activated_residual (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m}
    (hact : h.R' < |h.Φhat z j|) :
    0 < h.xi z j * h.g z j ∧
      h.xi z j ^ 2 + |h.xi z j| * (h.R' - h.binf - h.noise) ≤
        |h.xi z j| * |h.g z j| := by
  have hb : h.binf + h.noise ≤ h.R' := bias_gap_le h
  have hp : |h.xi z j| = |h.Φhat z j| - h.R' := by
    rw [abs_xi_eq, max_eq_left (by linarith)]
  have htri : |h.Φhat z j| ≤ |h.Φhat z j - h.g z j| + |h.g z j| := by
    have habs := abs_add_le (h.Φhat z j - h.g z j) (h.g z j)
    simpa using habs
  have hgb : |h.Φhat z j| - (h.binf + h.noise) ≤ |h.g z j| := by linarith [h.bias_le z j]
  have hxi_pos : 0 < |h.xi z j| := by rw [hp]; linarith
  have hmul := activated_mul h hact
  have hpos : 0 < h.xi z j * h.g z j := by
    rw [hmul]
    exact mul_pos hxi_pos (by linarith)
  refine ⟨hpos, ?_⟩
  have hmul2 : |h.xi z j| * (|h.xi z j| + (h.R' - h.binf - h.noise)) ≤
      |h.xi z j| * |h.g z j| :=
    mul_le_mul_of_nonneg_left (by linarith) hxi_pos.le
  have hexp : |h.xi z j| * (|h.xi z j| + (h.R' - h.binf - h.noise)) =
      |h.xi z j| ^ 2 + |h.xi z j| * (h.R' - h.binf - h.noise) := by ring
  have hsq : h.xi z j ^ 2 = |h.xi z j| ^ 2 := by rw [sq_abs]
  linarith [hmul2, hexp, hsq]

/-- (A') one-step decrease. -/
lemma step_decrease (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    h.F (Function.update z j (z j - h.xi z j / h.Λ)) ≤
      h.F z - (h.xi z j ^ 2 / 2) / h.Λ := by
  by_cases hle : |h.Φhat z j| ≤ h.R'
  · have hxi : h.xi z j = 0 := xi_eq_zero h hle
    rw [hxi, zero_div, sub_zero, Function.update_eq_self]
    simp
  · have hact : h.R' < |h.Φhat z j| := lt_of_not_ge hle
    have hcd := h.coord_descent z j (-(h.xi z j / h.Λ))
    have hstep : z j + -(h.xi z j / h.Λ) = z j - h.xi z j / h.Λ := by ring
    rw [hstep] at hcd
    have hmul := activated_mul h hact
    have hmag := (activated_residual h hact).2
    have hquad : (-(h.xi z j / h.Λ)) * h.g z j + (h.Λ / 2) * (-(h.xi z j / h.Λ)) ^ 2 =
        (h.xi z j ^ 2 / 2 - |h.xi z j| * |h.g z j|) / h.Λ := by
      rw [← hmul]
      have hL : h.Λ ≠ 0 := ne_of_gt h.hΛ
      field_simp
      ring
    have hfin : (h.xi z j ^ 2 / 2 - |h.xi z j| * |h.g z j|) / h.Λ ≤
        -(h.xi z j ^ 2 / 2) / h.Λ := by
      have hsq : h.xi z j ^ 2 = |h.xi z j| ^ 2 := by rw [sq_abs]
      have hρ : 0 ≤ h.R' - h.binf - h.noise := h.hgap
      have h1 : h.xi z j ^ 2 / 2 - |h.xi z j| * |h.g z j| ≤ -(h.xi z j ^ 2 / 2) := by
        nlinarith [hmag, hsq, hρ, abs_nonneg (h.xi z j)]
      have h2 : (h.xi z j ^ 2 / 2 - |h.xi z j| * |h.g z j|) * h.Λ⁻¹ ≤
          (-(h.xi z j ^ 2 / 2)) * h.Λ⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr h.hΛ.le)
      simpa [div_eq_mul_inv] using h2
    calc h.F (Function.update z j (z j - h.xi z j / h.Λ))
        ≤ h.F z + (-(h.xi z j / h.Λ)) * h.g z j +
            (h.Λ / 2) * (-(h.xi z j / h.Λ)) ^ 2 := hcd
      _ = h.F z + ((-(h.xi z j / h.Λ)) * h.g z j +
            (h.Λ / 2) * (-(h.xi z j / h.Λ)) ^ 2) := by ring
      _ = h.F z + (h.xi z j ^ 2 / 2 - |h.xi z j| * |h.g z j|) / h.Λ := by rw [hquad]
      _ ≤ h.F z + -(h.xi z j ^ 2 / 2) / h.Λ := by linarith
      _ = h.F z - (h.xi z j ^ 2 / 2) / h.Λ := by ring

/-- (B) true residual at the query point. -/
lemma query_residual (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    |h.g z j| ≤ h.R' + |h.xi z j| + h.binf + h.noise := by
  have htri : |h.g z j| ≤ |h.Φhat z j| + |h.Φhat z j - h.g z j| := by
    have habs := abs_add_le (h.g z j - h.Φhat z j) (h.Φhat z j)
    have hsub : h.g z j - h.Φhat z j + h.Φhat z j = h.g z j := by ring
    rw [hsub, abs_sub_comm (h.g z j) (h.Φhat z j)] at habs
    linarith
  linarith [htri, h.bias_le z j, abs_Φhat_le h z j]

/-- (C) scalar backward accounting. -/
lemma backward_scalar (h : LyapStepsSetup m) {x z : Fin m → ℝ} {j : Fin m}
    {moves : Fin m → ℝ} {c : ℝ}
    (hlip : |h.g z j - h.g x j| ≤ h.Λ_off * ∑ l, |moves l|)
    (hquery : h.R' + |h.xi z j| + h.binf + h.noise ≤ c) :
    |h.g x j| ≤ c + h.Λ_off * ∑ l, |moves l| := by
  have htri : |h.g x j| ≤ |h.g z j| + |h.g z j - h.g x j| := by
    have habs := abs_add_le (h.g x j - h.g z j) (h.g z j)
    have hsub : h.g x j - h.g z j + h.g z j = h.g x j := by ring
    rw [hsub, abs_sub_comm (h.g x j) (h.g z j)] at habs
    linarith
  linarith [htri, hlip, hquery, query_residual h z j]

/-- (C') sweep-start excess controlled by the same sweep's movement: `E' ≤ (1 + Λ_off/Λ)·S`. -/
lemma sweep_start_excess (h : LyapStepsSetup m) (hm : 0 < m) {x : Fin m → ℝ}
    {ξ : Fin m → ℝ} {B_g : ℝ}
    (hper : ∀ j, |h.g x j| ≤ B_g + |ξ j| + (h.Λ_off / h.Λ) * ∑ l, |ξ l|) :
    (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j => max (|h.g x j| - B_g) 0) ≤
      (1 + h.Λ_off / h.Λ) * ∑ l, |ξ l| := by
  refine Finset.sup'_le ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun j => max (|h.g x j| - B_g) 0) ?_
  intro j _
  have hS : 0 ≤ ∑ l, |ξ l| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hsingle : |ξ j| ≤ ∑ l, |ξ l| :=
    Finset.single_le_sum (f := fun l => |ξ l|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hcoef : 0 ≤ h.Λ_off / h.Λ := div_nonneg h.hΛoff h.hΛ.le
  have hone : 0 ≤ 1 + h.Λ_off / h.Λ := by linarith
  have h1 : |h.g x j| - B_g ≤ |ξ j| + (h.Λ_off / h.Λ) * ∑ l, |ξ l| := by linarith [hper j]
  have h2 : |ξ j| + (h.Λ_off / h.Λ) * ∑ l, |ξ l| ≤
      (1 + h.Λ_off / h.Λ) * ∑ l, |ξ l| := by
    have hexp : (1 + h.Λ_off / h.Λ) * ∑ l, |ξ l| =
        ∑ l, |ξ l| + (h.Λ_off / h.Λ) * ∑ l, |ξ l| := by ring
    linarith
  exact max_le (by linarith) (mul_nonneg hone hS)

end LyapStepsSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
