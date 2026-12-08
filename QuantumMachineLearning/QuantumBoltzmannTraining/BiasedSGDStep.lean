module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import QuantumMachineLearning.QuantumBoltzmannTraining.RecursiveRegularisation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# One step of SGD with a biased stochastic oracle (Lemma 40.1 of round 40, the inequality (40.2))

Research draft `round40-uniform-eps-2-learner`
(Section 2), in an abstract form. Expectations are replaced by an abstract expectation `Exp Ω`: a normalised positive linear
functional `L` on `Ω → ℝ`. A stochastic oracle is a function `ĝ : Ω → E` together with a vector `m` (its mean in the sense
`L ⟪v, ĝ⟫ = ⟪v, m⟫` for every `v`).

Proved here:

* `Exp.sub`, `Exp.const` — linearity on differences and constants.
* `young_norm` — Young's inequality `2γΛ‖u‖‖v‖ ≤ γΛ²‖u‖²/2 + 2γ‖v‖²` for `0 ≤ γ`, `0 < Λ`.
* `one_step` — the inequality (40.2): if `f` has quadratic bounds, `x*` minimises `f`, the oracle's mean is `grad x + b` with
  `‖b‖ ≤ β` and its second moment around `grad x` is at most `V²`, then after `x ↦ x − γ • ĝ`

    L‖x − γ•ĝ − x*‖² ≤ (1 − γΛ/2)‖x − x*‖² − 2γ(1 − 2γH)(f x − f x*) + 2γβ²/Λ + 2γ²V² .

  (The strong-convexity term costs `γΛ` and Young's inequality returns `γΛ/2`; a first draft of the note had `3γΛ/2`.)

Not covered: the iteration of the step (the two regimes of Lemma 40.1), the existence of the mean vector `m`, the instantiation
of `Exp` by a measure-theoretic expectation.
-/

@[expose] public section

open InnerProductSpace

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- An abstract expectation on `Ω → ℝ`: additive, homogeneous, nonnegative on nonnegative functions, normalised. -/
structure Exp (Ω : Type*) where
  L : (Ω → ℝ) → ℝ
  add : ∀ f g : Ω → ℝ, L (fun ω => f ω + g ω) = L f + L g
  smul : ∀ (a : ℝ) (f : Ω → ℝ), L (fun ω => a * f ω) = a * L f
  nonneg : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ L f
  one : L (fun _ => 1) = 1

variable {Ω : Type*}

/-- Linearity on differences. -/
theorem Exp.sub (e : Exp Ω) (f g : Ω → ℝ) : e.L (fun ω => f ω - g ω) = e.L f - e.L g := by
  have h : (fun ω => f ω - g ω) = fun ω => f ω + (-1) * g ω := by
    funext ω; ring
  rw [h, e.add, e.smul]; ring

/-- Constants. -/
theorem Exp.const (e : Exp Ω) (c : ℝ) : e.L (fun _ : Ω => c) = c := by
  have h : (fun _ : Ω => c) = fun _ : Ω => c * (1 : ℝ) := by
    funext ω; ring
  rw [h, e.smul, e.one, mul_one]

/-- Young's inequality for norms, in the form used by `one_step`. -/
theorem young_norm {E : Type*} [NormedAddCommGroup E] {γ Λ : ℝ} (hγ : 0 ≤ γ) (_hΛ : 0 < Λ) (u v : E) :
    2 * γ * Λ * (‖u‖ * ‖v‖) ≤ γ * Λ ^ 2 / 2 * ‖u‖ ^ 2 + 2 * γ * ‖v‖ ^ 2 := by
  have hs := mul_nonneg hγ (sq_nonneg (Λ * ‖u‖ - 2 * ‖v‖))
  ring_nf at hs ⊢
  linarith

/-- The one-step inequality (40.2) of Lemma 40.1. -/
theorem one_step {Ω : Type*} (e : Exp Ω) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {Λ H γ β V2 : ℝ} (qb : QuadBounds f grad Λ H)
    (hΛ : 0 < Λ) (hH : 0 < H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x m : E) (ĝ : Ω → E)
    (hmean : ∀ v, e.L (fun ω => ⟪v, ĝ ω⟫_ℝ) = ⟪v, m⟫_ℝ)
    (h2 : e.L (fun ω => ‖ĝ ω‖ ^ 2) ≤ 2 * V2 + 2 * ‖grad x‖ ^ 2)
    (hb : ‖m - grad x‖ ≤ β) (hγ : 0 ≤ γ) :
    e.L (fun ω => ‖x - γ • ĝ ω - xstar‖ ^ 2) ≤
      (1 - γ * Λ / 2) * ‖x - xstar‖ ^ 2 - 2 * γ * (1 - 2 * γ * H) * (f x - f xstar) +
        2 * γ * β ^ 2 / Λ + 2 * γ ^ 2 * V2 := by
  -- the pointwise identity
  have hpoint : ∀ ω, ‖x - γ • ĝ ω - xstar‖ ^ 2
      = ‖x - xstar‖ ^ 2 - 2 * γ * ⟪x - xstar, ĝ ω⟫_ℝ + γ ^ 2 * ‖ĝ ω‖ ^ 2 := by
    intro ω
    have h1 : x - γ • ĝ ω - xstar = (x - xstar) - γ • ĝ ω := by abel
    have h2 : ‖γ • ĝ ω‖ ^ 2 = γ ^ 2 * ‖ĝ ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h1, norm_sub_sq_real, real_inner_smul_right, h2]
    ring
  -- linearity of L
  have hL : e.L (fun ω => ‖x - γ • ĝ ω - xstar‖ ^ 2)
      = ‖x - xstar‖ ^ 2 - 2 * γ * e.L (fun ω => ⟪x - xstar, ĝ ω⟫_ℝ) + γ ^ 2 * e.L (fun ω => ‖ĝ ω‖ ^ 2) := by
    have h0 : e.L (fun ω => ‖x - γ • ĝ ω - xstar‖ ^ 2)
        = e.L (fun ω => ‖x - xstar‖ ^ 2 - 2 * γ * ⟪x - xstar, ĝ ω⟫_ℝ + γ ^ 2 * ‖ĝ ω‖ ^ 2) := by
      apply congrArg e.L
      funext ω
      exact hpoint ω
    rw [h0, e.add, e.sub, e.const, e.smul, e.smul]
  rw [hL, hmean]
  -- the pieces
  have hg0 : grad xstar = 0 := grad_eq_zero_of_min qb hH.le hmin
  have hgap : ‖grad x‖ ^ 2 ≤ 2 * H * (f x - f xstar) := norm_grad_sq_le_gap qb hH hmin x
  have hlow := (qb xstar x).1
  have hup := (qb x xstar).1
  rw [hg0] at hlow
  simp only [inner_zero_left] at hlow
  have e1 : ⟪grad x, xstar - x⟫_ℝ = -⟪grad x, x - xstar⟫_ℝ := by rw [← neg_sub, inner_neg_right]
  have e2 : ‖xstar - x‖ ^ 2 = ‖x - xstar‖ ^ 2 := by rw [norm_sub_rev]
  rw [e1, e2] at hup
  have hsc : f x - f xstar + Λ / 2 * ‖x - xstar‖ ^ 2 ≤ ⟪grad x, x - xstar⟫_ℝ := by nlinarith
  have hsum : ⟪x - xstar, m⟫_ℝ = ⟪grad x, x - xstar⟫_ℝ + ⟪x - xstar, m - grad x⟫_ℝ := by
    have h1 : ⟪x - xstar, m⟫_ℝ = ⟪x - xstar, grad x⟫_ℝ + ⟪x - xstar, m - grad x⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    rw [h1, real_inner_comm]
  rw [hsum]
  have hcs : -⟪x - xstar, m - grad x⟫_ℝ ≤ ‖x - xstar‖ * ‖m - grad x‖ :=
    le_trans (neg_le_abs _) (abs_real_inner_le_norm _ _)
  have hy := young_norm hγ hΛ (x - xstar) (m - grad x)
  have hb2 : ‖m - grad x‖ ^ 2 ≤ β ^ 2 := by nlinarith [norm_nonneg (m - grad x), norm_nonneg β]
  have hγ2 : 0 ≤ 2 * γ := by linarith
  have hA : 2 * γ * (f x - f xstar + Λ / 2 * ‖x - xstar‖ ^ 2) ≤ 2 * γ * ⟪grad x, x - xstar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hsc hγ2
  have hB : 2 * γ * (-⟪x - xstar, m - grad x⟫_ℝ) ≤ 2 * γ * (‖x - xstar‖ * ‖m - grad x‖) :=
    mul_le_mul_of_nonneg_left hcs hγ2
  have hC : γ ^ 2 * e.L (fun ω => ‖ĝ ω‖ ^ 2) ≤ γ ^ 2 * (2 * V2 + 4 * H * (f x - f xstar)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg γ)
  have hD : 2 * γ * ‖m - grad x‖ ^ 2 ≤ 2 * γ * β ^ 2 := mul_le_mul_of_nonneg_left hb2 hγ2
  -- multiply the goal by Λ > 0 so that no division by Λ remains
  apply le_of_mul_le_mul_left (a := Λ) ?_ hΛ
  simp only [mul_add, mul_sub]
  have hc : Λ * (2 * γ * β ^ 2 / Λ) = 2 * γ * β ^ 2 := by field_simp
  rw [hc]
  have hA' := mul_le_mul_of_nonneg_right hA hΛ.le
  have hB' := mul_le_mul_of_nonneg_right hB hΛ.le
  have hC' := mul_le_mul_of_nonneg_right hC hΛ.le
  have hD' := mul_le_mul_of_nonneg_right hD hΛ.le
  ring_nf at hA' hB' hC' hD' hy ⊢
  linarith

/-- The constant-step specialisation used in the first regime of Lemma 40.1 (one line of (40.3)): with `γ = 1/(4H)` the
function-value term has a nonpositive coefficient and can be dropped. -/
theorem one_step_const {Ω : Type*} (e : Exp Ω) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {Λ H β V2 : ℝ} (qb : QuadBounds f grad Λ H)
    (hΛ : 0 < Λ) (hH : 0 < H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x m : E) (ĝ : Ω → E)
    (hmean : ∀ v, e.L (fun ω => ⟪v, ĝ ω⟫_ℝ) = ⟪v, m⟫_ℝ)
    (h2 : e.L (fun ω => ‖ĝ ω‖ ^ 2) ≤ 2 * V2 + 2 * ‖grad x‖ ^ 2)
    (hb : ‖m - grad x‖ ≤ β) :
    e.L (fun ω => ‖x - (1 / (4 * H)) • ĝ ω - xstar‖ ^ 2) ≤
      (1 - Λ / (8 * H)) * ‖x - xstar‖ ^ 2 + β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2) := by
  have h := one_step (γ := 1 / (4 * H)) e qb hΛ hH hmin x m ĝ hmean h2 hb (by positivity)
  have hgap : 0 ≤ f x - f xstar := sub_nonneg.mpr (hmin x)
  have hcoef : 1 - 2 * (1 / (4 * H)) * H = 1 / 2 := by
    field_simp
    ring
  have hid : (1 - (1 / (4 * H)) * Λ / 2) * ‖x - xstar‖ ^ 2 + 2 * (1 / (4 * H)) * β ^ 2 / Λ
        + 2 * (1 / (4 * H)) ^ 2 * V2
      = (1 - Λ / (8 * H)) * ‖x - xstar‖ ^ 2 + β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2) := by
    field_simp
    ring
  have hn : 0 ≤ 2 * (1 / (4 * H)) * (1 / 2) * (f x - f xstar) := by positivity
  rw [hcoef] at h
  linarith
