module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!

# Recursive regularisation: the deterministic core of Lemma 40.2 and of the final-gradient decomposition

Research draft `round40-uniform-eps-2-learner`
(Section 3), in an abstract form over a real inner product space.

Setting: `f : E → ℝ` with a "gradient" `grad : E → E` that obeys first-order quadratic bounds `QuadBounds f grad Λ H`:
the tangent quadratic at every point is a lower bound with curvature `Λ` and an upper bound with curvature `H`.

Proved here (deterministic statements; the expectations of Lemma 40.2 and of (40.6)–(40.8) are taken afterwards in the draft):

* `grad_eq_zero_of_min`, `half_mul_norm_sq_le_gap` — Lemma 40.2 (a): the gradient vanishes at a minimiser and
  `Λ / 2 ‖y - x*‖² ≤ f y - f x*`.
* `reg_gap_le` — Lemma 40.2 (b): for `f' = f + c ‖· - x̂‖²` with minimiser `x*'`, `c ‖x*' - x̂‖² ≤ f x̂ - f x*`.
* `weighted_drift_le` — Lemma 40.2 (c), one step: `Σ w j ‖p - a j‖ ≤ Σ w j ‖q - a j‖ + w i (2 ‖p - a i‖ + ‖a i - q‖)`
  when `Σ w ≤ w i` and the weights are nonnegative.
* `norm_grad_sq_le_gap` — smoothness: `‖grad x‖² ≤ 2 H (f x - f x*)`.
* `Lambda_mul_norm_sub_le_norm_grad` — strong convexity: `Λ ‖x - x*‖ ≤ ‖grad x‖` when `Λ ≤ H`.
* `quadBounds_reg`, `quadBounds_sum_reg` — the quadratic bounds pass to regularised objectives with their explicit
  gradients `grad x + 2 c • (x - a)` and `grad x + Σ 2 c j • (x - a j)`.
* `recWeight`, `recAnchor`, `recObjective`, `recGrad`, `quadBounds_recObjective`, `rec_curvature`,
  `two_pow_mul_le_curvature`, `grad_sub_recGrad`, `norm_grad_le_recGrad` — the objectives of the recursion
  `F t x = f x + Σ_{k ≤ t} 2 ^ k λ / 2 ‖x - a k‖²` (anchor `a 0 = x₀`, `a k = x̂ k` for `k ≥ 1`, so the weight of `x̂ k`
  is `2 ^ (k-1) λ`) carry the bounds with curvature `Λ + λ (2 ^ (t + 1) - 1)`, at least `Λ + 2 ^ t λ`; the identity (40.6)
  `grad x = F's gradient - Σ 2 ^ k λ • (x - a k)` and its norm bound.

Not covered: the stochastic Lemma 40.1, the expectation steps, the budget arithmetic of Theorem 54, Theorem 55.
-/

@[expose] public section

open InnerProductSpace

namespace QuantumMachineLearning.QuantumBoltzmannTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order quadratic bounds relative to `grad`: the tangent quadratic at `x` is a lower bound of `f` with
curvature `Λ` and an upper bound with curvature `H`. -/
def QuadBounds (f : E → ℝ) (grad : E → E) (Λ H : ℝ) : Prop :=
  ∀ x y, f x + ⟪grad x, y - x⟫_ℝ + Λ / 2 * ‖y - x‖ ^ 2 ≤ f y ∧
    f y ≤ f x + ⟪grad x, y - x⟫_ℝ + H / 2 * ‖y - x‖ ^ 2

/-- Lemma 40.2 (a), first half: the gradient vanishes at a minimiser (upper bound along a small step down the gradient). -/
theorem grad_eq_zero_of_min {f : E → ℝ} {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H)
    (hH : 0 ≤ H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) : grad xstar = 0 := by
  by_contra hg
  have hg2 : 0 < ‖grad xstar‖ ^ 2 := by
    have : grad xstar ≠ 0 := hg
    positivity
  have hup := (qb xstar (xstar + -(1 / (H + 1)) • grad xstar)).2
  have hmin' := hmin (xstar + -(1 / (H + 1)) • grad xstar)
  have e1 : xstar + -(1 / (H + 1)) • grad xstar - xstar = -(1 / (H + 1)) • grad xstar := by simp
  have e2 : ⟪grad xstar, -(1 / (H + 1)) • grad xstar⟫_ℝ = -(1 / (H + 1)) * ‖grad xstar‖ ^ 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e3 : ‖-(1 / (H + 1)) • grad xstar‖ ^ 2 = (1 / (H + 1)) ^ 2 * ‖grad xstar‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
  have e4 : H / 2 * ((1 / (H + 1)) ^ 2 * ‖grad xstar‖ ^ 2) = (H / (2 * (H + 1))) * ((1 / (H + 1)) * ‖grad xstar‖ ^ 2) := by
    field_simp
  rw [e1, e2, e3, e4] at hup
  have hpos : 0 < (1 / (H + 1)) * ‖grad xstar‖ ^ 2 := by positivity
  have hX : H / (2 * (H + 1)) < 1 :=
    (div_lt_iff₀ (show (0 : ℝ) < 2 * (H + 1) by linarith)).mpr (by linarith)
  have key := mul_pos (sub_pos.mpr hX) hpos
  nlinarith

/-- Lemma 40.2 (a): the squared distance to a minimiser is at most `2 / Λ` times the function gap. -/
theorem half_mul_norm_sq_le_gap {f : E → ℝ} {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H)
    (_hΛ : 0 < Λ) (hH : 0 ≤ H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (y : E) :
    Λ / 2 * ‖y - xstar‖ ^ 2 ≤ f y - f xstar := by
  have hg : grad xstar = 0 := grad_eq_zero_of_min qb hH hmin
  have h := (qb xstar y).1
  rw [hg] at h
  simp only [inner_zero_left] at h
  linarith

omit [InnerProductSpace ℝ E] in
/-- Lemma 40.2 (b): for the objective `f + c ‖· - x̂‖²` with minimiser `x*'`,
`c ‖x*' - x̂‖² ≤ f x̂ - f x*`. -/
theorem reg_gap_le {f : E → ℝ} {c : ℝ} (xhat xstar xstar' : E)
    (hmin : ∀ y, f xstar ≤ f y)
    (hmin' : ∀ y, f xstar' + c * ‖xstar' - xhat‖ ^ 2 ≤ f y + c * ‖y - xhat‖ ^ 2) :
    c * ‖xstar' - xhat‖ ^ 2 ≤ f xhat - f xstar := by
  have h0 : ‖xhat - xhat‖ ^ 2 = 0 := by simp
  have h1 := hmin' xhat
  have h2 := hmin xstar'
  rw [h0, mul_zero, add_zero] at h1
  linarith

omit [InnerProductSpace ℝ E] in
/-- Lemma 40.2 (c), one step of the weighted drift. -/
theorem weighted_drift_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (a : ι → E)
    (p q : E) (i : ι) (hwi : 0 ≤ w i) (hwsum : ∑ j ∈ s, w j ≤ w i) :
    ∑ j ∈ s, w j * ‖p - a j‖ ≤ ∑ j ∈ s, w j * ‖q - a j‖ + w i * (2 * ‖p - a i‖ + ‖a i - q‖) := by
  have hterm : ∀ j ∈ s, w j * ‖p - a j‖ ≤ w j * ‖q - a j‖ + w j * (‖p - a i‖ + ‖a i - q‖) := by
    intro j hj
    have h1 : ‖p - a j‖ ≤ ‖q - a j‖ + ‖p - q‖ := by
      calc ‖p - a j‖ = ‖(q - a j) + (p - q)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖p - q‖ ≤ ‖p - a i‖ + ‖a i - q‖ := by
      calc ‖p - q‖ = ‖(p - a i) + (a i - q)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    calc w j * ‖p - a j‖ ≤ w j * (‖q - a j‖ + (‖p - a i‖ + ‖a i - q‖)) :=
          mul_le_mul_of_nonneg_left (by linarith) (hw j hj)
      _ = w j * ‖q - a j‖ + w j * (‖p - a i‖ + ‖a i - q‖) := by ring
  calc ∑ j ∈ s, w j * ‖p - a j‖ ≤ ∑ j ∈ s, (w j * ‖q - a j‖ + w j * (‖p - a i‖ + ‖a i - q‖)) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ s, w j * ‖q - a j‖) + (∑ j ∈ s, w j) * (‖p - a i‖ + ‖a i - q‖) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ (∑ j ∈ s, w j * ‖q - a j‖) + w i * (‖p - a i‖ + ‖a i - q‖) := by
        have h := mul_le_mul_of_nonneg_right hwsum
          (add_nonneg (norm_nonneg (p - a i)) (norm_nonneg (a i - q)))
        linarith
    _ ≤ (∑ j ∈ s, w j * ‖q - a j‖) + w i * (2 * ‖p - a i‖ + ‖a i - q‖) := by
        have h := mul_le_mul_of_nonneg_left
          (show ‖p - a i‖ + ‖a i - q‖ ≤ 2 * ‖p - a i‖ + ‖a i - q‖ by linarith [norm_nonneg (p - a i)]) hwi
        linarith

/-- Smoothness: `‖grad x‖² ≤ 2 H (f x - f x*)` at a minimiser. -/
theorem norm_grad_sq_le_gap {f : E → ℝ} {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H)
    (hH : 0 < H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x : E) :
    ‖grad x‖ ^ 2 ≤ 2 * H * (f x - f xstar) := by
  have hy := (qb x (x + -(H⁻¹) • grad x)).2
  have hminy := hmin (x + -(H⁻¹) • grad x)
  have e1 : x + -(H⁻¹) • grad x - x = -(H⁻¹) • grad x := by simp
  have e2 : ⟪grad x, -(H⁻¹) • grad x⟫_ℝ = -(H⁻¹ * ‖grad x‖ ^ 2) := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have e3 : ‖-(H⁻¹) • grad x‖ ^ 2 = H⁻¹ ^ 2 * ‖grad x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, inv_pow]
  have e4 : H / 2 * (H⁻¹ ^ 2 * ‖grad x‖ ^ 2) = H⁻¹ / 2 * ‖grad x‖ ^ 2 := by
    field_simp
  rw [e1, e2, e3, e4] at hy
  have key : H⁻¹ / 2 * ‖grad x‖ ^ 2 ≤ f x - f xstar := by linarith
  have hmul := mul_le_mul_of_nonneg_right key (show 0 ≤ 2 * H by positivity)
  have e5 : 2 * H * (H⁻¹ / 2) = 1 := by field_simp
  nlinarith

/-- Strong convexity: `Λ ‖x - x*‖ ≤ ‖grad x‖`. -/
theorem Lambda_mul_norm_sub_le_norm_grad {f : E → ℝ} {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H)
    (_hΛ : 0 < Λ) (hH : 0 ≤ H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x : E) :
    Λ * ‖x - xstar‖ ≤ ‖grad x‖ := by
  have hg : grad xstar = 0 := grad_eq_zero_of_min qb hH hmin
  have hlow := (qb xstar x).1
  have hup := (qb x xstar).1
  rw [hg] at hlow
  simp only [inner_zero_left] at hlow
  have e1 : ⟪grad x, xstar - x⟫_ℝ = -⟪grad x, x - xstar⟫_ℝ := by
    rw [← neg_sub, inner_neg_right]
  have e2 : ‖xstar - x‖ ^ 2 = ‖x - xstar‖ ^ 2 := by rw [norm_sub_rev]
  rw [e1, e2] at hup
  have hcs : ⟪grad x, x - xstar⟫_ℝ ≤ ‖grad x‖ * ‖x - xstar‖ :=
    le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
  have hprod : Λ * ‖x - xstar‖ ^ 2 ≤ ⟪grad x, x - xstar⟫_ℝ := by nlinarith [sq_nonneg ‖x - xstar‖]
  by_cases hx : ‖x - xstar‖ = 0
  · rw [hx]; simp
  · have hxpos : 0 < ‖x - xstar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hle : (Λ * ‖x - xstar‖) * ‖x - xstar‖ ≤ ‖grad x‖ * ‖x - xstar‖ := by
      have := mul_le_mul_of_nonneg_right hprod hxpos.le
      nlinarith
    exact le_of_mul_le_mul_right hle hxpos

/-- The quadratic bounds pass to a regularised objective with its explicit gradient. -/
theorem quadBounds_reg {f : E → ℝ} {grad : E → E} {Λ H c : ℝ} (qb : QuadBounds f grad Λ H) (a : E) :
    QuadBounds (fun x => f x + c * ‖x - a‖ ^ 2)
      (fun x => grad x + (2 * c) • (x - a)) (Λ + 2 * c) (H + 2 * c) := by
  intro x y
  obtain ⟨hl, hu⟩ := qb x y
  have hkey : ∀ K : ℝ, f x + c * ‖x - a‖ ^ 2 + ⟪grad x + (2 * c) • (x - a), y - x⟫_ℝ + (K + 2 * c) / 2 * ‖y - x‖ ^ 2
      = (f x + ⟪grad x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2) + c * ‖y - a‖ ^ 2 := by
    intro K
    have hn : ‖y - a‖ ^ 2 = ‖x - a‖ ^ 2 + 2 * ⟪x - a, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      have h := norm_add_sq_real (x - a) (y - x)
      rw [show (x - a) + (y - x) = y - a by abel] at h
      exact h
    rw [inner_add_left, real_inner_smul_left, hn]
    ring
  constructor
  · have hK := hkey Λ
    dsimp only at hK ⊢
    nlinarith
  · have hK := hkey H
    dsimp only at hK ⊢
    nlinarith

/-- The quadratic bounds pass to a sum of regularisers (no sign assumption on the weights). -/
theorem quadBounds_sum_reg {ι : Type*} [DecidableEq ι] {f : E → ℝ} {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H)
    (s : Finset ι) (c : ι → ℝ) (a : ι → E) :
    QuadBounds (fun x => f x + ∑ j ∈ s, c j * ‖x - a j‖ ^ 2)
      (fun x => grad x + ∑ j ∈ s, (2 * c j) • (x - a j)) (Λ + 2 * ∑ j ∈ s, c j) (H + 2 * ∑ j ∈ s, c j) := by
  have main : ∀ s : Finset ι, QuadBounds (fun x => f x + ∑ j ∈ s, c j * ‖x - a j‖ ^ 2)
      (fun x => grad x + ∑ j ∈ s, (2 * c j) • (x - a j)) (Λ + 2 * ∑ j ∈ s, c j) (H + 2 * ∑ j ∈ s, c j) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        intro x y
        obtain ⟨hl, hu⟩ := qb x y
        simp only [Finset.sum_empty, add_zero]
        constructor <;> linarith
    | insert i s hi ih =>
        intro x y
        have h := quadBounds_reg (c := c i) ih (a i) x y
        simp only [Finset.sum_insert hi, inner_add_left, real_inner_smul_left] at h ⊢
        constructor <;> nlinarith [h.1, h.2]
  exact main s

/-- The weights of the recursion: `2 ^ k λ / 2` (the draft's `2 ^ (k-1) λ` for the point `x̂ k`, `k ≥ 1`). -/
noncomputable def recWeight (lam : ℝ) (k : ℕ) : ℝ := 2 ^ k * lam / 2

/-- The anchors of the recursion: `a 0 = x₀`, `a k = x̂ k` for `k ≥ 1`. -/
def recAnchor (x0 : E) (xhat : ℕ → E) (k : ℕ) : E := if k = 0 then x0 else xhat k

/-- The regularised objective of the recursion at stage `t`. -/
noncomputable def recObjective (f : E → ℝ) (lam : ℝ) (a : ℕ → E) (t : ℕ) (x : E) : ℝ :=
  f x + ∑ k ∈ Finset.range (t + 1), recWeight lam k * ‖x - a k‖ ^ 2

/-- The gradient of `recObjective`. -/
noncomputable def recGrad (grad : E → E) (lam : ℝ) (a : ℕ → E) (t : ℕ) (x : E) : E :=
  grad x + ∑ k ∈ Finset.range (t + 1), (2 * recWeight lam k) • (x - a k)

/-- The quadratic bounds pass to the regularised objectives of the recursion. -/
theorem quadBounds_recObjective {f : E → ℝ} {grad : E → E} {Λ H lam : ℝ} (qb : QuadBounds f grad Λ H)
    (a : ℕ → E) (t : ℕ) :
    QuadBounds (recObjective f lam a t) (recGrad grad lam a t)
      (Λ + 2 * ∑ k ∈ Finset.range (t + 1), recWeight lam k) (H + 2 * ∑ k ∈ Finset.range (t + 1), recWeight lam k) :=
  quadBounds_sum_reg qb (Finset.range (t + 1)) (recWeight lam) a

/-- The curvature added by the regularisers of stage `t` is `λ (2 ^ (t + 1) - 1)`. -/
theorem rec_curvature (lam : ℝ) (t : ℕ) :
    2 * ∑ k ∈ Finset.range (t + 1), recWeight lam k = lam * (2 ^ (t + 1) - 1) := by
  have hgeom : (∑ k ∈ Finset.range (t + 1), (2 : ℝ) ^ k) = 2 ^ (t + 1) - 1 := by
    induction t with
    | zero => norm_num
    | succ t ih => rw [Finset.sum_range_succ, ih]; ring
  simp only [recWeight]
  rw [← Finset.sum_div, ← Finset.sum_mul, hgeom]
  ring

/-- With `0 < λ` the curvature of stage `t` is at least `2 ^ t λ`. -/
theorem two_pow_mul_le_curvature {lam : ℝ} (hlam : 0 < lam) (t : ℕ) :
    2 ^ t * lam ≤ lam * (2 ^ (t + 1) - 1) := by
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast (Nat.one_le_two_pow : (1 : ℕ) ≤ 2 ^ t)
  have h2 : (2 : ℝ) ^ (t + 1) = 2 * 2 ^ t := by ring
  rw [h2]
  nlinarith

/-- The identity (40.6): the gradient of `f` is the gradient of the stage-`t` objective minus the regulariser terms. -/
theorem grad_sub_recGrad (grad : E → E) (lam : ℝ) (a : ℕ → E) (t : ℕ) (x : E) :
    grad x = recGrad grad lam a t x - ∑ k ∈ Finset.range (t + 1), (2 * recWeight lam k) • (x - a k) := by
  simp only [recGrad]
  abel

/-- (40.6) as a norm bound: `‖grad x‖ ≤ ‖recGrad x‖ + Σ 2 ^ k λ ‖x - a k‖` when `0 ≤ λ`. -/
theorem norm_grad_le_recGrad (grad : E → E) {lam : ℝ} (hlam : 0 ≤ lam) (a : ℕ → E) (t : ℕ) (x : E) :
    ‖grad x‖ ≤ ‖recGrad grad lam a t x‖ + ∑ k ∈ Finset.range (t + 1), 2 ^ k * lam * ‖x - a k‖ := by
  rw [grad_sub_recGrad grad lam a t x]
  calc ‖recGrad grad lam a t x - ∑ k ∈ Finset.range (t + 1), (2 * recWeight lam k) • (x - a k)‖
      ≤ ‖recGrad grad lam a t x‖ + ‖∑ k ∈ Finset.range (t + 1), (2 * recWeight lam k) • (x - a k)‖ :=
        norm_sub_le _ _
    _ ≤ ‖recGrad grad lam a t x‖ + ∑ k ∈ Finset.range (t + 1), ‖(2 * recWeight lam k) • (x - a k)‖ := by
        have h := norm_sum_le (Finset.range (t + 1)) (fun k => (2 * recWeight lam k) • (x - a k))
        linarith
    _ = ‖recGrad grad lam a t x‖ + ∑ k ∈ Finset.range (t + 1), 2 ^ k * lam * ‖x - a k‖ := by
        apply congrArg (fun z => ‖recGrad grad lam a t x‖ + z)
        apply Finset.sum_congr rfl
        intro k _
        have h2 : 0 ≤ 2 * (2 ^ (k : ℕ) * lam / 2) := by positivity
        rw [recWeight, norm_smul, Real.norm_eq_abs, abs_of_nonneg h2]
        ring
