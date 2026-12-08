import QuantumMachineLearning.QuantumBoltzmannTraining.RecursiveRegularisation

/-! Strict consumer for the deterministic core of the recursion lemma (Lemma 40.2) and of the final-gradient
decomposition of the research draft (round 40, Theorem 54). Each `example` restates the
literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.RecursiveRegularisationRegression

open QuantumMachineLearning.QuantumBoltzmannTraining
open InnerProductSpace

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (grad : E → E) (Λ H : ℝ) :
    QuadBounds f grad Λ H ↔ ∀ x y, f x + ⟪grad x, y - x⟫_ℝ + Λ / 2 * ‖y - x‖ ^ 2 ≤ f y ∧
      f y ≤ f x + ⟪grad x, y - x⟫_ℝ + H / 2 * ‖y - x‖ ^ 2 := Iff.rfl

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H : ℝ}
    (qb : QuadBounds f grad Λ H) (hH : 0 ≤ H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) : grad xstar = 0 :=
  grad_eq_zero_of_min qb hH hmin

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H : ℝ}
    (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ) (hH : 0 ≤ H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (y : E) :
    Λ / 2 * ‖y - xstar‖ ^ 2 ≤ f y - f xstar :=
  half_mul_norm_sq_le_gap qb hΛ hH hmin y

example {E : Type} [NormedAddCommGroup E] {f : E → ℝ} {c : ℝ} (xhat xstar xstar' : E) (hmin : ∀ y, f xstar ≤ f y)
    (hmin' : ∀ y, f xstar' + c * ‖xstar' - xhat‖ ^ 2 ≤ f y + c * ‖y - xhat‖ ^ 2) :
    c * ‖xstar' - xhat‖ ^ 2 ≤ f xhat - f xstar :=
  reg_gap_le xhat xstar xstar' hmin hmin'

example {E : Type} [NormedAddCommGroup E] {ι : Type} (s : Finset ι) (w : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (a : ι → E) (p q : E) (i : ι) (hwi : 0 ≤ w i) (hwsum : ∑ j ∈ s, w j ≤ w i) :
    ∑ j ∈ s, w j * ‖p - a j‖ ≤ ∑ j ∈ s, w j * ‖q - a j‖ + w i * (2 * ‖p - a i‖ + ‖a i - q‖) :=
  weighted_drift_le s w hw a p q i hwi hwsum

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H : ℝ}
    (qb : QuadBounds f grad Λ H) (hH : 0 < H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x : E) :
    ‖grad x‖ ^ 2 ≤ 2 * H * (f x - f xstar) :=
  norm_grad_sq_le_gap qb hH hmin x

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H : ℝ}
    (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ) (hH : 0 ≤ H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x : E) :
    Λ * ‖x - xstar‖ ≤ ‖grad x‖ :=
  Lambda_mul_norm_sub_le_norm_grad qb hΛ hH hmin x

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H c : ℝ}
    (qb : QuadBounds f grad Λ H) (a : E) :
    QuadBounds (fun x => f x + c * ‖x - a‖ ^ 2) (fun x => grad x + (2 * c) • (x - a)) (Λ + 2 * c) (H + 2 * c) :=
  quadBounds_reg qb a

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type} [DecidableEq ι] {f : E → ℝ}
    {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H) (s : Finset ι) (c : ι → ℝ) (a : ι → E) :
    QuadBounds (fun x => f x + ∑ j ∈ s, c j * ‖x - a j‖ ^ 2)
      (fun x => grad x + ∑ j ∈ s, (2 * c j) • (x - a j)) (Λ + 2 * ∑ j ∈ s, c j) (H + 2 * ∑ j ∈ s, c j) :=
  quadBounds_sum_reg qb s c a

example (lam : ℝ) (k : ℕ) : recWeight lam k = 2 ^ k * lam / 2 := rfl

example {E : Type} (x0 : E) (xhat : ℕ → E) (k : ℕ) : recAnchor x0 xhat k = if k = 0 then x0 else xhat k := rfl

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H lam : ℝ}
    (qb : QuadBounds f grad Λ H) (a : ℕ → E) (t : ℕ) :
    QuadBounds (recObjective f lam a t) (recGrad grad lam a t)
      (Λ + 2 * ∑ k ∈ Finset.range (t + 1), recWeight lam k) (H + 2 * ∑ k ∈ Finset.range (t + 1), recWeight lam k) :=
  quadBounds_recObjective qb a t

example (lam : ℝ) (t : ℕ) : 2 * ∑ k ∈ Finset.range (t + 1), recWeight lam k = lam * (2 ^ (t + 1) - 1) :=
  rec_curvature lam t

example {lam : ℝ} (hlam : 0 < lam) (t : ℕ) : 2 ^ t * lam ≤ lam * (2 ^ (t + 1) - 1) :=
  two_pow_mul_le_curvature hlam t

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (grad : E → E) (lam : ℝ) (a : ℕ → E) (t : ℕ) (x : E) :
    grad x = recGrad grad lam a t x - ∑ k ∈ Finset.range (t + 1), (2 * recWeight lam k) • (x - a k) :=
  grad_sub_recGrad grad lam a t x

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (grad : E → E) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : ℕ → E) (t : ℕ) (x : E) :
    ‖grad x‖ ≤ ‖recGrad grad lam a t x‖ + ∑ k ∈ Finset.range (t + 1), 2 ^ k * lam * ‖x - a k‖ :=
  norm_grad_le_recGrad grad hlam a t x

end QuantumMachineLearningTests.QuantumBoltzmannTraining.RecursiveRegularisationRegression
