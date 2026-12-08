import QuantumMachineLearning.QuantumBoltzmannTraining.BiasedSGDIter

/-! Strict consumer for the iteration of the biased-SGD step (the research draft, rounds 44–45, Lemma 40.1:
the two regimes, the weights, the Jensen step and the final inequality (40.1)). Each `example` restates the literal type
independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.BiasedSGDIterRegression

open QuantumMachineLearning.QuantumBoltzmannTraining
open InnerProductSpace

example {x : ℝ} (hx1 : x ≤ 1) (t : ℕ) : (1 - x) ^ t ≤ Real.exp (-(x * t)) := one_sub_pow_le_exp' hx1 t

example {Λ H β V2 γ : ℝ} {D g : ℕ → ℝ} {s : ℕ} (Dg : D (s + 1) ≤ (1 - γ * Λ / 2) * D s - 2 * γ * (1 - 2 * γ * H) * g s
    + 2 * γ * β ^ 2 / Λ + 2 * γ ^ 2 * V2) : StepAt Λ H β V2 γ D g s := Dg

example {Λ H β V2 : ℝ} {γ : ℕ → ℝ} {D g : ℕ → ℝ} (hD : ∀ s, 0 ≤ D s) (hg : ∀ s, 0 ≤ g s)
    (h : ∀ s, StepAt Λ H β V2 (γ s) D g s) : StepSeq Λ H β V2 γ D g := ⟨hD, hg, h⟩

example (D : ℕ → ℝ) {a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (k n : ℕ)
    (h : ∀ s, k ≤ s → s < k + n → D (s + 1) ≤ (1 - a) * D s + c) :
    D (k + n) ≤ (1 - a) ^ n * D k + c / a * (1 - (1 - a) ^ n) := geom_rec D ha ha1 k n h

example {Λ H β V2 : ℝ} {D g : ℕ → ℝ} {s : ℕ} (hD : 0 ≤ D s) (hg : 0 ≤ g s)
    (hs0 : StepAt Λ H β V2 (1 / (4 * H)) D g s) (hH : 0 < H) (hΛ : 0 < Λ) :
    D (s + 1) ≤ (1 - Λ / (8 * H)) * D s + β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2) :=
  StepSeq.const_step hD hg hs0 hH hΛ

example {Λ H β V2 : ℝ} {D g : ℕ → ℝ} (hD : ∀ s, 0 ≤ D s) (hg : ∀ s, 0 ≤ g s)
    (hH : 0 < H) (hΛ : 0 < Λ) (hΛH : Λ ≤ H) (hV2 : 0 ≤ V2) (n : ℕ)
    (hstep : ∀ s, 1 ≤ s → s ≤ n → StepAt Λ H β V2 (1 / (4 * H)) D g s) (hn : 24 * H / Λ ≤ (n : ℝ)) :
    D (1 + n) ≤ Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ) :=
  StepSeq.regime_one hD hg hH hΛ hΛH hV2 n hstep hn

example {Λ H β V2 : ℝ} {D g : ℕ → ℝ} {s : ℕ} (hs : StepAt Λ H β V2 (6 / (Λ * (s : ℝ))) D g s)
    (hg : 0 ≤ g s) (hΛ : 0 < Λ) (hH : 0 < H) (hs1 : 3 ≤ s) (hsH : 24 * H / Λ ≤ (s : ℝ)) :
    (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * D (s + 1) + (6 / Λ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * g s
      ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) * D s
        + (12 * β ^ 2 / Λ ^ 2) * ((s : ℝ) - 1) * ((s : ℝ) - 2)
        + (72 * V2 / Λ ^ 2) * (((s : ℝ) - 1) * ((s : ℝ) - 2)) / (s : ℝ) :=
  StepSeq.weighted_step hs hg hΛ hH hs1 hsH

example {Λ H β V2 : ℝ} {D g : ℕ → ℝ} (hD : ∀ s, 0 ≤ D s) (hg : ∀ s, 0 ≤ g s)
    (hΛ : 0 < Λ) (hH : 0 < H) (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (hs : 24 * H / Λ ≤ ((s₀ + 1 : ℕ) : ℝ))
    (hstep0 : ∀ s, s₀ + 1 ≤ s → s ≤ s₀ + n → StepAt Λ H β V2 (6 / (Λ * (s : ℝ))) D g s) :
    (6 / Λ) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) * g (s₀ + 1 + i)
      ≤ ((s₀ : ℕ) : ℝ) * (((s₀ : ℕ) : ℝ) - 1) * (((s₀ : ℕ) : ℝ) - 2) * D (s₀ + 1)
        + (12 * β ^ 2 / Λ ^ 2) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)
        + (72 * V2 / Λ ^ 2) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) / ((s₀ + 1 + i : ℕ) : ℝ) :=
  StepSeq.regime_two hD hg hΛ hH s₀ n h₀ hs hstep0

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H : ℝ}
    (qb : QuadBounds f grad Λ H) (x y : E) : Λ * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ := grad_mono qb x y

example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E} {Λ H : ℝ}
    (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ) : ConvexOn ℝ (Set.univ : Set E) f := convexOn_of_quadBounds qb hΛ

example {Ω ι : Type} (e : Exp Ω) (t : Finset ι) (F : ι → Ω → ℝ) :
    e.L (fun ω => ∑ i ∈ t, F i ω) = ∑ i ∈ t, e.L (F i) := e.finset_sum t F

example {Ω E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Exp Ω)
    {f : E → ℝ} {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ)
    (xstar : E) (x : ι → E) (t : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ t, 0 ≤ p i) (hsum : ∑ i ∈ t, p i = 1) :
    e.L (fun _ => f (∑ i ∈ t, p i • x i) - f xstar) ≤ ∑ i ∈ t, p i * e.L (fun _ => f (x i) - f xstar) :=
  jensen_weighted e qb hΛ xstar x t p hp hsum

noncomputable example (s₀ n : ℕ) :
    (∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) = W1 s₀ n := rfl

noncomputable example (s₀ n : ℕ) :
    (∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) / ((s₀ + 1 + i : ℕ) : ℝ)) =
      W2 s₀ n := rfl

noncomputable example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) (s₀ n : ℕ) :
    (∑ i ∈ Finset.range n, (((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n) • x (s₀ + 1 + i)) =
      wavg x s₀ n := rfl

example (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (hn : 0 < n) : 0 < W1 s₀ n := W1_pos s₀ n h₀ hn

example (s₀ n : ℕ) : W2 s₀ n ≤ ((s₀ + n : ℕ) : ℝ) ^ 2 := W2_le s₀ n

example (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (h2 : 2 * s₀ ≤ s₀ + n) (hS : 16 ≤ s₀ + n) :
    ((s₀ + n : ℕ) : ℝ) ^ 3 / 32 ≤ W1 s₀ n := W1_lower s₀ n h₀ h2 hS

example {Ω E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Exp Ω)
    {f : E → ℝ} {grad : E → E} {Λ H β V2 : ℝ} (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ) (hH : 0 < H)
    (hV2 : 0 ≤ V2) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x : ℕ → E) {D g : ℕ → ℝ}
    (hD : ∀ s, D s = e.L (fun _ => ‖x s - xstar‖ ^ 2)) (hg : ∀ s, g s = e.L (fun _ => f (x s) - f xstar))
    (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (hS : 16 ≤ s₀ + n) (h2 : 2 * s₀ ≤ s₀ + n)
    (hs : 24 * H / Λ ≤ ((s₀ + 1 : ℕ) : ℝ))
    (hB : ∀ s, s₀ + 1 ≤ s → s ≤ s₀ + n → StepAt Λ H β V2 (6 / (Λ * (s : ℝ))) D g s) :
    e.L (fun _ => f (wavg x s₀ n) - f xstar)
      ≤ (16 / 3 : ℝ) * Λ * ((s₀ : ℕ) : ℝ) ^ 3 * D (s₀ + 1) / ((s₀ + n : ℕ) : ℝ) ^ 3 + 2 * β ^ 2 / Λ
        + 384 * V2 / (Λ * ((s₀ + n : ℕ) : ℝ)) :=
  lemma40_weighted_average e qb hΛ hH hV2 hmin x hD hg s₀ n h₀ hS h2 hs hB

example {Ω E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Exp Ω)
    {f : E → ℝ} {grad : E → E} {Λ H β V2 : ℝ} (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ) (hH : 0 < H)
    (hΛH : Λ ≤ H) (hV2 : 0 ≤ V2) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x : ℕ → E) {D g : ℕ → ℝ}
    (hD : ∀ s, D s = e.L (fun _ => ‖x s - xstar‖ ^ 2)) (hg : ∀ s, g s = e.L (fun _ => f (x s) - f xstar))
    (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (hS : 16 ≤ s₀ + n) (h2 : 2 * s₀ ≤ s₀ + n)
    (hs : 24 * H / Λ ≤ ((s₀ : ℕ) : ℝ)) (hs' : ((s₀ : ℕ) : ℝ) ≤ 25 * H / Λ)
    (hA : ∀ s, 1 ≤ s → s ≤ s₀ → StepAt Λ H β V2 (1 / (4 * H)) D g s)
    (hB : ∀ s, s₀ + 1 ≤ s → s ≤ s₀ + n → StepAt Λ H β V2 (6 / (Λ * (s : ℝ))) D g s) :
    e.L (fun _ => f (wavg x s₀ n) - f xstar)
      ≤ 2 * β ^ 2 / Λ + 421 * V2 / (Λ * ((s₀ + n : ℕ) : ℝ))
        + ((250000 / 3 : ℝ) * Real.exp (-3) * H ^ 3 * D 1 + 333334 * H ^ 3 * β ^ 2 / Λ ^ 2)
            / (Λ ^ 2 * ((s₀ + n : ℕ) : ℝ) ^ 3) :=
  lemma40_1 e qb hΛ hH hΛH hV2 hmin x hD hg s₀ n h₀ hS h2 hs hs' hA hB

end QuantumMachineLearningTests.QuantumBoltzmannTraining.BiasedSGDIterRegression
