import QuantumMachineLearning.QuantumBoltzmannTraining.BiasedSGDStep

/-! Strict consumer for the one-step inequality of biased SGD (the research draft, round 40/43,
Lemma 40.1 (40.2) and its constant-step specialisation). Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.BiasedSGDStepRegression

open QuantumMachineLearning.QuantumBoltzmannTraining
open InnerProductSpace

example {Ω : Type} (L : (Ω → ℝ) → ℝ) (add : ∀ f g : Ω → ℝ, L (fun ω => f ω + g ω) = L f + L g)
    (smul : ∀ (a : ℝ) (f : Ω → ℝ), L (fun ω => a * f ω) = a * L f)
    (nonneg : ∀ f : Ω → ℝ, (∀ ω, 0 ≤ f ω) → 0 ≤ L f) (one : L (fun _ => 1) = 1) : Exp Ω :=
  { L, add, smul, nonneg, one }

example {Ω : Type} (e : Exp Ω) (f g : Ω → ℝ) : e.L (fun ω => f ω - g ω) = e.L f - e.L g := e.sub f g

example {Ω : Type} (e : Exp Ω) (c : ℝ) : e.L (fun _ : Ω => c) = c := e.const c

example {E : Type} [NormedAddCommGroup E] {γ Λ : ℝ} (hγ : 0 ≤ γ) (hΛ : 0 < Λ) (u v : E) :
    2 * γ * Λ * (‖u‖ * ‖v‖) ≤ γ * Λ ^ 2 / 2 * ‖u‖ ^ 2 + 2 * γ * ‖v‖ ^ 2 :=
  young_norm hγ hΛ u v

example {Ω E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Exp Ω)
    {f : E → ℝ} {grad : E → E} {Λ H γ β V2 : ℝ} (qb : QuadBounds f grad Λ H)
    (hΛ : 0 < Λ) (hH : 0 < H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x m : E) (ĝ : Ω → E)
    (hmean : ∀ v, e.L (fun ω => ⟪v, ĝ ω⟫_ℝ) = ⟪v, m⟫_ℝ)
    (h2 : e.L (fun ω => ‖ĝ ω‖ ^ 2) ≤ 2 * V2 + 2 * ‖grad x‖ ^ 2)
    (hb : ‖m - grad x‖ ≤ β) (hγ : 0 ≤ γ) :
    e.L (fun ω => ‖x - γ • ĝ ω - xstar‖ ^ 2) ≤
      (1 - γ * Λ / 2) * ‖x - xstar‖ ^ 2 - 2 * γ * (1 - 2 * γ * H) * (f x - f xstar) +
        2 * γ * β ^ 2 / Λ + 2 * γ ^ 2 * V2 :=
  one_step e qb hΛ hH hmin x m ĝ hmean h2 hb hγ

example {Ω E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Exp Ω)
    {f : E → ℝ} {grad : E → E} {Λ H β V2 : ℝ} (qb : QuadBounds f grad Λ H)
    (hΛ : 0 < Λ) (hH : 0 < H) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x m : E) (ĝ : Ω → E)
    (hmean : ∀ v, e.L (fun ω => ⟪v, ĝ ω⟫_ℝ) = ⟪v, m⟫_ℝ)
    (h2 : e.L (fun ω => ‖ĝ ω‖ ^ 2) ≤ 2 * V2 + 2 * ‖grad x‖ ^ 2)
    (hb : ‖m - grad x‖ ≤ β) :
    e.L (fun ω => ‖x - (1 / (4 * H)) • ĝ ω - xstar‖ ^ 2) ≤
      (1 - Λ / (8 * H)) * ‖x - xstar‖ ^ 2 + β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2) :=
  one_step_const e qb hΛ hH hmin x m ĝ hmean h2 hb

end QuantumMachineLearningTests.QuantumBoltzmannTraining.BiasedSGDStepRegression
