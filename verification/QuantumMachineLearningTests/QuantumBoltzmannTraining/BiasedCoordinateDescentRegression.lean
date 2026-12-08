import QuantumMachineLearning.QuantumBoltzmannTraining.BiasedCoordinateDescent

/-! Strict consumer for the abstract biased Gauss–Southwell coordinate-descent guarantee of
the research draft (Theorem 9, Corollary 9a arithmetic). Each `example`
restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.BiasedCoordinateDescentRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example (L B τ g b : ℝ) (hL : 0 < L) (hb : |b| ≤ B) (hτ : 2 * B < τ) (hg : τ < |g|) :
    (-g / L) * (g - b) + L / 2 * (-g / L) ^ 2 ≤ -(τ * (τ - 2 * B) / (2 * L)) :=
  step_decrease_real L B τ g b hL hb hτ hg

example {ι : Type} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → ι → ℝ) (L B τ : ℝ)
    (hs : ∀ θ j t, f (θ + Pi.single j t) ≤ f θ + t * grad θ j + L / 2 * t ^ 2)
    (hL : 0 < L) (hτ : 2 * B < τ) (θ ĝ : ι → ℝ) (j : ι)
    (hb : |ĝ j - grad θ j| ≤ B) (hg : τ < |ĝ j|) :
    f (θ + Pi.single j (-ĝ j / L)) ≤ f θ - τ * (τ - 2 * B) / (2 * L) :=
  step_decrease hs hL hτ θ ĝ j hb hg

example {ι : Type} (g ĝ : ι → ℝ) (B τ : ℝ) (hstop : ∀ k, |ĝ k| ≤ τ)
    (hb : ∀ k, |ĝ k - g k| ≤ B) (k : ι) : |g k| ≤ τ + B :=
  abs_grad_le_of_stop hstop hb k

example {ι : Type} [DecidableEq ι] [Nonempty ι] (f : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → ι → ℝ)
    (L B τ fmin : ℝ) (R : GSRun f grad L B) (hs : CoordSmooth f grad L) (hL : 0 < L)
    (hτ : 2 * B < τ) (hmin : ∀ θ, fmin ≤ f θ) :
    ∃ r ≤ ⌊(f (R.θ 0) - fmin) / (τ * (τ - 2 * B) / (2 * L))⌋₊, ∀ k, |R.ĝ r k| ≤ τ :=
  R.exists_stop_le hs hL hτ hmin

example {ι : Type} [DecidableEq ι] (f : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → ι → ℝ)
    (L B τ fmin : ℝ) (R : GSRun f grad L B) (hs : CoordSmooth f grad L) (hL : 0 < L)
    (hτ : 2 * B < τ) (hmin : ∀ θ, fmin ≤ f θ) (U : ℕ) (hfail : ∀ s < U, ¬ R.Stops τ s) :
    (U : ℝ) * (τ * (τ - 2 * B) / (2 * L)) ≤ f (R.θ 0) - fmin :=
  R.updates_mul_le hs hL hτ hmin U hfail

example (β ε s : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hs : s ≤ ε / 6) :
    2 * (β * s) < β * (ε - s) ∧
      5 / 12 * β ^ 2 * ε ^ 2 ≤ β * (ε - s) * (β * (ε - s) - 2 * (β * s)) :=
  ledger_margin β ε s hβ hε hs

end QuantumMachineLearningTests.QuantumBoltzmannTraining.BiasedCoordinateDescentRegression
