import QuantumMachineLearning.QuantumBoltzmannTraining.ClassicalCoordinateDescent

/-! Strict consumer for Theorem 9 in the commuting case (the research draft):
Hoeffding-based coordinate smoothness, the initial gap, and the end-to-end GS-CD moment
guarantee. Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.ClassicalCoordinateDescentRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example {X : Type} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (c : X → ℝ) (M : ℝ) (hM : 0 < M) (hc : ∀ x, |c x| ≤ M) (t : ℝ) :
    ∑ x, p x * Real.exp (t * c x) ≤ Real.exp (t * ∑ x, p x * c x + M ^ 2 * t ^ 2 / 2) :=
  sum_mul_exp_le p hp hp1 c M hM hc t

example {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Nonempty X] (q : X → ℝ)
    (hq1 : ∑ x, q x = 1) (φ : ι → X → ℝ) (h0 : X → ℝ) (M : ℝ) (hM : 0 < M)
    (hφ : ∀ j x, |φ j x| ≤ M) (θ : ι → ℝ) (j : ι) (t : ℝ) :
    kl q (gibbs (energy φ h0 (θ + Pi.single j t))) ≤
      kl q (gibbs (energy φ h0 θ)) +
        t * (expect q (φ j) - expect (gibbs (energy φ h0 θ)) (φ j)) + M ^ 2 / 2 * t ^ 2 :=
  klLoss_coordSmooth q hq1 φ h0 M hM hφ θ j t

example {X ι : Type} [Fintype X] [Fintype ι] [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (φ : ι → X → ℝ) :
    kl q (gibbs (energy φ (fun _ => 0) 0)) ≤ Real.log (Fintype.card X) :=
  klLoss_zero_le_log_card q hq hq1 φ

example {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] [Nonempty X] [Nonempty ι]
    (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) (φ : ι → X → ℝ) (h0 : X → ℝ)
    (M B τ : ℝ) (hM : 0 < M) (hφ : ∀ j x, |φ j x| ≤ M) (hτ : 2 * B < τ)
    (R : GSRun (klLoss q φ h0) (klGrad q φ h0) (M ^ 2) B) :
    ∃ r ≤ ⌊kl q (gibbs (energy φ h0 (R.θ 0))) / (τ * (τ - 2 * B) / (2 * M ^ 2))⌋₊,
      (∀ k, |R.ĝ r k| ≤ τ) ∧
        ∀ j, |expect q (φ j) - expect (gibbs (energy φ h0 (R.θ r))) (φ j)| ≤ τ + B :=
  gs_moment_guarantee q hq hq1 φ h0 M B τ hM hφ hτ R

end QuantumMachineLearningTests.QuantumBoltzmannTraining.ClassicalCoordinateDescentRegression
