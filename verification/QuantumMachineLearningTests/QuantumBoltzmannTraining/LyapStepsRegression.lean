import QuantumMachineLearning.QuantumBoltzmannTraining.LyapSteps

/-! Strict consumer for the conservative clipped step and the backward accounting
(the research draft, round 71): every declaration of `LyapSteps`.

* The setup `LyapStepsSetup` (objective `F`, gradient components `g`, curvature `Λ`, off-diagonal
  Lipschitz constant `Λ_off`, bias `binf`, noise `noise`, bandwidth `R'`, the coordinate-wise
  descent lemma `coord_descent`, the reported residual `Φhat` and the bias-and-noise bound
  `bias_le`), and the clipped move `xi`.
* The gap lemma `bias_gap_le` (`b∞ + noise ≤ R′`, from `hgap : 0 ≤ R′ - b∞ - noise`), the sign
  lemmas `sign_mul_self_real` and `sign_eq_of_abs_sub_lt`, the sign identity
  `activated_mul`, the sign-and-magnitude lemma `activated_residual` (A), the one-step decrease
  `step_decrease` (A'), the query bound `query_residual` (B), the scalar backward accounting
  `backward_scalar` (C), and the maximum form `sweep_start_excess` (C').

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapStepsRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

variable {m : ℕ}

example (F : (Fin m → ℝ) → ℝ) (g : (Fin m → ℝ) → Fin m → ℝ) (Λ Λ_off binf noise R' : ℝ)
    (hΛ : 0 < Λ) (hΛoff : 0 ≤ Λ_off) (hb : 0 ≤ binf) (hnoise : 0 ≤ noise) (hR' : 0 < R')
    (hgap : 0 ≤ R' - binf - noise)
    (coord_descent : ∀ (x : Fin m → ℝ) (j : Fin m) (Δ : ℝ),
      F (Function.update x j (x j + Δ)) ≤ F x + Δ * g x j + (Λ / 2) * Δ ^ 2)
    (Φhat : (Fin m → ℝ) → Fin m → ℝ)
    (bias_le : ∀ z j, |Φhat z j - g z j| ≤ binf + noise) : LyapStepsSetup m :=
  { F, g, Λ, Λ_off, binf, noise, R', hΛ, hΛoff, hb, hnoise, hR', hgap, coord_descent, Φhat,
    bias_le }

example (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    h.xi z j = Real.sign (h.Φhat z j) * max (|h.Φhat z j| - h.R') 0 := rfl

example (a : ℝ) : Real.sign a * a = |a| := LyapStepsSetup.sign_mul_self_real a

example {a b : ℝ} (h : |a - b| < |a|) : Real.sign a = Real.sign b :=
  LyapStepsSetup.sign_eq_of_abs_sub_lt h

example (h : LyapStepsSetup m) : h.binf + h.noise ≤ h.R' := h.bias_gap_le

example (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    |h.xi z j| = max (|h.Φhat z j| - h.R') 0 := h.abs_xi_eq z j

example (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m} (hle : |h.Φhat z j| ≤ h.R') :
    h.xi z j = 0 := h.xi_eq_zero hle

example (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m} (hact : h.R' < |h.Φhat z j|) :
    h.xi z j = Real.sign (h.Φhat z j) * (|h.Φhat z j| - h.R') := h.xi_eq_of_lt hact

example (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    |h.Φhat z j| ≤ h.R' + |h.xi z j| := h.abs_Φhat_le z j

example (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m} (hact : h.R' < |h.Φhat z j|) :
    h.xi z j * h.g z j = |h.xi z j| * |h.g z j| := h.activated_mul hact

example (h : LyapStepsSetup m) {z : Fin m → ℝ} {j : Fin m} (hact : h.R' < |h.Φhat z j|) :
    0 < h.xi z j * h.g z j ∧
      h.xi z j ^ 2 + |h.xi z j| * (h.R' - h.binf - h.noise) ≤
        |h.xi z j| * |h.g z j| := h.activated_residual hact

example (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    h.F (Function.update z j (z j - h.xi z j / h.Λ)) ≤
      h.F z - (h.xi z j ^ 2 / 2) / h.Λ := h.step_decrease z j

example (h : LyapStepsSetup m) (z : Fin m → ℝ) (j : Fin m) :
    |h.g z j| ≤ h.R' + |h.xi z j| + h.binf + h.noise := h.query_residual z j

example (h : LyapStepsSetup m) {x z : Fin m → ℝ} {j : Fin m} {moves : Fin m → ℝ} {c : ℝ}
    (hlip : |h.g z j - h.g x j| ≤ h.Λ_off * ∑ l, |moves l|)
    (hquery : h.R' + |h.xi z j| + h.binf + h.noise ≤ c) :
    |h.g x j| ≤ c + h.Λ_off * ∑ l, |moves l| := h.backward_scalar hlip hquery

example (h : LyapStepsSetup m) (hm : 0 < m) {x : Fin m → ℝ} {ξ : Fin m → ℝ} {B_g : ℝ}
    (hper : ∀ j, |h.g x j| ≤ B_g + |ξ j| + (h.Λ_off / h.Λ) * ∑ l, |ξ l|) :
    (Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j => max (|h.g x j| - B_g) 0) ≤
      (1 + h.Λ_off / h.Λ) * ∑ l, |ξ l| := h.sweep_start_excess hm hper

end QuantumMachineLearningTests.QuantumBoltzmannTraining.LyapStepsRegression
