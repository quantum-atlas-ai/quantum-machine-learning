import QuantumMachineLearning.QuantumBoltzmannTraining.SeparableBandBisection

/-! Strict consumer for the round-51 separable band bisection
(the research draft): the scalar setup (`BisSetup`), the true and reported
residuals (`r`, `rep`, `rep_sub_r`), the four scalar lemmas (`accept_good`, `invariant_pos`,
`invariant_neg`, `terminate_near_root`), and the halving recursion (`step`, `bis`, `KeepsRoot`) with
its length, membership and midpoint lemmas (`step_length`, `interval_length_halves`,
`root_mem_after_k`, `midpoint_near_root`). Each `example` restates the literal type independently of
the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.SeparableBandBisectionRegression

open QuantumMachineLearning.QuantumBoltzmannTraining
open QuantumMachineLearning.QuantumBoltzmannTraining.BisSetup

example (t Φ : ℝ → ℝ) (a θstar L η : ℝ) (t_anti : ∀ x y, x < y → t y < t x)
    (t_lip : ∀ x y, |t x - t y| ≤ L * |x - y|) (bias : ∀ x, |Φ x - t x| ≤ 2 * η)
    (root : t θstar = a) :
    BisSetup :=
  { t, Φ, a, θstar, L, η, t_anti, t_lip, bias, root }

example (h : BisSetup) (x : ℝ) : h.r x = h.t x - h.a := rfl

example (h : BisSetup) (x : ℝ) : h.rep x = h.Φ x - h.a := rfl

example (h : BisSetup) (x : ℝ) : |h.rep x - h.r x| ≤ 2 * h.η :=
  h.rep_sub_r x

example (h : BisSetup) {x m â R' g d₀ : ℝ} (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀)
    (hacc : |m - â| ≤ R') : |h.r x| ≤ R' + g + d₀ + 2 * h.η :=
  h.accept_good hm hâ hacc

example (h : BisSetup) {x m â R' g d₀ : ℝ} (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀)
    (hstep : R' < m - â) (hpos : 0 < R' - g - d₀ - 2 * h.η) : x < h.θstar :=
  h.invariant_pos hm hâ hstep hpos

example (h : BisSetup) {x m â R' g d₀ : ℝ} (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀)
    (hstep : m - â < -R') (hpos : 0 < R' - g - d₀ - 2 * h.η) : h.θstar < x :=
  h.invariant_neg hm hâ hstep hpos

example (h : BisSetup) {x m â R' g d₀ : ℝ} (hL : 0 < h.L)
    (hdθ : h.L * |x - h.θstar| ≤ R' - 2 * h.η - g - d₀)
    (hm : |m - h.Φ x| ≤ g) (hâ : |â - h.a| ≤ d₀) : |m - â| ≤ R' :=
  h.terminate_near_root hL hdθ hm hâ

example (dec : ℝ → Bool) (p : ℝ × ℝ) :
    step dec p = if dec ((p.1 + p.2) / 2) then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2) :=
  rfl

example (B : ℝ) (dec : ℝ → Bool) : bis B dec 0 = (-B, B) := rfl

example (B : ℝ) (dec : ℝ → Bool) (k : ℕ) : bis B dec (k + 1) = step dec (bis B dec k) := rfl

example (B : ℝ) (dec : ℝ → Bool) (k : ℕ) : bis B dec (k + 1) = step dec (bis B dec k) :=
  bis_succ B dec k

example (h : BisSetup) (dec : ℝ → Bool) (c : ℝ) :
    h.KeepsRoot dec c =
      ((dec c = true → c < h.θstar) ∧ (dec c = false → h.θstar < c)) := rfl

example (h : BisSetup) {R' g d₀ : ℝ} (hpos : 0 < R' - g - d₀ - 2 * h.η)
    {m â : ℝ → ℝ} (hm : ∀ x, |m x - h.Φ x| ≤ g) (hâ : ∀ x, |â x - h.a| ≤ d₀)
    {dec : ℝ → Bool} {c : ℝ} (hdec : dec c = true ↔ R' < m c - â c)
    (hband : m c - â c < -R' ∨ R' < m c - â c) :
    h.KeepsRoot dec c :=
  h.keepsRoot_of_estimate hpos hm hâ hdec hband

example (dec : ℝ → Bool) (p : ℝ × ℝ) :
    (step dec p).2 - (step dec p).1 = (p.2 - p.1) / 2 :=
  step_length dec p

example (B : ℝ) (dec : ℝ → Bool) (k : ℕ) :
    (bis B dec k).2 - (bis B dec k).1 = 2 * B / 2 ^ k :=
  interval_length_halves B dec k

example (h : BisSetup) (B : ℝ) (dec : ℝ → Bool) (hB : 0 < B)
    (hroot : -B ≤ h.θstar ∧ h.θstar ≤ B) :
    ∀ k : ℕ, (∀ j : ℕ, j < k → h.KeepsRoot dec (((bis B dec j).1 + (bis B dec j).2) / 2)) →
      (bis B dec k).1 ≤ h.θstar ∧ h.θstar ≤ (bis B dec k).2 :=
  h.root_mem_after_k B dec hB hroot

example (h : BisSetup) (B : ℝ) (dec : ℝ → Bool) (hB : 0 < B)
    (hroot : -B ≤ h.θstar ∧ h.θstar ≤ B) (k : ℕ)
    (hcorr : ∀ j : ℕ, j < k → h.KeepsRoot dec (((bis B dec j).1 + (bis B dec j).2) / 2)) :
    |((bis B dec k).1 + (bis B dec k).2) / 2 - h.θstar| ≤ B / 2 ^ k :=
  h.midpoint_near_root B dec hB hroot k hcorr

end QuantumMachineLearningTests.QuantumBoltzmannTraining.SeparableBandBisectionRegression
