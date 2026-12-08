module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Exp
public import QuantumMachineLearning.QuantumBoltzmannTraining.BiasedSGDStep
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Module


/-!

# The iteration of the biased-SGD step (Lemma 40.1 of round 40: the two regimes and the Jensen step)

Research draft `round40-uniform-eps-2-learner`
(Section 2). The one-step inequality (40.2) is `BiasedSGDStep.one_step`; here the squared distances `D s` and the function gaps
`g s` of a run are abstract nonnegative sequences satisfying it (`StepSeq`).

Proved here:

* `one_sub_pow_le_exp'`, `geom_rec` — `(1 − x)^t ≤ e^{−xt}`; a geometric recursion `D (s+1) ≤ (1 − a) D s + c` (`0 < a ≤ 1`)
  on `k ≤ s < k + n` gives `D (k+n) ≤ (1 − a)^n D k + (c/a)(1 − (1 − a)^n)`.
* `StepSeq.const_step` — regime 1, one step at `γ = 1/(4H)`: from `StepAt` at `s`,
  `D (s+1) ≤ (1 − Λ/8H) D s + β²/(2HΛ) + V²/(8H²)`.
* `StepSeq.regime_one` — the line (40.3): if the steps `1 ≤ s ≤ n` are constant with `n ≥ 24H/Λ` (`Λ ≤ H`),
  `D (1+n) ≤ e^{−3} D 1 + 4β²/Λ² + V²/(HΛ)`.
* `StepSeq.weighted_step` — regime 2, one step at `γ = 6/(Λs)` (`s ≥ 3`, `24H/Λ ≤ s`) multiplied by `w s = s(s−1)(s−2)`.
* `StepSeq.regime_two` — the weighted telescoping over the steps `s₀ + 1 ≤ s ≤ s₀ + n` (`s₀ ≥ 2`, `24H/Λ ≤ s₀ + 1`):
  `(6/Λ) Σ (s−1)(s−2) g s ≤ w s₀ · D (s₀+1) + (12β²/Λ²) W₁ + (72V²/Λ²) W₂`.
* `grad_mono`, `convexOn_of_quadBounds`, `Exp.finset_sum`, `jensen_weighted` — first-order quadratic bounds give a strongly
  monotone gradient and convexity; the abstract expectation commutes with finite sums; Jensen's inequality for a weighted
  average of points.

Also proved (round 45): `StepAt` (the one-step inequality at a single step; the regimes take it as a hypothesis on a range
of steps), `W1`, `W2`, `wavg` with `W1_pos`, `W2_le` (`W₂ ≤ S²`) and `W1_lower` (`S³/32 ≤ W₁`), `lemma40_weighted_average`
(Lemma 40.1 up to the substitution of the first regime) and `lemma40_1` (the inequality (40.1) with `e^{−3}` kept symbolic).

Not covered: the rounding `250000/3 · e^{−3} ≈ 4149 ≤ 4150` (a numeric fact about the exponential), the instantiation of `StepAt`
from an actual run (the conditional expectation is abstracted away).
-/

@[expose] public section

open InnerProductSpace

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- `(1 − x)^t ≤ e^{−xt}` for `x ≤ 1` (as in `AuditScalar`). -/
theorem one_sub_pow_le_exp' {x : ℝ} (hx1 : x ≤ 1) (t : ℕ) :
    (1 - x) ^ t ≤ Real.exp (-(x * t)) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) ^ t ≤ Real.exp (-x) ^ t := pow_le_pow_left₀ (by linarith) h1 t
  rw [← Real.exp_nat_mul] at h2
  convert h2 using 1
  ring_nf

/-- The one-step inequality (40.2) at step `s` with step size `γ`. -/
def StepAt (Λ H β V2 γ : ℝ) (D g : ℕ → ℝ) (s : ℕ) : Prop :=
  D (s + 1) ≤ (1 - γ * Λ / 2) * D s - 2 * γ * (1 - 2 * γ * H) * g s + 2 * γ * β ^ 2 / Λ + 2 * γ ^ 2 * V2

/-- Abstract iterates: squared distances `D` and gaps `g` are nonnegative and obey the one-step inequality with step
size `γ s` at step `s`. -/
def StepSeq (Λ H β V2 : ℝ) (γ : ℕ → ℝ) (D g : ℕ → ℝ) : Prop :=
  (∀ s, 0 ≤ D s) ∧ (∀ s, 0 ≤ g s) ∧ ∀ s, StepAt Λ H β V2 (γ s) D g s

/-- A geometric recursion with ratio `1 − a` and additive term `c` (`0 < a ≤ 1`). -/
theorem geom_rec (D : ℕ → ℝ) {a c : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (k n : ℕ)
    (h : ∀ s, k ≤ s → s < k + n → D (s + 1) ≤ (1 - a) * D s + c) :
    D (k + n) ≤ (1 - a) ^ n * D k + c / a * (1 - (1 - a) ^ n) := by
  revert h
  induction n with
  | zero => simp
  | succ n ih =>
      intro h
      have h1 : D (k + (n + 1)) = D ((k + n) + 1) := by rw [← Nat.add_assoc]
      have hs := h (k + n) (Nat.le_add_right k n) (by omega)
      have e : (1 - a) * (c / a) = c / a - c := by field_simp [ha.ne']
      have hfinal : (1 - a) * ((1 - a) ^ n * D k + c / a * (1 - (1 - a) ^ n)) + c
          = (1 - a) ^ (n + 1) * D k + c / a * (1 - (1 - a) ^ (n + 1)) := by
        rw [pow_succ]
        ring_nf at e ⊢
        linarith
      have ih' := ih (fun s hk hs' => h s hk (by omega))
      rw [h1]
      calc D ((k + n) + 1) ≤ (1 - a) * D (k + n) + c := hs
        _ ≤ (1 - a) * ((1 - a) ^ n * D k + c / a * (1 - (1 - a) ^ n)) + c :=
            add_le_add_left (mul_le_mul_of_nonneg_left ih' (show 0 ≤ 1 - a by linarith)) c
        _ = (1 - a) ^ (n + 1) * D k + c / a * (1 - (1 - a) ^ (n + 1)) := hfinal

/-- Regime 1, one step at `γ = 1/(4H)`. -/
theorem StepSeq.const_step {Λ H β V2 : ℝ} {D g : ℕ → ℝ} {s : ℕ} (_hD : 0 ≤ D s) (hg : 0 ≤ g s)
    (hs0 : StepAt Λ H β V2 (1 / (4 * H)) D g s) (hH : 0 < H) (hΛ : 0 < Λ) :
    D (s + 1) ≤ (1 - Λ / (8 * H)) * D s + β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2) := by
  have hs := hs0
  unfold StepAt at hs
  have hcoef : 1 - 2 * (1 / (4 * H)) * H = 1 / 2 := by
    field_simp
    ring
  have hid1 : (1 - (1 / (4 * H)) * Λ / 2) * D s = (1 - Λ / (8 * H)) * D s := by
    congr 1
    field_simp
    ring
  have hid2 : 2 * (1 / (4 * H)) * β ^ 2 / Λ = β ^ 2 / (2 * H * Λ) := by
    field_simp
    ring
  have hid3 : 2 * (1 / (4 * H)) ^ 2 * V2 = V2 / (8 * H ^ 2) := by
    field_simp
    ring
  have hn : 0 ≤ 2 * (1 / (4 * H)) * (1 / 2) * g s := by positivity
  rw [hcoef, hid1, hid2, hid3] at hs
  linarith

/-- Regime 1 after `n` steps, `n ≥ 24H/Λ`: the line (40.3) of Lemma 40.1. -/
theorem StepSeq.regime_one {Λ H β V2 : ℝ} {D g : ℕ → ℝ} (hD : ∀ s, 0 ≤ D s) (hg : ∀ s, 0 ≤ g s)
    (hH : 0 < H) (hΛ : 0 < Λ) (hΛH : Λ ≤ H) (hV2 : 0 ≤ V2) (n : ℕ)
    (hstep : ∀ s, 1 ≤ s → s ≤ n → StepAt Λ H β V2 (1 / (4 * H)) D g s) (hn : 24 * H / Λ ≤ (n : ℝ)) :
    D (1 + n) ≤ Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ) := by
  have hstep' : ∀ s, 1 ≤ s → s < 1 + n → D (s + 1) ≤ (1 - Λ / (8 * H)) * D s + (β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2)) := by
    intro s h1 h2
    have := StepSeq.const_step (hD s) (hg s) (hstep s h1 (by omega)) hH hΛ
    linarith
  have ha1 : Λ / (8 * H) ≤ 1 := by
    rw [div_le_iff₀ (show 0 < 8 * H by positivity)]
    linarith
  have hrec := geom_rec D (a := Λ / (8 * H)) (c := β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2)) (by positivity)
    ha1 1 n hstep'
  have hca : (β ^ 2 / (2 * H * Λ) + V2 / (8 * H ^ 2)) / (Λ / (8 * H)) = 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ) := by
    field_simp
    ring
  have hexp : (1 - Λ / (8 * H)) ^ n ≤ Real.exp (-(Λ / (8 * H) * n)) :=
    one_sub_pow_le_exp' (by rw [div_le_iff₀ (by positivity : 0 < 8 * H)]; nlinarith) n
  have hmul : 3 ≤ Λ / (8 * H) * n := by
    have h8 : 0 < 8 * H := by positivity
    have hn' : 24 * H ≤ (n : ℝ) * Λ := (div_le_iff₀ hΛ).mp hn
    rw [div_mul_eq_mul_div, le_div_iff₀ h8]
    nlinarith
  have hle3 : Real.exp (-(Λ / (8 * H) * n)) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
  have hpow0 : 0 ≤ (1 - Λ / (8 * H)) ^ n := pow_nonneg (by linarith) n
  have hpos8 : 0 ≤ Λ / (8 * H) := by positivity
  have hpow1 : (1 - Λ / (8 * H)) ^ n ≤ 1 := by
    have := pow_le_pow_left₀ (by positivity) (show 1 - Λ / (8 * H) ≤ 1 by linarith) n
    simpa using this
  have hD : 0 ≤ D 1 := hD 1
  rw [hca] at hrec
  have h1 : (1 - Λ / (8 * H)) ^ n * D 1 ≤ Real.exp (-(Λ / (8 * H) * n)) * D 1 :=
    mul_le_mul_of_nonneg_right hexp hD
  have h2 : (4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ)) * (1 - (1 - Λ / (8 * H)) ^ n)
      ≤ 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ) := by
    have hC : 0 ≤ 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ) := by positivity
    have hle : 1 - (1 - Λ / (8 * H)) ^ n ≤ 1 := by
      have := sub_le_sub_left hpow0 1
      simpa using this
    have hle' := mul_le_mul_of_nonneg_left hle hC
    rw [mul_one] at hle'
    exact hle'
  have h3 : Real.exp (-(Λ / (8 * H) * n)) * D 1 ≤ Real.exp (-3) * D 1 := mul_le_mul_of_nonneg_right hle3 hD
  linarith

/-- Regime 2, one step at `γ s = 6/(Λs)`, multiplied by `w s = s(s−1)(s−2)`. -/
theorem StepSeq.weighted_step {Λ H β V2 : ℝ} {D g : ℕ → ℝ} {s : ℕ} (hs : StepAt Λ H β V2 (6 / (Λ * (s : ℝ))) D g s)
    (hg : 0 ≤ g s) (hΛ : 0 < Λ) (_hH : 0 < H) (hs1 : 3 ≤ s) (hsH : 24 * H / Λ ≤ (s : ℝ)) :
    (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * D (s + 1) + (6 / Λ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * g s
      ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) * D s
        + (12 * β ^ 2 / Λ ^ 2) * ((s : ℝ) - 1) * ((s : ℝ) - 2)
        + (72 * V2 / Λ ^ 2) * (((s : ℝ) - 1) * ((s : ℝ) - 2)) / (s : ℝ) := by
  have hs := hs
  unfold StepAt at hs
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hcoef : 1 - 2 * (6 / (Λ * (s : ℝ))) * H = 1 - 12 * H / (Λ * (s : ℝ)) := by
    field_simp
    ring
  rw [hcoef] at hs
  set A := (s : ℝ) with hA
  set x := 12 * H / (Λ * A) with hx
  have hA2 : 2 ≤ A := by rw [hA]; exact_mod_cast (show 2 ≤ s by omega)
  have hA0 : 0 < A := by rw [hA]; exact_mod_cast (show 0 < s by omega)
  have hW0 : 0 ≤ (A - 1) * (A - 2) := mul_nonneg (by linarith) (by linarith)
  have hpos : 0 < Λ ^ 2 * A := by positivity
  -- the step inequality multiplied by the nonnegative number Λ² A · A (A − 1)(A − 2); denominators cleared
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg hpos.le (mul_nonneg hA0.le hW0))
  field_simp [hΛ.ne', hA0.ne'] at hm
  -- the gap coefficient: 2 (1 − x) ≥ 1
  have hH2 : 1 ≤ 2 * (1 - x) := by
    have hn' : 24 * H ≤ A * Λ := (div_le_iff₀ hΛ).mp hsH
    have hΛA : 0 < Λ * A := mul_pos hΛ hA0
    have h1 : 12 * H / (Λ * A) ≤ 1 / 2 := (div_le_iff₀ hΛA).mpr (by nlinarith)
    dsimp [x]; linarith
  have hgco := mul_le_mul_of_nonneg_left hH2
    (show 0 ≤ 6 * Λ * A * ((A - 1) * (A - 2)) * g s by positivity)
  -- the goal multiplied by Λ² A > 0; denominators cleared
  apply le_of_mul_le_mul_left (a := Λ ^ 2 * A) ?_ hpos
  field_simp [hΛ.ne', hA0.ne']
  ring_nf at hm hgco ⊢
  linarith

/-- Regime 2, telescoped over `n` steps from `s₀ + 1`. -/
theorem StepSeq.regime_two {Λ H β V2 : ℝ} {D g : ℕ → ℝ} (hD : ∀ s, 0 ≤ D s) (hg : ∀ s, 0 ≤ g s)
    (hΛ : 0 < Λ) (hH : 0 < H) (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (hs : 24 * H / Λ ≤ ((s₀ + 1 : ℕ) : ℝ))
    (hstep0 : ∀ s, s₀ + 1 ≤ s → s ≤ s₀ + n → StepAt Λ H β V2 (6 / (Λ * (s : ℝ))) D g s) :
    (6 / Λ) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) * g (s₀ + 1 + i)
      ≤ ((s₀ : ℕ) : ℝ) * (((s₀ : ℕ) : ℝ) - 1) * (((s₀ : ℕ) : ℝ) - 2) * D (s₀ + 1)
        + (12 * β ^ 2 / Λ ^ 2) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)
        + (72 * V2 / Λ ^ 2) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) / ((s₀ + 1 + i : ℕ) : ℝ) := by
  -- the per-step data
  set k : ℕ → ℝ := fun s => (6 / Λ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * g s with hk
  set b : ℕ → ℝ := fun s => (12 * β ^ 2 / Λ ^ 2) * ((s : ℝ) - 1) * ((s : ℝ) - 2)
    + (72 * V2 / Λ ^ 2) * ((s : ℝ) - 1) * ((s : ℝ) - 2) / (s : ℝ) with hb
  set w : ℕ → ℝ := fun s => (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) with hwdef
  have hw : ∀ s : ℕ, 2 ≤ s → 0 ≤ w s := by
    intro s hs2
    have : 2 ≤ (s : ℝ) := by exact_mod_cast hs2
    dsimp [w]
    have h1 : 0 ≤ (s : ℝ) - 1 := by linarith
    have h2 : 0 ≤ (s : ℝ) - 2 := by linarith
    positivity
  have hstep : ∀ s : ℕ, s₀ + 1 ≤ s → s ≤ s₀ + n → 24 * H / Λ ≤ (s : ℝ) →
      w s * D (s + 1) + k s ≤ w (s - 1) * D s + b s := by
    intro s hs1 hsn hsH
    have hs3 : 3 ≤ s := by omega
    have hws := StepSeq.weighted_step (hstep0 s hs1 hsn) (hg s) hΛ hH hs3 hsH
    have hcast0 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - ((1 : ℕ) : ℝ) := Nat.cast_sub (show 1 ≤ s by omega)
    rw [Nat.cast_one] at hcast0
    have hw' : w (s - 1) = ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) := by
      dsimp [w]
      rw [hcast0]
      ring
    rw [hw']
    calc w s * D (s + 1) + k s
        = (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * D (s + 1) + (6 / Λ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * g s := by
          dsimp [k, w]
      _ ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) * D s
          + (12 * β ^ 2 / Λ ^ 2) * ((s : ℝ) - 1) * ((s : ℝ) - 2)
          + (72 * V2 / Λ ^ 2) * (((s : ℝ) - 1) * ((s : ℝ) - 2)) / (s : ℝ) := hws
      _ = ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) * D s + b s := by dsimp [b]; ring
  -- induction over the number of steps `m ≤ n`
  have key : ∀ m : ℕ, m ≤ n → ∑ i ∈ Finset.range m, k (s₀ + 1 + i)
      ≤ w s₀ * D (s₀ + 1) + ∑ i ∈ Finset.range m, b (s₀ + 1 + i) - w (s₀ + m) * D (s₀ + m + 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hn : s₀ + m + 1 ≤ s₀ + n := by omega
        have hH' : 24 * H / Λ ≤ ((s₀ + m + 1 : ℕ) : ℝ) := by
          have : ((s₀ + 1 : ℕ) : ℝ) ≤ ((s₀ + m + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show s₀ + 1 ≤ s₀ + m + 1 by omega)
          linarith
        have hs := hstep (s₀ + m + 1) (by omega) hn hH'
        have hsub : s₀ + m + 1 - 1 = s₀ + m := by omega
        rw [hsub] at hs
        have hcomm : s₀ + 1 + m = s₀ + m + 1 := by omega
        rw [hcomm, ← Nat.add_assoc]
        have hw' : 0 ≤ w (s₀ + m) := hw _ (by omega)
        have ih' := ih (by omega)
        linarith
  have hlast : 0 ≤ w (s₀ + n) * D (s₀ + n + 1) := mul_nonneg (hw _ (by omega)) (hD _)
  have hk' : (6 / Λ) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) * g (s₀ + 1 + i)
      = ∑ i ∈ Finset.range n, k (s₀ + 1 + i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [k]
    ring
  have hb' : (12 * β ^ 2 / Λ ^ 2) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)
        + (72 * V2 / Λ ^ 2) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) / ((s₀ + 1 + i : ℕ) : ℝ)
      = ∑ i ∈ Finset.range n, b (s₀ + 1 + i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b]
    ring
  rw [hk']
  have hk2 := key n (le_refl n)
  have hw' : w s₀ = ((s₀ : ℕ) : ℝ) * (((s₀ : ℕ) : ℝ) - 1) * (((s₀ : ℕ) : ℝ) - 2) := by rfl
  rw [hw'] at hk2
  linarith

/-- The gradient of a function with first-order quadratic bounds is strongly monotone. -/
theorem grad_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E}
    {Λ H : ℝ} (qb : QuadBounds f grad Λ H) (x y : E) :
    Λ * ‖x - y‖ ^ 2 ≤ ⟪grad x - grad y, x - y⟫_ℝ := by
  have h1 := (qb x y).1
  have h2 := (qb y x).1
  have e1 : ⟪grad x, y - x⟫_ℝ = -⟪grad x, x - y⟫_ℝ := by rw [← neg_sub, inner_neg_right]
  have e2 : ⟪grad y, x - y⟫_ℝ = -⟪grad y, y - x⟫_ℝ := by rw [← neg_sub, inner_neg_right]
  have e3 : ‖y - x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [norm_sub_rev]
  rw [e1, e3] at h1
  rw [e2] at h2
  have e4 : ⟪grad x - grad y, x - y⟫_ℝ = ⟪grad x, x - y⟫_ℝ - ⟪grad y, x - y⟫_ℝ := by rw [inner_sub_left]
  rw [e4]
  nlinarith

/-- First-order quadratic bounds give convexity (the lower bounds at the weighted average point). -/
theorem convexOn_of_quadBounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {grad : E → E}
    {Λ H : ℝ} (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ) :
    ConvexOn ℝ (Set.univ : Set E) f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  -- the lower bounds at z = a • x + b • y towards x and y
  have h1 := (qb (a • x + b • y) x).1
  have h2 := (qb (a • x + b • y) y).1
  have h1' : a * f (a • x + b • y) + a * ⟪grad (a • x + b • y), x - (a • x + b • y)⟫_ℝ
      + a * (Λ / 2 * ‖x - (a • x + b • y)‖ ^ 2) ≤ a * f x := by
    have := mul_le_mul_of_nonneg_left h1 ha
    rw [mul_add, mul_add] at this
    linarith
  have h2' : b * f (a • x + b • y) + b * ⟪grad (a • x + b • y), y - (a • x + b • y)⟫_ℝ
      + b * (Λ / 2 * ‖y - (a • x + b • y)‖ ^ 2) ≤ b * f y := by
    have := mul_le_mul_of_nonneg_left h2 hb
    rw [mul_add, mul_add] at this
    linarith
  -- a • (x − z) + b • (y − z) = 0 for z = a • x + b • y with a + b = 1
  have habz : (a + b) • (a • x + b • y) = a • x + b • y := by rw [hab, one_smul]
  have hz' : a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) = 0 := by
    calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
        = (a • x + b • y) - (a + b) • (a • x + b • y) := by module
      _ = (a • x + b • y) - (a • x + b • y) := by rw [habz]
      _ = 0 := sub_self _
  have hip : a * ⟪grad (a • x + b • y), x - (a • x + b • y)⟫_ℝ
      + b * ⟪grad (a • x + b • y), y - (a • x + b • y)⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hz']
    simp
  have hquad : 0 ≤ a * (Λ / 2 * ‖x - (a • x + b • y)‖ ^ 2) + b * (Λ / 2 * ‖y - (a • x + b • y)‖ ^ 2) := by positivity
  have hz : a * f (a • x + b • y) + b * f (a • x + b • y) = f (a • x + b • y) := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- The abstract expectation commutes with finite sums. -/
theorem Exp.finset_sum {Ω : Type*} (e : Exp Ω) {ι : Type*} (t : Finset ι) (F : ι → Ω → ℝ) :
    e.L (fun ω => ∑ i ∈ t, F i ω) = ∑ i ∈ t, e.L (F i) := by
  classical
  induction t using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact e.const 0
  | insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      rw [e.add, ih]

/-- Jensen for a weighted average of points. -/
theorem jensen_weighted {Ω : Type*} (e : Exp Ω) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {grad : E → E} {Λ H : ℝ} (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ)
    {ι : Type*} (xstar : E) (x : ι → E) (t : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ t, 0 ≤ p i)
    (hsum : ∑ i ∈ t, p i = 1) :
    e.L (fun _ => f (∑ i ∈ t, p i • x i) - f xstar) ≤ ∑ i ∈ t, p i * e.L (fun _ => f (x i) - f xstar) := by
  have hconv : ConvexOn ℝ (Set.univ : Set E) f := convexOn_of_quadBounds qb hΛ
  have hj := ConvexOn.map_sum_le hconv hp hsum (fun i _ => Set.mem_univ (x i))
  simp only [smul_eq_mul] at hj
  have hsum1 : ∑ i ∈ t, p i * f (x i) - f xstar = ∑ i ∈ t, p i * (f (x i) - f xstar) := by
    rw [Finset.sum_congr rfl (fun i _ => mul_sub (p i) (f (x i)) (f xstar)), Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum, one_mul]
  have hL1 : e.L (fun _ => f (∑ i ∈ t, p i • x i) - f xstar) = f (∑ i ∈ t, p i • x i) - f xstar :=
    e.const _
  have hL2 : ∀ i ∈ t, e.L (fun _ => f (x i) - f xstar) = f (x i) - f xstar := fun i _ => e.const _
  rw [hL1]
  have hsplit : ∀ i ∈ t, p i * e.L (fun _ => f (x i) - f xstar) = p i * (f (x i) - f xstar) := by
    intro i hi
    rw [hL2 i hi]
  rw [Finset.sum_congr rfl hsplit]
  linarith

/-! ### The weights of the second regime and Lemma 40.1 -/

/-- The weights `(s−1)(s−2)` of the second regime, `s = s₀ + 1, …, s₀ + n`. -/
noncomputable def W1 (s₀ n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)

/-- The weights divided by `s`. -/
noncomputable def W2 (s₀ n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) / ((s₀ + 1 + i : ℕ) : ℝ)

/-- The weighted average of the iterates `x (s₀ + 1), …, x (s₀ + n)`. -/
noncomputable def wavg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : ℕ → E) (s₀ n : ℕ) : E :=
  ∑ i ∈ Finset.range n, (((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n) • x (s₀ + 1 + i)

/-- `W₁ > 0`. -/
theorem W1_pos (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (hn : 0 < n) : 0 < W1 s₀ n := by
  unfold W1
  refine Finset.sum_pos (fun i _ => ?_) ⟨0, Finset.mem_range.mpr hn⟩
  have h3 : 3 ≤ ((s₀ + 1 + i : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ s₀ + 1 + i by omega)
  exact mul_pos (by linarith) (by linarith)

/-- `W₂ ≤ S²` with `S = s₀ + n`. -/
theorem W2_le (s₀ n : ℕ) : W2 s₀ n ≤ ((s₀ + n : ℕ) : ℝ) ^ 2 := by
  unfold W2
  calc _ ≤ ∑ i ∈ Finset.range n, ((s₀ + 1 + i : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hs1 : 1 ≤ ((s₀ + 1 + i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s₀ + 1 + i by omega)
        rw [div_le_iff₀ (by linarith : 0 < ((s₀ + 1 + i : ℕ) : ℝ))]
        nlinarith
    _ ≤ ∑ _i ∈ Finset.range n, ((s₀ + n : ℕ) : ℝ) := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have : i < n := Finset.mem_range.mp hi
        exact_mod_cast (show s₀ + 1 + i ≤ s₀ + n by omega)
    _ = (n : ℝ) * ((s₀ + n : ℕ) : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((s₀ + n : ℕ) : ℝ) ^ 2 := by
        have : (n : ℝ) ≤ ((s₀ + n : ℕ) : ℝ) := by exact_mod_cast (show n ≤ s₀ + n by omega)
        nlinarith

/-- `S³/32 ≤ W₁` for `S = s₀ + n ≥ 16` and `2 s₀ ≤ S`: the terms with `s ≥ s₀ + 1 + n/2` are at least `M (M − 1)` with
`M = s₀ + n/2 ≥ S/2`, and there are at least `S/4` of them. -/
theorem W1_lower (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (h2 : 2 * s₀ ≤ s₀ + n) (hS : 16 ≤ s₀ + n) :
    ((s₀ + n : ℕ) : ℝ) ^ 3 / 32 ≤ W1 s₀ n := by
  unfold W1
  have hmod : n % 2 < 2 := Nat.mod_lt _ (by decide)
  rw [show Finset.range n = Finset.range (n / 2 + (n - n / 2)) by congr 1; omega, Finset.sum_range_add]
  set S : ℝ := ((s₀ + n : ℕ) : ℝ) with hSdef
  set M : ℝ := ((s₀ + n / 2 : ℕ) : ℝ) with hMdef
  -- casts and the relations between them
  have cS : 16 ≤ S := by dsimp [S]; exact_mod_cast hS
  have hs0 : 1 ≤ ((s₀ : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ s₀ by omega)
  have c1 : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show n % 2 ≤ 1 by omega)
  have c2 : ((2 * (n / 2) : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show 2 * (n / 2) + n % 2 = n by omega)
  push_cast at c2
  have cM : S / 2 ≤ M := by
    dsimp [M, S]; push_cast; nlinarith
  have cN : S / 2 ≤ (n : ℝ) := by
    dsimp [S]; push_cast
    have : ((s₀ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show s₀ ≤ n by omega)
    nlinarith
  have ccount : S / 4 ≤ ((n - n / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : n / 2 ≤ n)]
    nlinarith
  have cM1 : (3 / 8 : ℝ) * S ≤ M - 1 := by linarith
  have hMm : 0 ≤ M - 1 := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hcount0 : 0 ≤ ((n - n / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the first half is nonnegative
  have hfirst : 0 ≤ ∑ i ∈ Finset.range (n / 2), (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have h3 : 3 ≤ ((s₀ + 1 + i : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ s₀ + 1 + i by omega)
    exact mul_nonneg (by linarith) (by linarith)
  -- each term of the second half is at least M (M − 1)
  have hterm : ∀ i ∈ Finset.range (n - n / 2),
      M * (M - 1) ≤ (((s₀ + 1 + (n / 2 + i) : ℕ) : ℝ) - 1) * (((s₀ + 1 + (n / 2 + i) : ℕ) : ℝ) - 2) := by
    intro i _
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hs1 : ((s₀ + 1 + (n / 2 + i) : ℕ) : ℝ) - 1 = M + i := by dsimp [M]; push_cast; ring
    have hs2 : ((s₀ + 1 + (n / 2 + i) : ℕ) : ℝ) - 2 = M + i - 1 := by dsimp [M]; push_cast; ring
    rw [hs1, hs2]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hconst : ∑ i ∈ Finset.range (n - n / 2), M * (M - 1) = ((n - n / 2 : ℕ) : ℝ) * (M * (M - 1)) := by
    simp [Finset.sum_const]
  have hsecond : ((n - n / 2 : ℕ) : ℝ) * (M * (M - 1))
      ≤ ∑ i ∈ Finset.range (n - n / 2), (((s₀ + 1 + (n / 2 + i) : ℕ) : ℝ) - 1) * (((s₀ + 1 + (n / 2 + i) : ℕ) : ℝ) - 2) := by
    rw [← hconst]
    exact Finset.sum_le_sum (fun i hi => hterm i hi)
  -- the product chain
  have step1 : (S / 4) * (M * (M - 1)) ≤ ((n - n / 2 : ℕ) : ℝ) * (M * (M - 1)) :=
    mul_le_mul_of_nonneg_right ccount (mul_nonneg hM0 hMm)
  have step2 : (S / 4) * (S / 2 * (M - 1)) ≤ (S / 4) * (M * (M - 1)) := by
    have : S / 2 * (M - 1) ≤ M * (M - 1) := mul_le_mul_of_nonneg_right cM hMm
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have step3 : (S / 4) * (S / 2 * ((3 / 8 : ℝ) * S)) ≤ (S / 4) * (S / 2 * (M - 1)) := by
    have : S / 2 * ((3 / 8 : ℝ) * S) ≤ S / 2 * (M - 1) := mul_le_mul_of_nonneg_left cM1 (by linarith)
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have hprod : (S / 4) * (S / 2 * ((3 / 8 : ℝ) * S)) = (3 / 64 : ℝ) * S ^ 3 := by ring
  have hfinal : S ^ 3 / 32 ≤ (3 / 64 : ℝ) * S ^ 3 := by
    have : 0 ≤ S ^ 3 := pow_nonneg hS0 3
    linarith
  linarith

/-- Lemma 40.1 up to the substitution of the first regime: the expected gap of the weighted average of the second
regime, in terms of the squared distance `D (s₀ + 1)` after the first regime. -/
theorem lemma40_weighted_average {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Exp Ω)
    {f : E → ℝ} {grad : E → E} {Λ H β V2 : ℝ} (qb : QuadBounds f grad Λ H) (hΛ : 0 < Λ) (hH : 0 < H)
    (hV2 : 0 ≤ V2) {xstar : E} (hmin : ∀ y, f xstar ≤ f y) (x : ℕ → E) {D g : ℕ → ℝ}
    (hD : ∀ s, D s = e.L (fun _ => ‖x s - xstar‖ ^ 2)) (hg : ∀ s, g s = e.L (fun _ => f (x s) - f xstar))
    (s₀ n : ℕ) (h₀ : 2 ≤ s₀) (hS : 16 ≤ s₀ + n) (h2 : 2 * s₀ ≤ s₀ + n)
    (hs : 24 * H / Λ ≤ ((s₀ + 1 : ℕ) : ℝ))
    (hB : ∀ s, s₀ + 1 ≤ s → s ≤ s₀ + n → StepAt Λ H β V2 (6 / (Λ * (s : ℝ))) D g s) :
    e.L (fun _ => f (wavg x s₀ n) - f xstar)
      ≤ (16 / 3 : ℝ) * Λ * ((s₀ : ℕ) : ℝ) ^ 3 * D (s₀ + 1) / ((s₀ + n : ℕ) : ℝ) ^ 3 + 2 * β ^ 2 / Λ
        + 384 * V2 / (Λ * ((s₀ + n : ℕ) : ℝ)) := by
  have hD0 : ∀ s, 0 ≤ D s := by
    intro s
    rw [hD s]
    exact e.nonneg _ (fun _ => sq_nonneg _)
  have hg0 : ∀ s, 0 ≤ g s := by
    intro s
    rw [hg s]
    exact e.nonneg _ (fun _ => sub_nonneg.mpr (hmin _))
  have hn : 0 < n := by omega
  have hW1 : 0 < W1 s₀ n := W1_pos s₀ n h₀ hn
  have hW1low := W1_lower s₀ n h₀ h2 hS
  have hW2 := W2_le s₀ n
  set S : ℝ := ((s₀ + n : ℕ) : ℝ) with hSdef
  set s : ℝ := ((s₀ : ℕ) : ℝ) with hsdef
  have hs2 : 2 ≤ s := by dsimp [s]; exact_mod_cast h₀
  have hS0 : 0 < S := by
    have h16 : (16 : ℝ) ≤ ((s₀ + n : ℕ) : ℝ) := by exact_mod_cast hS
    dsimp [S]
    linarith
  -- regime two
  have hrt := StepSeq.regime_two hD0 hg0 hΛ hH s₀ n h₀ hs hB
  -- Jensen for the weights (s − 1)(s − 2) / W₁
  have hp : ∀ i ∈ Finset.range n,
      0 ≤ ((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n := by
    intro i _
    have h3 : 3 ≤ ((s₀ + 1 + i : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ s₀ + 1 + i by omega)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hW1.le
  have hW1def : W1 s₀ n = ∑ i ∈ Finset.range n, ((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) := rfl
  have hsum : ∑ i ∈ Finset.range n, ((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n = 1 := by
    have hne : (∑ i ∈ Finset.range n, ((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2))) ≠ 0 := by
      rw [← hW1def]
      exact hW1.ne'
    rw [← Finset.sum_div, hW1def]
    exact div_self hne
  have hj := jensen_weighted e qb hΛ xstar (fun i => x (s₀ + 1 + i)) (Finset.range n)
    (fun i => ((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n) hp hsum
  simp only [← hg] at hj
  -- the Jensen sum equals (Λ / (6 W₁)) times the regime-two sum
  have hid : ∑ i ∈ Finset.range n,
        (((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n) * g (s₀ + 1 + i)
      = (Λ / (6 * W1 s₀ n))
          * ((6 / Λ) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) * g (s₀ + 1 + i)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : (Λ / (6 * W1 s₀ n)) * (6 / Λ) = 1 / W1 s₀ n := by
      have hA : Λ * (6 / Λ) = 6 := by
        rw [mul_div_assoc', mul_comm]
        exact mul_div_cancel_right₀ _ hΛ.ne'
      rw [div_mul_eq_mul_div, hA, div_mul_eq_div_div]
      norm_num
    rw [← mul_assoc, h1]
    ring
  have hbound := mul_le_mul_of_nonneg_left hrt (div_nonneg hΛ.le (mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) hW1.le))
  have hsplit : (Λ / (6 * W1 s₀ n)) * (((s₀ : ℕ) : ℝ) * (((s₀ : ℕ) : ℝ) - 1) * (((s₀ : ℕ) : ℝ) - 2) * D (s₀ + 1)
        + (12 * β ^ 2 / Λ ^ 2) * W1 s₀ n + (72 * V2 / Λ ^ 2) * W2 s₀ n)
      = (Λ * (((s₀ : ℕ) : ℝ) * (((s₀ : ℕ) : ℝ) - 1) * (((s₀ : ℕ) : ℝ) - 2)) * D (s₀ + 1)) / (6 * W1 s₀ n)
        + 2 * β ^ 2 / Λ + (12 * V2 / Λ) * (W2 s₀ n / W1 s₀ n) := by
    field_simp [hΛ.ne', hW1.ne'] ; try ring
  -- 1 / W₁ ≤ 32 / S³
  have hinv : 1 / W1 s₀ n ≤ 32 / S ^ 3 := by
    rw [le_div_iff₀ (pow_pos hS0 3), one_div, ← div_eq_inv_mul]
    exact (div_le_iff₀ hW1).mpr (by nlinarith)
  -- the distance term
  have hprod0 : 0 ≤ (Λ * s ^ 3 * D (s₀ + 1)) / 6 :=
    div_nonneg (mul_nonneg (mul_nonneg hΛ.le (pow_nonneg (Nat.cast_nonneg s₀) 3)) (hD0 (s₀ + 1))) (by norm_num)
  have hPa : (Λ * (s * (s - 1) * (s - 2)) * D (s₀ + 1)) / (6 * W1 s₀ n)
      ≤ (Λ * s ^ 3 * D (s₀ + 1)) / (6 * W1 s₀ n) := by
    have h1 : (s - 1) * (s - 2) ≤ s ^ 2 := by nlinarith
    have h2' := mul_le_mul_of_nonneg_left h1 (show 0 ≤ s by linarith)
    have hs3 : s * (s - 1) * (s - 2) ≤ s ^ 3 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right hs3 (hD0 (s₀ + 1))
    have h4' := mul_le_mul_of_nonneg_left h4 hΛ.le
    have h5 : Λ * (s * (s - 1) * (s - 2)) * D (s₀ + 1) ≤ Λ * s ^ 3 * D (s₀ + 1) := by
      calc Λ * (s * (s - 1) * (s - 2)) * D (s₀ + 1) = Λ * (s * (s - 1) * (s - 2) * D (s₀ + 1)) := by ring
        _ ≤ Λ * (s ^ 3 * D (s₀ + 1)) := h4'
        _ = Λ * s ^ 3 * D (s₀ + 1) := by ring
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact mul_le_mul_of_nonneg_right h5 (by positivity)
  have hPb : (Λ * s ^ 3 * D (s₀ + 1)) / (6 * W1 s₀ n) = ((Λ * s ^ 3 * D (s₀ + 1)) / 6) * (1 / W1 s₀ n) := by
    field_simp [hW1.ne']
  have hPc : ((Λ * s ^ 3 * D (s₀ + 1)) / 6) * (1 / W1 s₀ n) ≤ ((Λ * s ^ 3 * D (s₀ + 1)) / 6) * (32 / S ^ 3) :=
    mul_le_mul_of_nonneg_left hinv hprod0
  have hPd : ((Λ * s ^ 3 * D (s₀ + 1)) / 6) * (32 / S ^ 3) = (16 / 3 : ℝ) * Λ * s ^ 3 * D (s₀ + 1) / S ^ 3 := by
    field_simp [hS0.ne'] ; try ring
  -- the variance term
  have hRa : W2 s₀ n / W1 s₀ n ≤ S ^ 2 / W1 s₀ n := div_le_div_of_nonneg_right hW2 hW1.le
  have hRb : S ^ 2 / W1 s₀ n = S ^ 2 * (1 / W1 s₀ n) := by
    field_simp [hW1.ne']
  have hRc : S ^ 2 * (1 / W1 s₀ n) ≤ S ^ 2 * (32 / S ^ 3) := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
  have hRd : S ^ 2 * (32 / S ^ 3) = 32 / S := by
    field_simp [hS0.ne']
  have hRe : (12 * V2 / Λ) * (W2 s₀ n / W1 s₀ n) ≤ (12 * V2 / Λ) * (32 / S) :=
    mul_le_mul_of_nonneg_left (hRa.trans ((hRb.trans_le hRc).trans_eq hRd)) (by positivity)
  have hRf : (12 * V2 / Λ) * (32 / S) = 384 * V2 / (Λ * S) := by
    field_simp [hΛ.ne', hS0.ne'] ; try ring
  -- combine
  rw [wavg]
  calc e.L (fun _ => f (∑ i ∈ Finset.range n,
          (((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n) • x (s₀ + 1 + i)) - f xstar)
      ≤ ∑ i ∈ Finset.range n,
          (((((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2)) / W1 s₀ n) * g (s₀ + 1 + i) := hj
    _ = (Λ / (6 * W1 s₀ n))
          * ((6 / Λ) * ∑ i ∈ Finset.range n, (((s₀ + 1 + i : ℕ) : ℝ) - 1) * (((s₀ + 1 + i : ℕ) : ℝ) - 2) * g (s₀ + 1 + i)) :=
        hid
    _ ≤ (Λ / (6 * W1 s₀ n)) * (((s₀ : ℕ) : ℝ) * (((s₀ : ℕ) : ℝ) - 1) * (((s₀ : ℕ) : ℝ) - 2) * D (s₀ + 1)
          + (12 * β ^ 2 / Λ ^ 2) * W1 s₀ n + (72 * V2 / Λ ^ 2) * W2 s₀ n) := hbound
    _ = (Λ * (((s₀ : ℕ) : ℝ) * (((s₀ : ℕ) : ℝ) - 1) * (((s₀ : ℕ) : ℝ) - 2)) * D (s₀ + 1)) / (6 * W1 s₀ n)
          + 2 * β ^ 2 / Λ + (12 * V2 / Λ) * (W2 s₀ n / W1 s₀ n) := hsplit
    _ ≤ (16 / 3 : ℝ) * Λ * ((s₀ : ℕ) : ℝ) ^ 3 * D (s₀ + 1) / ((s₀ + n : ℕ) : ℝ) ^ 3 + 2 * β ^ 2 / Λ
          + 384 * V2 / (Λ * ((s₀ + n : ℕ) : ℝ)) := by
        dsimp [S, s] at hPa hPb hPc hPd hRe hRf
        linarith

/-- Lemma 40.1, the inequality (40.1), with `e^{−3}` kept symbolic: `250000/3 · e^{−3} ≈ 4149 ≤ 4150` and `250000/3 · 4 ≤
333334` are the roundings of the note. -/
theorem lemma40_1 {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : Exp Ω)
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
            / (Λ ^ 2 * ((s₀ + n : ℕ) : ℝ) ^ 3) := by
  have hD0 : ∀ s, 0 ≤ D s := by
    intro s
    rw [hD s]
    exact e.nonneg _ (fun _ => sq_nonneg _)
  have hg0 : ∀ s, 0 ≤ g s := by
    intro s
    rw [hg s]
    exact e.nonneg _ (fun _ => sub_nonneg.mpr (hmin _))
  have hs1 : 24 * H / Λ ≤ ((s₀ + 1 : ℕ) : ℝ) := by
    have : ((s₀ : ℕ) : ℝ) ≤ ((s₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show s₀ ≤ s₀ + 1 by omega)
    linarith
  have hmid := lemma40_weighted_average e qb hΛ hH hV2 hmin x hD hg s₀ n h₀ hS h2 hs1 hB
  have hro := StepSeq.regime_one hD0 hg0 hH hΛ hΛH hV2 s₀ hA hs
  rw [Nat.add_comm] at hro
  set S : ℝ := ((s₀ + n : ℕ) : ℝ) with hSdef
  set s : ℝ := ((s₀ : ℕ) : ℝ) with hsdef
  have hS0 : 0 < S := by
    have h16 : (16 : ℝ) ≤ ((s₀ + n : ℕ) : ℝ) := by exact_mod_cast hS
    dsimp [S]; linarith
  have hs0 : 0 ≤ s := by dsimp [s]; exact_mod_cast (show 0 ≤ s₀ by omega)
  have hD1 : 0 ≤ D 1 := hD0 1
  have hS3 : 0 < S ^ 3 := pow_pos hS0 3
  have hX0 : 0 ≤ Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ) := by positivity
  -- step 1: substitute the regime-one bound
  have hc0 : 0 ≤ (16 / 3 : ℝ) * Λ * s ^ 3 / S ^ 3 := by positivity
  have hstep1 : (16 / 3 : ℝ) * Λ * s ^ 3 * D (s₀ + 1) / S ^ 3
      ≤ ((16 / 3 : ℝ) * Λ * s ^ 3 / S ^ 3) * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ)) := by
    have h := mul_le_mul_of_nonneg_left hro hc0
    calc (16 / 3 : ℝ) * Λ * s ^ 3 * D (s₀ + 1) / S ^ 3 = ((16 / 3 : ℝ) * Λ * s ^ 3 / S ^ 3) * D (s₀ + 1) := by ring
      _ ≤ ((16 / 3 : ℝ) * Λ * s ^ 3 / S ^ 3) * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ)) := h
  -- step 2: s³ ≤ 15625 H³/Λ³
  have hsq : s ≤ 25 * H / Λ := hs'
  have hspow := pow_le_pow_left₀ hs0 hsq 3
  have hcube : (25 * H / Λ) ^ 3 = 15625 * H ^ 3 / Λ ^ 3 := by
    rw [div_pow]; ring
  rw [hcube] at hspow
  have hstep2 : ((16 / 3 : ℝ) * Λ * s ^ 3 / S ^ 3) * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ))
      ≤ ((16 / 3 : ℝ) * Λ * (15625 * H ^ 3 / Λ ^ 3) / S ^ 3)
          * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ)) := by
    have hq : Λ * s ^ 3 / S ^ 3 ≤ Λ * (15625 * H ^ 3 / Λ ^ 3) / S ^ 3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hspow hΛ.le) hS3.le
    have h := mul_le_mul_of_nonneg_right hq hX0
    calc ((16 / 3 : ℝ) * Λ * s ^ 3 / S ^ 3) * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ))
        = (16 / 3 : ℝ) * ((Λ * s ^ 3 / S ^ 3) * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ))) := by ring
      _ ≤ (16 / 3 : ℝ) * ((Λ * (15625 * H ^ 3 / Λ ^ 3) / S ^ 3)
          * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ))) :=
          mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 16 / 3 by norm_num)
      _ = ((16 / 3 : ℝ) * Λ * (15625 * H ^ 3 / Λ ^ 3) / S ^ 3)
          * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ)) := by ring
  -- step 3: a common denominator
  have hrewrite : ((16 / 3 : ℝ) * Λ * (15625 * H ^ 3 / Λ ^ 3) / S ^ 3)
        * (Real.exp (-3) * D 1 + 4 * β ^ 2 / Λ ^ 2 + V2 / (H * Λ))
      = ((250000 / 3 : ℝ) * Real.exp (-3) * H ^ 3 * D 1 + (250000 / 3 : ℝ) * 4 * H ^ 3 * β ^ 2 / Λ ^ 2
          + (250000 / 3 : ℝ) * H ^ 2 * V2 / Λ) / (Λ ^ 2 * S ^ 3) := by
    field_simp [hΛ.ne', hH.ne', hS0.ne'] ; try ring
  -- the bias piece
  have hT2 : (250000 / 3 : ℝ) * 4 * H ^ 3 * β ^ 2 / Λ ^ 2 ≤ 333334 * H ^ 3 * β ^ 2 / Λ ^ 2 := by
    have h : (250000 / 3 : ℝ) * 4 ≤ 333334 := by norm_num
    have hprod : 0 ≤ H ^ 3 * β ^ 2 / Λ ^ 2 := by positivity
    calc (250000 / 3 : ℝ) * 4 * H ^ 3 * β ^ 2 / Λ ^ 2 = ((250000 / 3 : ℝ) * 4) * (H ^ 3 * β ^ 2 / Λ ^ 2) := by ring
      _ ≤ 333334 * (H ^ 3 * β ^ 2 / Λ ^ 2) := mul_le_mul_of_nonneg_right h hprod
      _ = 333334 * H ^ 3 * β ^ 2 / Λ ^ 2 := by ring
  -- the variance piece: H / Λ ≤ S / 48
  have hHL : 48 * H ≤ S * Λ := by
    have h24 : 24 * H ≤ s * Λ := (div_le_iff₀ hΛ).mp hs
    have h2' : 2 * s ≤ S := by dsimp [S, s]; exact_mod_cast h2
    have hs0' : 0 ≤ s * Λ := by positivity
    nlinarith
  have hdiv : H / Λ ≤ S / 48 := (div_le_div_iff₀ hΛ (by norm_num : (0 : ℝ) < 48)).mpr (by linarith)
  have hC1 : H ^ 2 / Λ ^ 2 ≤ S ^ 2 / 2304 := by
    calc H ^ 2 / Λ ^ 2 = (H / Λ) ^ 2 := by rw [div_pow]
      _ ≤ (S / 48) ^ 2 := pow_le_pow_left₀ (by positivity) hdiv 2
      _ = S ^ 2 / 2304 := by rw [div_pow]; norm_num
  have hC2 : (250000 / 3 : ℝ) * (H ^ 2 / Λ ^ 2) ≤ (3617 / 100 : ℝ) * S ^ 2 := by
    calc (250000 / 3 : ℝ) * (H ^ 2 / Λ ^ 2) ≤ (250000 / 3 : ℝ) * (S ^ 2 / 2304) :=
          mul_le_mul_of_nonneg_left hC1 (by norm_num)
      _ = (250000 / (3 * 2304) : ℝ) * S ^ 2 := by ring
      _ ≤ (3617 / 100 : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hT3 : (250000 / 3 : ℝ) * H ^ 2 * V2 / Λ / (Λ ^ 2 * S ^ 3) ≤ (3617 / 100 : ℝ) * V2 / (Λ * S) := by
    rw [div_div, show Λ * (Λ ^ 2 * S ^ 3) = Λ ^ 3 * S ^ 3 by ring]
    rw [div_le_div_iff₀ (by positivity : 0 < Λ ^ 3 * S ^ 3) (by positivity : 0 < Λ * S)]
    have h := mul_le_mul_of_nonneg_right hC2 (mul_nonneg hV2 (sq_nonneg Λ))
    have h' := mul_le_mul_of_nonneg_right h (mul_nonneg hΛ.le hS0.le)
    calc ((250000 / 3 : ℝ) * H ^ 2 * V2) * (Λ * S)
        = ((250000 / 3 : ℝ) * (H ^ 2 / Λ ^ 2)) * (V2 * Λ ^ 2) * (Λ * S) := by
          field_simp [hΛ.ne']
      _ ≤ ((3617 / 100 : ℝ) * S ^ 2) * (V2 * Λ ^ 2) * (Λ * S) := h'
      _ = ((3617 / 100 : ℝ) * V2) * (Λ ^ 3 * S ^ 3) := by ring
  -- combine
  have hsplit3 : (((250000 / 3 : ℝ) * Real.exp (-3) * H ^ 3 * D 1 + (250000 / 3 : ℝ) * 4 * H ^ 3 * β ^ 2 / Λ ^ 2
          + (250000 / 3 : ℝ) * H ^ 2 * V2 / Λ) / (Λ ^ 2 * S ^ 3))
      = ((250000 / 3 : ℝ) * Real.exp (-3) * H ^ 3 * D 1) / (Λ ^ 2 * S ^ 3)
        + ((250000 / 3 : ℝ) * 4 * H ^ 3 * β ^ 2 / Λ ^ 2) / (Λ ^ 2 * S ^ 3)
        + ((250000 / 3 : ℝ) * H ^ 2 * V2 / Λ) / (Λ ^ 2 * S ^ 3) := by ring
  have hdivpos : 0 < Λ ^ 2 * S ^ 3 := by positivity
  have hT2' : ((250000 / 3 : ℝ) * 4 * H ^ 3 * β ^ 2 / Λ ^ 2) / (Λ ^ 2 * S ^ 3)
      ≤ (333334 * H ^ 3 * β ^ 2 / Λ ^ 2) / (Λ ^ 2 * S ^ 3) := div_le_div_of_nonneg_right hT2 hdivpos.le
  have hT12 : ((250000 / 3 : ℝ) * Real.exp (-3) * H ^ 3 * D 1) / (Λ ^ 2 * S ^ 3)
        + (333334 * H ^ 3 * β ^ 2 / Λ ^ 2) / (Λ ^ 2 * S ^ 3)
      = ((250000 / 3 : ℝ) * Real.exp (-3) * H ^ 3 * D 1 + 333334 * H ^ 3 * β ^ 2 / Λ ^ 2) / (Λ ^ 2 * S ^ 3) := by ring
  have h421 : 384 * V2 / (Λ * S) + (3617 / 100 : ℝ) * V2 / (Λ * S) ≤ 421 * V2 / (Λ * S) := by
    have h : (384 : ℝ) + 3617 / 100 ≤ 421 := by norm_num
    calc 384 * V2 / (Λ * S) + (3617 / 100 : ℝ) * V2 / (Λ * S)
        = ((384 : ℝ) + 3617 / 100) * (V2 / (Λ * S)) := by ring
      _ ≤ 421 * (V2 / (Λ * S)) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = 421 * V2 / (Λ * S) := by ring
  dsimp [S, s] at hmid
  linarith
