module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push

/-!

# Gauss–Southwell coordinate descent with a biased oracle and a stopping rule

Research draft `closed-loop-calibration`,
Theorem 9 and the arithmetic of Corollary 9a, in an abstract real-vector form.

Setting: `f : (ι → ℝ) → ℝ` with a "true gradient" `grad`, coordinate-wise smooth with constant
`L` in the sense `f (θ + Pi.single j t) ≤ f θ + t * grad θ j + L / 2 * t ^ 2`. An oracle returns
`ĝ` with `|ĝ j - grad θ j| ≤ B` for every coordinate. GS-CD(τ): if every `|ĝ k| ≤ τ` stop;
otherwise pick `j` with maximal `|ĝ j|` and move `θ ← θ + Pi.single j (-ĝ j / L)`.

Proved here:

* `step_decrease` — one update with `|ĝ j| > τ > 2B` decreases `f` by at least
  `τ (τ - 2B) / (2L)`.
* `GSRun.updates_mul_le` — if the stopping test failed at every round `s < U`, then
  `U * (τ (τ - 2B) / (2L)) ≤ f θ₀ - fmin` for any lower bound `fmin` of `f`.
* `GSRun.exists_stop_le` — the test passes at some round
  `r ≤ ⌊(f θ₀ - fmin) / (τ (τ - 2B) / (2L))⌋₊`.
* `abs_grad_le_of_stop` — at a stop, every `|grad θ j| ≤ τ + B`.
* `ledger_tau_add`, `ledger_margin` — Corollary 9a arithmetic: with `B = β s`, `τ = β (ε - s)`,
  `s ≤ ε / 6`: `τ + B = β ε`, `2B < τ` and `τ (τ - 2B) ≥ (5/12) β² ε²`.

Not covered: the quantum second-derivative bound giving `L = β²` (Lemma 1 / Theorem 9 proof),
the concentration and union bound of Theorem 10, and the existence of the oracle.
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

variable {ι : Type*} [DecidableEq ι]

/-- Coordinate-wise quadratic upper bound with constant `L` relative to `grad`. -/
def CoordSmooth (f : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → ι → ℝ) (L : ℝ) : Prop :=
  ∀ θ j t, f (θ + Pi.single j t) ≤ f θ + t * grad θ j + L / 2 * t ^ 2

/-- Scalar core of Theorem 9: a biased coordinate step with a large observed coordinate
decreases the quadratic model by at least `τ (τ - 2B) / (2L)`. -/
theorem step_decrease_real (L B τ g b : ℝ) (hL : 0 < L) (hb : |b| ≤ B) (hτ : 2 * B < τ)
    (hg : τ < |g|) :
    (-g / L) * (g - b) + L / 2 * (-g / L) ^ 2 ≤ -(τ * (τ - 2 * B) / (2 * L)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg b) hb
  have hτ0 : 0 < τ := by linarith
  have key : τ * (τ - 2 * B) ≤ g ^ 2 - 2 * g * b := by
    have h1 : g * b ≤ |g| * |b| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |g| * |b| ≤ |g| * B := mul_le_mul_of_nonneg_left hb (abs_nonneg g)
    have h3 : g ^ 2 = |g| ^ 2 := (sq_abs g).symm
    have h4 : τ * (τ - 2 * B) ≤ |g| * (|g| - 2 * B) := by
      apply mul_le_mul (le_of_lt hg) (by linarith) (by linarith) (abs_nonneg g)
    nlinarith
  have e : (-g / L) * (g - b) + L / 2 * (-g / L) ^ 2 = -((g ^ 2 - 2 * g * b) / (2 * L)) := by
    field_simp; ring
  rw [e, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right key (by linarith)

/-- One Gauss–Southwell update decreases `f` by at least `τ (τ - 2B) / (2L)`. -/
theorem step_decrease {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → ι → ℝ} {L B τ : ℝ}
    (hs : CoordSmooth f grad L) (hL : 0 < L) (hτ : 2 * B < τ) (θ ĝ : ι → ℝ) (j : ι)
    (hb : |ĝ j - grad θ j| ≤ B) (hg : τ < |ĝ j|) :
    f (θ + Pi.single j (-ĝ j / L)) ≤ f θ - τ * (τ - 2 * B) / (2 * L) := by
  have h := hs θ j (-ĝ j / L)
  have hcore := step_decrease_real L B τ (ĝ j) (ĝ j - grad θ j) hL hb hτ hg
  have e : grad θ j = ĝ j - (ĝ j - grad θ j) := by ring
  rw [e] at h
  linarith

omit [DecidableEq ι] in
/-- At a stop (`|ĝ k| ≤ τ` for all `k`) with per-coordinate bias `≤ B`, the true gradient is
`≤ τ + B` in every coordinate. -/
theorem abs_grad_le_of_stop {g ĝ : ι → ℝ} {B τ : ℝ} (hstop : ∀ k, |ĝ k| ≤ τ)
    (hb : ∀ k, |ĝ k - g k| ≤ B) (k : ι) : |g k| ≤ τ + B := by
  have := abs_sub_abs_le_abs_sub (g k) (ĝ k)
  rw [abs_sub_comm (g k) (ĝ k)] at this
  linarith [hstop k, hb k]

/-- A run of GS-CD(τ): iterates `θ`, oracle answers `ĝ` with per-coordinate bias `≤ B`,
Gauss–Southwell selections `sel`, and the update rule. -/
structure GSRun (f : (ι → ℝ) → ℝ) (grad : (ι → ℝ) → ι → ℝ) (L B : ℝ) where
  θ : ℕ → ι → ℝ
  ĝ : ℕ → ι → ℝ
  sel : ℕ → ι
  bias : ∀ r k, |ĝ r k - grad (θ r) k| ≤ B
  greedy : ∀ r k, |ĝ r k| ≤ |ĝ r (sel r)|
  update : ∀ r, θ (r + 1) = θ r + Pi.single (sel r) (-ĝ r (sel r) / L)

/-- The stopping test of GS-CD(τ) at round `r`. -/
def GSRun.Stops {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → ι → ℝ} {L B : ℝ}
    (R : GSRun f grad L B) (τ : ℝ) (r : ℕ) : Prop :=
  ∀ k, |R.ĝ r k| ≤ τ

/-- If the test failed at every round `s < U`, the potential dropped by `U` margins. -/
theorem GSRun.le_sub_mul {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → ι → ℝ} {L B τ : ℝ}
    (R : GSRun f grad L B) (hs : CoordSmooth f grad L) (hL : 0 < L) (hτ : 2 * B < τ) :
    ∀ U : ℕ, (∀ s < U, ¬ R.Stops τ s) →
      f (R.θ U) ≤ f (R.θ 0) - U * (τ * (τ - 2 * B) / (2 * L)) := by
  intro U
  induction U with
  | zero => intro _; simp
  | succ U ih =>
    intro hfail
    have hprev := ih (fun s hs' => hfail s (Nat.lt_succ_of_lt hs'))
    have hU : ¬ R.Stops τ U := hfail U (Nat.lt_succ_self U)
    unfold GSRun.Stops at hU
    push Not at hU
    obtain ⟨k, hk⟩ := hU
    have hsel : τ < |R.ĝ U (R.sel U)| := lt_of_lt_of_le hk (R.greedy U k)
    have hstep := step_decrease hs hL hτ (R.θ U) (R.ĝ U) (R.sel U) (R.bias U (R.sel U)) hsel
    rw [R.update U]
    push_cast
    linarith

/-- Update count bound: `U * margin ≤ f θ₀ - fmin` whenever the test failed for `s < U`. -/
theorem GSRun.updates_mul_le {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → ι → ℝ} {L B τ fmin : ℝ}
    (R : GSRun f grad L B) (hs : CoordSmooth f grad L) (hL : 0 < L) (hτ : 2 * B < τ)
    (hmin : ∀ θ, fmin ≤ f θ) (U : ℕ) (hfail : ∀ s < U, ¬ R.Stops τ s) :
    U * (τ * (τ - 2 * B) / (2 * L)) ≤ f (R.θ 0) - fmin := by
  have := R.le_sub_mul hs hL hτ U hfail
  linarith [hmin (R.θ U)]

/-- GS-CD(τ) stops at some round `r ≤ ⌊(f θ₀ - fmin) / margin⌋₊`. -/
theorem GSRun.exists_stop_le {f : (ι → ℝ) → ℝ} {grad : (ι → ℝ) → ι → ℝ} {L B τ fmin : ℝ}
    [Nonempty ι] (R : GSRun f grad L B) (hs : CoordSmooth f grad L) (hL : 0 < L)
    (hτ : 2 * B < τ) (hmin : ∀ θ, fmin ≤ f θ) :
    ∃ r ≤ ⌊(f (R.θ 0) - fmin) / (τ * (τ - 2 * B) / (2 * L))⌋₊, R.Stops τ r := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (R.bias 0 (Classical.arbitrary ι))
  have hc : 0 < τ * (τ - 2 * B) / (2 * L) := by
    apply div_pos _ (by linarith)
    apply mul_pos <;> linarith
  set N := ⌊(f (R.θ 0) - fmin) / (τ * (τ - 2 * B) / (2 * L))⌋₊ with hN
  by_contra hno
  push Not at hno
  have hfail : ∀ s < N + 1, ¬ R.Stops τ s := fun s hs' => hno s (Nat.lt_succ_iff.mp hs')
  have h := R.updates_mul_le hs hL hτ hmin (N + 1) hfail
  have hlt : (f (R.θ 0) - fmin) / (τ * (τ - 2 * B) / (2 * L)) < ((N + 1 : ℕ) : ℝ) := by
    rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hc] at hlt
  linarith

/-- Corollary 9a arithmetic: the output tolerance `τ + B` equals `β ε`. -/
theorem ledger_tau_add (β ε s : ℝ) : β * (ε - s) + β * s = β * ε := by ring

/-- Corollary 9a arithmetic: for `s ≤ ε / 6`, `2B < τ` and the per-update margin is at least
`(5/12) β² ε²`. -/
theorem ledger_margin (β ε s : ℝ) (hβ : 0 < β) (hε : 0 < ε) (hs : s ≤ ε / 6) :
    2 * (β * s) < β * (ε - s) ∧
      5 / 12 * β ^ 2 * ε ^ 2 ≤ β * (ε - s) * (β * (ε - s) - 2 * (β * s)) := by
  constructor
  · nlinarith
  · have h1 : 5 / 6 * ε ≤ ε - s := by linarith
    have h2 : 1 / 2 * ε ≤ ε - 3 * s := by linarith
    have e : β * (ε - s) * (β * (ε - s) - 2 * (β * s)) = β ^ 2 * ((ε - s) * (ε - 3 * s)) := by
      ring
    rw [e]
    have h3 : 5 / 6 * ε * (1 / 2 * ε) ≤ (ε - s) * (ε - 3 * s) :=
      mul_le_mul h1 h2 (by linarith) (by linarith)
    nlinarith [sq_nonneg β]

end QuantumMachineLearning.QuantumBoltzmannTraining
