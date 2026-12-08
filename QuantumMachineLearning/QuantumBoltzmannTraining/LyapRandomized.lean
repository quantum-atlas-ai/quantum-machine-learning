module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The randomized-sweep contraction core (round 88): `RandLyapSetup`

Theorem 88.1 of the round-88 draft ("Randomized sweeps on non-quadratic strongly convex losses")
replaces the fixed sweep order of round 69 by a fresh uniform permutation at every sweep, and turns
the two `m`'s of the round-69 count into one. This file is the abstract core of that theorem: it
records the four expectation-level inequalities (i)--(iv) of the draft as the fields of
`RandLyapSetup` and proves the contraction chain that the draft derives from them.

* `contraction_in_expectation` — one sweep contracts the expected potential at rate
  `c_F = λ_min / (2 m Λ)` up to the floor `B_g ^ 2 / (2 Λ)` (Lemma 88.4, (2.9));
* `contraction_above_threshold` — the `(i) + (ii) + (iii)` budget chain, under `2 β₀ ≤ E k` and
  `R′ ≤ E k`, gives the weaker round-69 rate with `γ → Γ`, namely `λ_min / (16 Λ Γ ^ 2 m ^ 2)`;
  `cBudget_le_cF` records that this route cannot reach `c_F`, which is why `c_F` is carried by the
  uniform-first-coordinate field `bulk` (round-88 §2.4, remark (i));
* `geo_decay` — `V n ≤ (1 - c_F) ^ n · V 0 + V_♭`, the fixed point being
  `V_♭ = m B_g ^ 2 / λ_min` ((2.10));
* `bad_sweep_decrease` / `exists_below_of_start` — every sweep with `E k ≥ τ` pays
  `δ_F = τ ^ 2 / (4 Γ Λ)`, so from an entry level `V_enter = 4 V_♭` the budget clock leaves
  `K_end` sweeps (Lemma 88.5, (2.13)--(2.14));
* `existence` — within `K_F = K_♭ + K_end` sweeps some head has `E k < τ`
  (Theorem 88.1, (3.1)).
* **Conservatisation note.** The `+ 1` in `K_♭` makes `K_F` one sweep larger than the paper's
  (3.1); this is a conservatisation and does not change the exponent.

## The constants, derived on paper first (round-88 §1–§2)

The ledger is round 69's: `β₀ = b∞ + g`, `R′ = ε / 2`, `B_g = R′ + b∞ + g = R′ + β₀`. The
hypothesis `2 β₀ ≤ R′` is the paper's `b∞ + g ≤ ε / 4`; it makes `τ = max (2 β₀) R′ = R′` and the
linear budget `ρ_g = R′ - β₀ ≥ τ / 2`, so no `max` appears below.

* `c_F := λ_min / (2 m Λ) = 1 / (2 m κ_CD)` (Lemma 88.4, (2.9)). It contains **no** `Γ`: the first
  coordinate of a fresh permutation has no predecessor, so the backward-accounting drift never enters
  the bulk (§2.4, remark (i)). This is where the migration buys its `m`, hence the title of the
  round (`m³ → m²`).
* `Γ := max 1 γ` with `γ = Λ_off / Λ`. It appears in exactly two places: the sharp backward
  accounting `E k ≤ β₀ + Γ · S k` (Lemma 88.2, (2.5), improving round 86's `1 + γ`), and the endgame
  budget `δ_F = τ ^ 2 / (4 Γ Λ)` (Lemma 88.5, (2.13)).
* the floor `d := B_g ^ 2 / (2 Λ)`, the fixed point `V_♭ := d / c_F = m B_g ^ 2 / λ_min` ((2.10)),
  and the entry level `V_enter := 4 V_♭` (Lemma 88.5);
* `K_♭ := ⌈ (1 / c_F) · log (2 λ_min V̄⁰ / (m B_g ^ 2)) ⌉ + 1`, which is
  `⌈ (1 / c_F) · log (2 V̄⁰ / V_♭) ⌉ + 1` ((2.10); the `+ 1` makes the ceiling overshoot strict, as
  in round 69);
* `K_end := ⌈ V_enter / δ_F ⌉ + 1 = ⌈ 16 Γ m κ_CD (B_g / τ) ^ 2 ⌉ + 1 ≤ ⌈ 36 Γ m κ_CD ⌉ + 1`
  ((2.14); the `36` uses `B_g ≤ 3 τ / 2`);
* `K_F := K_♭ + K_end` ((3.1)).

**What `(i) + (ii) + (iii)` alone give.** That chain is
`E[Σ ξ_j ^ 2] ≥ (E k - β₀) ^ 2 / (Γ ^ 2 m)` (Cauchy–Schwarz on `S k = Σ |ξ_j|`), then (i), then
(iii), so `V (k+1) ≤ V k - λ_min V k / (16 Λ Γ ^ 2 m ^ 2)`: the round-69 rate with `γ → Γ`, hence
*two* factors of `Γ` and one extra `m`. It is strictly weaker than `c_F` and `cBudget_le_cF` records
the gap. The draft removes both losses by averaging the **first** coordinate of the fresh
permutation, which is the content of the field `bulk` (the abstract form of (2.11)--(2.12)). Stating
`c_F` off the budget chain would have been false, so both routes are formalised and the weaker one is
marked as such.

## What is a field and what is proved

The fields are the paper's four inequalities, one for one: `expect_decrease` (i), `drift` (ii),
`lower_cond` / `upper` (iii), and the uniform-first-coordinate average `bulk` together with `grad`
behind (iv); plus the linear part `linear_decrease` of (2.1) and the Cauchy–Schwarz step `jensen`.
Everything the paper derives from them is proved here: the two contractions, the geometric decay,
the two clocks and the `K_F` count. The closing residual step `max_j |f_j| ≤ R′ + τ = ε` needs the
coordinates of `f` and is outside this abstraction, so the statements stop at `E k < τ` (with
`R′ + τ = ε`).

**Probability `≥ 1/2`.** Theorem 88.1 obtains its `1/2` from Markov applied to (2.10),
`P(V_{K_♭} > V_enter) ≤ 1/2`, after which Lemma 88.5 is deterministic. This file states the
expectation-level skeleton and takes the Markov event as the hypothesis `V k₀ ≤ V_enter` of
`exists_below_of_start`; `existence` discharges that hypothesis unconditionally from the contraction
clock, which is the expectation-sense form of the theorem. The measure-theoretic Markov step itself
is not formalised here.
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- The round-88 abstract core: the expectation-level inequalities (i)--(iv) behind Theorem 88.1,
plus the linear part of (2.1). `V`, `S`, `E` are the paper's potential, movement and head excess;
`G` is `‖f(x_k)‖²` at the head and `Eξ` is `E[Σ_j ξ_j ^ 2]`. The fields are documented one by one
below; the statements of the draft are cited there. -/
structure RandLyapSetup where
  /-- `m`, the coordinate count (`m ≥ 1`). -/
  m : ℝ
  /-- `Λ`, the coordinate-smoothness constant of the step (`∂_jj F ≤ Λ` on `S₀`). -/
  Λ : ℝ
  /-- `λ_min`, the strong-convexity constant (`λ` is not a Lean identifier). -/
  lam : ℝ
  /-- `Λ_eig`, the eigen-smoothness constant (used only by `upper`, (2.7)). -/
  Λe : ℝ
  /-- `Γ = max 1 γ` with `γ = Λ_off / Λ`, the sharp drift constant of Lemma 88.2. -/
  Γ : ℝ
  /-- `β₀ = b∞ + g`, the bias-and-noise floor. -/
  β₀ : ℝ
  /-- `R = R′ = ε / 2`, the clipping band. -/
  R : ℝ
  /-- `m ≥ 1`. -/
  hm : 1 ≤ m
  /-- `Λ > 0`. -/
  hΛ : 0 < Λ
  /-- `λ_min > 0`. -/
  hlam : 0 < lam
  /-- `Λ_eig > 0`. -/
  hΛe : 0 < Λe
  /-- `Γ ≥ 1` (it is `max 1 γ`). -/
  hΓ : 1 ≤ Γ
  /-- `β₀ ≥ 0`. -/
  hβ : 0 ≤ β₀
  /-- `R′ > 0`. -/
  hR : 0 < R
  /-- `2 β₀ ≤ R′`: the paper's `b∞ + g ≤ ε / 4`; it makes `τ = R′` and `ρ_g ≥ τ / 2`. -/
  hβR : 2 * β₀ ≤ R
  /-- `λ_min ≤ 2 m Λ`: a side condition (not in the paper) making `c_F ≤ 1`, so that `1 - c_F` is
  a nonnegative contraction factor. Free in the application: `λ_min ≤ Λ ≤ m Λ`. -/
  hc : lam ≤ 2 * m * Λ
  /-- `V k = E[F(x^(k)) - F*]`, the potential at the head of sweep `k`. -/
  V : ℕ → ℝ
  /-- `S k = E[Σ_j |ξ_j|]`, the movement of sweep `k`. -/
  S : ℕ → ℝ
  /-- `E k = max_j (|f_j(x^(k))| - R′)_+`, the head excess of sweep `k`. -/
  E : ℕ → ℝ
  /-- `G k = ‖f(x^(k))‖²`, the squared gradient at the head. -/
  G : ℕ → ℝ
  /-- `Eξ k = E[Σ_j ξ_j ^ 2]`, the expected squared movement of sweep `k`. -/
  Eξ : ℕ → ℝ
  /-- `V k ≥ 0`. -/
  hV : ∀ k, 0 ≤ V k
  /-- `S k ≥ 0`. -/
  hS : ∀ k, 0 ≤ S k
  /-- `E k ≥ 0`. -/
  hE : ∀ k, 0 ≤ E k
  /-- `G k ≥ 0`. -/
  hG : ∀ k, 0 ≤ G k
  /-- `Eξ k ≥ 0`. -/
  hEξ : ∀ k, 0 ≤ Eξ k
  /-- **(i), Lemma 88.1 / (2.2)**: `E[V_{k+1}] ≤ E[V_k] - E[Σ_j ξ_j ^ 2] / (2 Λ)`. -/
  expect_decrease : ∀ k, V (k + 1) ≤ V k - Eξ k / (2 * Λ)
  /-- **Cauchy–Schwarz step of the budget chain**: `(E Σ_j |ξ_j|) ^ 2 / m ≤ E[Σ_j ξ_j ^ 2]`
  (this is `S k ^ 2 / m ≤ Eξ k`; it is *not* used by the `c_F` route). -/
  jensen : ∀ k, (S k) ^ 2 / m ≤ Eξ k
  /-- **(ii), Lemma 88.2 + (2.4)**: `E k ≤ β₀ + Γ · S k` with the sharp drift constant `Γ`. -/
  drift : ∀ k, E k ≤ β₀ + Γ * S k
  /-- **(iii), Lemma 88.3b / (2.8)**, conditional on `E k ≥ R′`: `λ_min V k / (2 m) ≤ E k ^ 2`. -/
  lower_cond : ∀ k, R ≤ E k → lam * V k / (2 * m) ≤ (E k) ^ 2
  /-- **(iii), Lemma 88.3a / (2.7)**: `E k ^ 2 ≤ 2 Λ_eig V k`. -/
  upper : ∀ k, (E k) ^ 2 ≤ 2 * Λe * V k
  /-- **Linear part of (2.1)**: `ρ_g S k / Λ ≤ V k - V_{k+1}` with `ρ_g = R′ - β₀`. -/
  linear_decrease : ∀ k, (R - β₀) * S k / Λ ≤ V k - V (k + 1)
  /-- **(iv), the abstract form of (2.11)--(2.12)**: averaging the uniform first coordinate of the
  fresh permutation gives `(1 / (2 Λ)) (‖f(x_k)‖² / (2 m) - B_g ^ 2) ≤ V k - V_{k+1}`. This, not the
  `(i) + (ii) + (iii)` chain, is what carries the rate `c_F` (Lemma 88.4). -/
  bulk : ∀ k, (1 / (2 * Λ)) * (G k / (2 * m) - (R + β₀) ^ 2) ≤ V k - V (k + 1)
  /-- **The `ℓ²` form of Lemma 88.3b** used by the bulk: `2 λ_min V k ≤ ‖f(x_k)‖²` (i.e.
  `2 λ_min V k ≤ G k`). -/
  grad : ∀ k, 2 * lam * V k ≤ G k

namespace RandLyapSetup

variable (h : RandLyapSetup)

/-- `B_g := R′ + b∞ + g = R + β₀` (round-88 §1.1, (1.3)). -/
noncomputable def Bg : ℝ := h.R + h.β₀

/-- The bulk contraction rate `c_F := λ_min / (2 m Λ) = 1 / (2 m κ_CD)` (Lemma 88.4, (2.9)). -/
noncomputable def cF : ℝ := h.lam / (2 * h.m * h.Λ)

/-- The additive floor `d := B_g ^ 2 / (2 Λ)` of the expectation recursion (2.9). -/
noncomputable def floorConst : ℝ := h.Bg ^ 2 / (2 * h.Λ)

/-- The fixed point `V_♭ := d / c_F = m B_g ^ 2 / λ_min` of (2.9) (round-88 §2.4). -/
noncomputable def Vflat : ℝ := h.floorConst / h.cF

/-- `ρ_g := R′ - b∞ - g = R - β₀`: the linear per-sweep budget of (2.1). -/
noncomputable def rho : ℝ := h.R - h.β₀

/-- `τ := max (2 β₀) R′`; the field `hβR` makes it `R′ = R`. -/
noncomputable def tau : ℝ := h.R

/-- The per-bad-sweep budget `δ_F := τ ^ 2 / (4 Γ Λ)` (Lemma 88.5, (2.13)). -/
noncomputable def delta : ℝ := h.tau ^ 2 / (4 * h.Γ * h.Λ)

/-- The entry level `V_enter := 4 V_♭ = 4 m B_g ^ 2 / λ_min` (Lemma 88.5). -/
noncomputable def Venter : ℝ := 4 * h.Vflat

/-- The argument of the contraction clock: `(1 / c_F) · log (2 V̄⁰ / V_♭)` ((2.10)). -/
noncomputable def KbArg : ℝ := (1 / h.cF) * Real.log (2 * h.V 0 / h.Vflat)

/-- The contraction clock `K_♭ := ⌈ (1 / c_F) log (2 V̄⁰ / V_♭) ⌉ + 1` ((2.10)). -/
noncomputable def Kb : ℕ := Nat.ceil h.KbArg + 1

/-- The endgame (budget) clock `K_end := ⌈ V_enter / δ_F ⌉ + 1` ((2.14)). -/
noncomputable def Kend : ℕ := Nat.ceil (h.Venter / h.delta) + 1

/-- The sweep count `K_F := K_♭ + K_end` of Theorem 88.1, (3.1). -/
noncomputable def KF : ℕ := h.Kb + h.Kend

/-- The exact constant of the `(i) + (ii) + (iii)` budget chain: `λ_min / (16 Λ Γ ^ 2 m ^ 2)`. -/
noncomputable def cBudget : ℝ := h.lam / (16 * h.Λ * h.Γ ^ 2 * h.m ^ 2)

lemma Bg_pos : 0 < h.Bg := by
  have h1 : 0 < h.R + h.β₀ := by linarith [h.hR, h.hβ]
  simpa only [Bg] using h1

lemma cF_pos : 0 < h.cF := by
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have hden : 0 < 2 * h.m * h.Λ := mul_pos (mul_pos (by norm_num) hm) h.hΛ
  simpa only [cF] using div_pos h.hlam hden

lemma cF_le_one : h.cF ≤ 1 := by
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have hden : 0 < 2 * h.m * h.Λ := mul_pos (mul_pos (by norm_num) hm) h.hΛ
  rw [cF, div_le_one hden]
  linarith [h.hc]

/-- `1 - c_F ≥ 0`: the contraction factor does not change sign (this is the only use of `hc`). -/
lemma one_sub_cF_nonneg : 0 ≤ 1 - h.cF := by linarith [h.cF_le_one]

lemma floorConst_pos : 0 < h.floorConst := by
  have hΛ2 : 0 < 2 * h.Λ := by linarith [h.hΛ]
  exact div_pos (pow_pos h.Bg_pos 2) hΛ2

lemma Vflat_pos : 0 < h.Vflat := by
  simpa only [Vflat] using div_pos h.floorConst_pos h.cF_pos

/-- `V_♭ = m B_g ^ 2 / λ_min`: the paper's closed form (2.10). -/
lemma Vflat_eq : h.Vflat = h.m * h.Bg ^ 2 / h.lam := by
  have hm0 : h.m ≠ 0 := (lt_of_lt_of_le zero_lt_one h.hm).ne'
  have hΛ0 : h.Λ ≠ 0 := h.hΛ.ne'
  have hlam0 : h.lam ≠ 0 := h.hlam.ne'
  simp only [Vflat, floorConst, cF]
  field_simp

lemma tau_pos : 0 < h.tau := by simpa only [tau] using h.hR

lemma delta_pos : 0 < h.delta := by
  have hΓ : 0 < h.Γ := lt_of_lt_of_le zero_lt_one h.hΓ
  have hden : 0 < 4 * h.Γ * h.Λ := mul_pos (mul_pos (by norm_num) hΓ) h.hΛ
  exact div_pos (pow_pos h.tau_pos 2) hden

lemma Venter_pos : 0 < h.Venter := by
  simpa only [Venter] using mul_pos (by norm_num : (0 : ℝ) < 4) h.Vflat_pos

lemma rho_nonneg : 0 ≤ h.rho := by
  have h1 : 0 ≤ h.R - h.β₀ := by linarith [h.hβR, h.hβ]
  simpa only [rho] using h1

/-- `β₀ ≤ τ / 2`, i.e. `ρ_g = τ - β₀ ≥ τ / 2`: this is where `hβR` is consumed by the endgame. -/
lemma beta_le_half_tau : h.β₀ ≤ h.tau / 2 := by
  have h2 : h.tau = h.R := rfl
  linarith [h.hβR]

/-- `B_g ≤ 3 τ / 2`, the paper's ledger bound behind the `36` in (2.14). -/
lemma Bg_le_three_halves : h.Bg ≤ 3 * h.tau / 2 := by
  have h1 : h.β₀ ≤ h.R / 2 := by linarith [h.hβR]
  have h2 : h.tau = h.R := rfl
  simp only [Bg]
  linarith

/-- **Lemma 88.4 / (2.9), at expectation level**: one randomized sweep contracts the expected
potential at rate `c_F = λ_min / (2 m Λ)`, up to the floor `B_g ^ 2 / (2 Λ)`.

Fed by the field `bulk` (the uniform-first-coordinate average (2.11)--(2.12)) and `grad` (the `ℓ²`
form of Lemma 88.3b). This is the `Γ`-free mechanism of the round: the first coordinate has no
predecessor, so no drift term enters. -/
theorem contraction_in_expectation (k : ℕ) :
    h.V (k + 1) ≤ (1 - h.cF) * h.V k + h.floorConst := by
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have h2m : 0 < 2 * h.m := by linarith
  -- `G k / (2 m) ≥ λ_min V k / m`
  have hG : h.lam * h.V k / h.m ≤ h.G k / (2 * h.m) := by
    have h1 : (2 * h.lam * h.V k) / (2 * h.m) ≤ h.G k / (2 * h.m) :=
      div_le_div_of_nonneg_right (h.grad k) h2m.le
    have h2 : (2 * h.lam * h.V k) / (2 * h.m) = h.lam * h.V k / h.m := by
      rw [show 2 * h.lam * h.V k = 2 * (h.lam * h.V k) by ring]
      exact mul_div_mul_left _ _ (by norm_num)
    rwa [h2] at h1
  -- `(1 / 2Λ) (λ_min V k / m - B_g ^ 2) ≤ V k - V (k+1)`
  have hstep : (1 / (2 * h.Λ)) * (h.lam * h.V k / h.m - h.Bg ^ 2) ≤ h.V k - h.V (k + 1) := by
    have hpos : (0 : ℝ) < 1 / (2 * h.Λ) := by
      have h2Λ : 0 < 2 * h.Λ := by linarith [h.hΛ]
      exact div_pos one_pos h2Λ
    have hmono : h.lam * h.V k / h.m - h.Bg ^ 2
        ≤ h.G k / (2 * h.m) - (h.R + h.β₀) ^ 2 := by
      have hBg : h.Bg = h.R + h.β₀ := rfl
      rw [hBg]
      linarith [hG]
    have hmul := mul_le_mul_of_nonneg_left hmono hpos.le
    have hbulk := h.bulk k
    linarith
  have hgoal : (1 - h.cF) * h.V k + h.floorConst
      = h.V k - (1 / (2 * h.Λ)) * (h.lam * h.V k / h.m - h.Bg ^ 2) := by
    simp only [cF, floorConst, Bg]
    field_simp; ring
  rw [hgoal]
  linarith [hstep]

/-- **The `(i) + (ii) + (iii)` budget chain**, under `2 β₀ ≤ E k` and `R′ ≤ E k`: one sweep contracts
at the honest rate `λ_min / (16 Λ Γ ^ 2 m ^ 2)`.

This is round-69's contraction migrated to general `F` with `γ → Γ` (Lemma 88.2), and it is what
round 88's `(i) + (ii) + (iii)` sketch actually proves:
`E[Σ ξ²] ≥ (E k - β₀) ^ 2 / (Γ ^ 2 m)`, then (i), then (iii). It is strictly weaker than
`contraction_in_expectation`, see `cBudget_le_cF`; the missing factor is the uniform first
coordinate (the field `bulk`). -/
theorem contraction_above_threshold {k : ℕ} (hβ : 2 * h.β₀ ≤ h.E k) (hR : h.R ≤ h.E k) :
    h.V (k + 1) ≤ (1 - h.cBudget) * h.V k := by
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have hΓ : 0 < h.Γ := lt_of_lt_of_le zero_lt_one h.hΓ
  -- (ii) inverted: `S k ≥ (E k - β₀) / Γ`
  have hS : (h.E k - h.β₀) / h.Γ ≤ h.S k := by
    rw [div_le_iff₀ hΓ]
    linarith [h.drift k]
  -- and `E k - β₀ ≥ E k / 2`, since `2 β₀ ≤ E k`
  have hE2 : h.E k / 2 ≤ h.E k - h.β₀ := by linarith
  have hS' : h.E k / (2 * h.Γ) ≤ h.S k := by
    have h1 : (h.E k / 2) / h.Γ ≤ (h.E k - h.β₀) / h.Γ :=
      div_le_div_of_nonneg_right hE2 hΓ.le
    have h2 : (h.E k / 2) / h.Γ = h.E k / (2 * h.Γ) := by rw [div_div]
    linarith [h1, h2, hS]
  -- Cauchy–Schwarz: `E[Σ ξ²] ≥ E k ^ 2 / (4 Γ ^ 2 m)`
  have hEξ : (h.E k) ^ 2 / (4 * h.Γ ^ 2 * h.m) ≤ h.Eξ k := by
    have h2Γ : 0 < 2 * h.Γ := by linarith
    have hSsq : (h.E k) ^ 2 / (4 * h.Γ ^ 2) ≤ (h.S k) ^ 2 := by
      have h1 : (h.E k / (2 * h.Γ)) ^ 2 ≤ (h.S k) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (h.hE k) h2Γ.le) hS' 2
      have h2 : (2 * h.Γ) ^ 2 = 4 * h.Γ ^ 2 := by ring
      rwa [div_pow, h2] at h1
    have h1 : (h.E k) ^ 2 / (4 * h.Γ ^ 2) / h.m ≤ (h.S k) ^ 2 / h.m :=
      div_le_div_of_nonneg_right hSsq hm.le
    have h2 : (h.E k) ^ 2 / (4 * h.Γ ^ 2) / h.m = (h.E k) ^ 2 / (4 * h.Γ ^ 2 * h.m) := by
      rw [div_div]
    linarith [h1, h2, h.jensen k]
  -- (iii) lower: `λ_min V k / (2 m) ≤ E k ^ 2`
  have hlow : h.lam * h.V k / (2 * h.m) ≤ (h.E k) ^ 2 := h.lower_cond k hR
  -- assemble: `λ_min V k / (16 Λ Γ² m²) ≤ Eξ k / (2 Λ)`
  have hΛ2 : (0 : ℝ) < 2 * h.Λ := by linarith [h.hΛ]
  have hEm : (h.lam * h.V k / (2 * h.m)) / (4 * h.Γ ^ 2 * h.m) ≤ h.Eξ k := by
    have hden : 0 ≤ 4 * h.Γ ^ 2 * h.m :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg h.Γ)) hm.le
    have h1 : (h.lam * h.V k / (2 * h.m)) / (4 * h.Γ ^ 2 * h.m)
        ≤ (h.E k) ^ 2 / (4 * h.Γ ^ 2 * h.m) :=
      div_le_div_of_nonneg_right hlow hden
    linarith [h1, hEξ]
  have hkey : h.lam * h.V k / (16 * h.Λ * h.Γ ^ 2 * h.m ^ 2) ≤ h.Eξ k / (2 * h.Λ) := by
    have hdiv := div_le_div_of_nonneg_right hEm hΛ2.le
    have hden : (h.lam * h.V k / (2 * h.m)) / (4 * h.Γ ^ 2 * h.m) / (2 * h.Λ)
        = h.lam * h.V k / (16 * h.Λ * h.Γ ^ 2 * h.m ^ 2) := by
      field_simp; ring
    rwa [hden] at hdiv
  have hdec := h.expect_decrease k
  have hgoal : (1 - h.cBudget) * h.V k
      = h.V k - h.lam * h.V k / (16 * h.Λ * h.Γ ^ 2 * h.m ^ 2) := by
    simp only [cBudget]
    field_simp
  rw [hgoal]
  linarith [hdec, hkey]

/-- **Lemma 88.3a / (2.7), the closing step**: a small potential forces a small head excess. -/
theorem small_potential_small_excess {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (hv : h.V k < σ ^ 2 / (2 * h.Λe)) : h.E k < σ := by
  have hΛ : 0 < 2 * h.Λe := by linarith [h.hΛe]
  have hkey : 2 * h.Λe * h.V k < σ ^ 2 := by
    rw [lt_div_iff₀ hΛ] at hv
    linarith
  have hsq : (h.E k) ^ 2 < σ ^ 2 := by linarith [h.upper k]
  have habs : |h.E k| < |σ| := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg (h.hE k), abs_of_pos hσ] at habs

/-- **Geometric decay (2.10)**: `V n ≤ (1 - c_F) ^ n · V 0 + V_♭` for every `n`, with the fixed
point `V_♭ = m B_g ^ 2 / λ_min`. -/
theorem geo_decay (n : ℕ) :
    h.V n ≤ (1 - h.cF) ^ n * h.V 0 + h.Vflat := by
  have h1c : 0 ≤ 1 - h.cF := h.one_sub_cF_nonneg
  have hcF0 : h.cF ≠ 0 := h.cF_pos.ne'
  have key : ∀ n : ℕ, h.V n ≤ (1 - h.cF) ^ n * h.V 0
      + h.floorConst * (1 - (1 - h.cF) ^ n) / h.cF := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hstep := h.contraction_in_expectation n
        have hsum : h.floorConst * (1 - (1 - h.cF) ^ (n + 1)) / h.cF
            = (1 - h.cF) * (h.floorConst * (1 - (1 - h.cF) ^ n) / h.cF) + h.floorConst := by
          rw [pow_succ]
          field_simp; ring
        calc h.V (n + 1) ≤ (1 - h.cF) * h.V n + h.floorConst := hstep
          _ ≤ (1 - h.cF) * ((1 - h.cF) ^ n * h.V 0
                + h.floorConst * (1 - (1 - h.cF) ^ n) / h.cF) + h.floorConst := by
              have h1 := mul_le_mul_of_nonneg_left ih h1c
              linarith
          _ = (1 - h.cF) ^ (n + 1) * h.V 0
                + h.floorConst * (1 - (1 - h.cF) ^ (n + 1)) / h.cF := by
              rw [hsum, pow_succ]
              ring
  calc h.V n ≤ (1 - h.cF) ^ n * h.V 0
        + h.floorConst * (1 - (1 - h.cF) ^ n) / h.cF := key n
    _ ≤ (1 - h.cF) ^ n * h.V 0 + h.Vflat := by
        have hle : h.floorConst * (1 - (1 - h.cF) ^ n) / h.cF ≤ h.floorConst / h.cF := by
          have h2 : (1 - (1 - h.cF) ^ n) ≤ 1 := by
            have h3 : 0 ≤ (1 - h.cF) ^ n := pow_nonneg h1c n
            linarith
          have h3 : h.floorConst * (1 - (1 - h.cF) ^ n) ≤ h.floorConst * 1 :=
            mul_le_mul_of_nonneg_left h2 h.floorConst_pos.le
          calc h.floorConst * (1 - (1 - h.cF) ^ n) / h.cF
              ≤ h.floorConst * 1 / h.cF := div_le_div_of_nonneg_right h3 h.cF_pos.le
            _ = h.floorConst / h.cF := by rw [mul_one]
        have hVf : h.Vflat = h.floorConst / h.cF := rfl
        linarith

/-- **The Markov event of Theorem 88.1, (2.10)**: at the contraction clock the expected potential is
at most `2 V_♭`, hence at most the entry level `V_enter = 4 V_♭`. -/
theorem Kb_entry : h.V h.Kb ≤ h.Venter := by
  have hVf : 0 < h.Vflat := h.Vflat_pos
  rcases eq_or_lt_of_le (h.hV 0) with h0 | h0
  · have hgeo := h.geo_decay h.Kb
    rw [← h0] at hgeo
    simp only [mul_zero, zero_add] at hgeo
    have h2 := h.Vflat_pos
    simp only [Venter]
    linarith
  · have hgeo := h.geo_decay h.Kb
    have hKb : (h.Kb : ℝ) = (Nat.ceil h.KbArg : ℝ) + 1 := by
      simp only [Kb]
      push_cast
      ring
    have hz : h.KbArg ≤ (Nat.ceil h.KbArg : ℝ) := Nat.le_ceil h.KbArg
    have hmul : h.cF * h.KbArg + h.cF ≤ h.cF * (h.Kb : ℝ) := by
      rw [hKb]
      nlinarith [h.cF_pos, hz]
    have hck : h.cF * h.KbArg = Real.log (2 * h.V 0 / h.Vflat) := by
      simp only [KbArg]
      rw [one_div, ← mul_assoc, mul_inv_cancel₀ h.cF_pos.ne', one_mul]
    have hlog : Real.log (2 * h.V 0 / h.Vflat) < h.cF * (h.Kb : ℝ) := by
      rw [hck] at hmul
      linarith [h.cF_pos]
    have hexp : (1 - h.cF) ^ h.Kb ≤ Real.exp (-(h.cF * (h.Kb : ℝ))) := by
      have h1 : (1 - h.cF) ^ h.Kb ≤ (Real.exp (-h.cF)) ^ h.Kb :=
        pow_le_pow_left₀ h.one_sub_cF_nonneg (Real.one_sub_le_exp_neg h.cF) h.Kb
      have h2 : (Real.exp (-h.cF)) ^ h.Kb = Real.exp (-(h.cF * (h.Kb : ℝ))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rwa [h2] at h1
    have hLpos : 0 < 2 * h.V 0 / h.Vflat := by
      have h2V : 0 < 2 * h.V 0 := by linarith
      exact div_pos h2V h.Vflat_pos
    have hL : Real.exp (-(h.cF * (h.Kb : ℝ))) < h.Vflat / (2 * h.V 0) := by
      have h1 : Real.exp (-(h.cF * (h.Kb : ℝ)))
          < Real.exp (-Real.log (2 * h.V 0 / h.Vflat)) :=
        Real.exp_lt_exp.mpr (by linarith [hlog])
      have h2 : Real.exp (-Real.log (2 * h.V 0 / h.Vflat)) = (2 * h.V 0 / h.Vflat)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hLpos]
      rw [h2] at h1
      calc Real.exp (-(h.cF * (h.Kb : ℝ))) < (2 * h.V 0 / h.Vflat)⁻¹ := h1
        _ = h.Vflat / (2 * h.V 0) := by rw [inv_div]
    have hgt : (1 - h.cF) ^ h.Kb * h.V 0 < h.Vflat := by
      have h1 : (1 - h.cF) ^ h.Kb * h.V 0
          ≤ Real.exp (-(h.cF * (h.Kb : ℝ))) * h.V 0 :=
        mul_le_mul_of_nonneg_right hexp h0.le
      have h2 : Real.exp (-(h.cF * (h.Kb : ℝ))) * h.V 0 < h.Vflat := by
        have h3 := mul_lt_mul_of_pos_right hL h0
        have h4 : (h.Vflat / (2 * h.V 0)) * h.V 0 = h.Vflat / 2 := by
          rw [div_mul_eq_mul_div]
          exact mul_div_mul_right _ _ h0.ne'
        rw [h4] at h3
        linarith [h.Vflat_pos]
      linarith
    simp only [Venter]
    linarith [hgeo, hgt, h.Vflat_pos]

/-- **Lemma 88.5 / (2.13)**: every sweep whose head excess is at least `τ` pays the budget
`δ_F = τ ^ 2 / (4 Γ Λ)`. Linear part of (2.1) plus the sharp drift (ii). -/
theorem bad_sweep_decrease {k : ℕ} (hbad : h.tau ≤ h.E k) :
    h.V (k + 1) ≤ h.V k - h.delta := by
  have hΓ : 0 < h.Γ := lt_of_lt_of_le zero_lt_one h.hΓ
  -- (ii) inverted, then `β₀ ≤ τ / 2`
  have hS : (h.E k - h.β₀) / h.Γ ≤ h.S k := by
    rw [div_le_iff₀ hΓ]
    linarith [h.drift k]
  have hS2 : (h.tau / 2) / h.Γ ≤ h.S k := by
    have h1 : (h.tau / 2) / h.Γ ≤ (h.E k - h.β₀) / h.Γ := by
      apply div_le_div_of_nonneg_right _ hΓ.le
      linarith [h.beta_le_half_tau]
    linarith
  -- `(τ - β₀) S k ≥ (τ / 2) · ((τ / 2) / Γ) = τ ^ 2 / (4 Γ)`
  have hprod : h.tau ^ 2 / (4 * h.Γ) ≤ (h.R - h.β₀) * h.S k := by
    have hA : h.tau / 2 ≤ h.R - h.β₀ := by
      have h2 : h.tau = h.R := rfl
      linarith [h.beta_le_half_tau]
    have hA0 : 0 ≤ h.tau / 2 := by linarith [h.tau_pos]
    have hB0 : 0 ≤ (h.tau / 2) / h.Γ := div_nonneg hA0 hΓ.le
    have hB : 0 ≤ h.R - h.β₀ := by
      have h2 : h.tau = h.R := rfl
      linarith [h.beta_le_half_tau]
    have h1 : (h.tau / 2) * ((h.tau / 2) / h.Γ) ≤ (h.R - h.β₀) * h.S k := by
      have h11 : (h.tau / 2) * ((h.tau / 2) / h.Γ) ≤ (h.R - h.β₀) * ((h.tau / 2) / h.Γ) :=
        mul_le_mul_of_nonneg_right hA hB0
      have h12 : (h.R - h.β₀) * ((h.tau / 2) / h.Γ) ≤ (h.R - h.β₀) * h.S k :=
        mul_le_mul_of_nonneg_left hS2 hB
      linarith
    have h2 : (h.tau / 2) * ((h.tau / 2) / h.Γ) = h.tau ^ 2 / (4 * h.Γ) := by
      field_simp; ring
    linarith
  have hlin := h.linear_decrease k
  have hfin : h.delta ≤ h.V k - h.V (k + 1) := by
    have hδ : h.delta = h.tau ^ 2 / (4 * h.Γ * h.Λ) := rfl
    have h1 : h.tau ^ 2 / (4 * h.Γ) / h.Λ ≤ (h.R - h.β₀) * h.S k / h.Λ :=
      div_le_div_of_nonneg_right hprod h.hΛ.le
    have h2 : h.tau ^ 2 / (4 * h.Γ) / h.Λ = h.tau ^ 2 / (4 * h.Γ * h.Λ) := by
      rw [div_div]
    rw [hδ, ← h2]
    linarith [h1, hlin]
  linarith [hfin]

/-- **Lemma 88.5, counting form**: from an entry level `V k₀ ≤ V_enter`, at most `K_end` sweeps
suffice for a head with `E k < τ`. (The hypothesis `V k₀ ≤ V_enter` is the Markov event of
Theorem 88.1; `existence` supplies it at `k₀ = K_♭`.) -/
theorem exists_below_of_start {k₀ : ℕ} (hk : h.V k₀ ≤ h.Venter) :
    ∃ k, k₀ ≤ k ∧ k ≤ k₀ + h.Kend ∧ h.E k < h.tau := by
  by_contra hcon
  push Not at hcon
  -- the budget clock overshoots the entry level strictly
  have hKend : h.Venter < (h.Kend : ℝ) * h.delta := by
    have hδ : 0 < h.delta := h.delta_pos
    have hceil : h.Venter / h.delta ≤ (Nat.ceil (h.Venter / h.delta) : ℝ) :=
      Nat.le_ceil _
    have hK : (h.Kend : ℝ) = (Nat.ceil (h.Venter / h.delta) : ℝ) + 1 := by
      simp only [Kend]
      push_cast
      ring
    have h2 : h.Venter ≤ (Nat.ceil (h.Venter / h.delta) : ℝ) * h.delta := by
      have h3 := mul_le_mul_of_nonneg_right hceil hδ.le
      rwa [div_mul_cancel₀ _ hδ.ne'] at h3
    rw [hK]
    nlinarith
  -- every bad sweep spends `δ_F`, so the potential goes negative after `K_end` of them
  have key : ∀ j : ℕ, j ≤ h.Kend → h.V (k₀ + j) ≤ h.V k₀ - (j : ℝ) * h.delta := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
        intro hj
        have hjn : j ≤ h.Kend := Nat.le_of_succ_le hj
        have hrec := ih hjn
        have hbad : h.tau ≤ h.E (k₀ + j) :=
          hcon (k₀ + j) (Nat.le_add_right k₀ j) (Nat.add_le_add_left hjn k₀)
        have hstep := h.bad_sweep_decrease (k := k₀ + j) hbad
        have hcoef : ((j + 1 : ℕ) : ℝ) * h.delta = (j : ℝ) * h.delta + h.delta := by
          push_cast
          ring
        show h.V (k₀ + j + 1) ≤ h.V k₀ - ((j + 1 : ℕ) : ℝ) * h.delta
        calc h.V (k₀ + j + 1) ≤ h.V (k₀ + j) - h.delta := hstep
          _ ≤ (h.V k₀ - (j : ℝ) * h.delta) - h.delta := by linarith
          _ = h.V k₀ - ((j + 1 : ℕ) : ℝ) * h.delta := by
              rw [hcoef]
              ring
  have hfinal := key h.Kend le_rfl
  have hneg : h.V (k₀ + h.Kend) < 0 := by nlinarith [hfinal, hk, hKend]
  exact absurd hneg (not_lt.mpr (h.hV (k₀ + h.Kend)))

/-- **Theorem 88.1, (3.1), expectation/abstract form**: within `K_F = K_♭ + K_end` sweeps some head
has `E k < τ`; with `τ = R′` this is `max_j |f_j| ≤ R′ + τ = ε` after the residual step. -/
theorem existence : ∃ k ≤ h.KF, h.E k < h.tau := by
  obtain ⟨k, hk1, hk2, hk3⟩ := h.exists_below_of_start h.Kb_entry
  exact ⟨k, by simpa only [KF] using hk2, hk3⟩

/-- The comparison of the two routes: the `(i) + (ii) + (iii)` budget chain pays two factors of `Γ`
and one Cauchy–Schwarz factor `m`, so its exact rate `cBudget = λ_min / (16 Λ Γ ^ 2 m ^ 2)` never
exceeds `c_F`. This is the gap the uniform-first-coordinate field `bulk` removes. -/
theorem cBudget_le_cF : h.cBudget ≤ h.cF := by
  have hΓ : 0 < h.Γ := lt_of_lt_of_le zero_lt_one h.hΓ
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have heq : h.cBudget = h.cF * (1 / (8 * h.Γ ^ 2 * h.m)) := by
    simp only [cBudget, cF]
    field_simp; ring
  have hpos : 0 < 8 * h.Γ ^ 2 * h.m :=
    mul_pos (mul_pos (by norm_num) (pow_pos hΓ 2)) hm
  have hfac : 1 / (8 * h.Γ ^ 2 * h.m) ≤ 1 := by
    rw [div_le_one hpos]
    have hΓ2 : (1 : ℝ) ≤ h.Γ ^ 2 := by nlinarith [h.hΓ]
    have hm1 : (1 : ℝ) ≤ h.m := h.hm
    have h1 : (1 : ℝ) ≤ h.Γ ^ 2 * h.m := by
      have := mul_le_mul hΓ2 hm1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (0 : ℝ) ≤ h.Γ ^ 2)
      simpa using this
    nlinarith [h1]
  rw [heq]
  calc h.cF * (1 / (8 * h.Γ ^ 2 * h.m)) ≤ h.cF * 1 :=
        mul_le_mul_of_nonneg_left hfac h.cF_pos.le
    _ = h.cF := mul_one _

/-- `K_end` in the paper's closed form `⌈ 16 Γ m κ_CD (B_g / τ) ^ 2 ⌉ + 1` (2.14), where
`κ_CD = Λ / λ_min`. -/
theorem Kend_eq :
    h.Kend = Nat.ceil (16 * h.Γ * h.m * (h.Λ / h.lam) * (h.Bg / h.tau) ^ 2) + 1 := by
  have h1 : h.Venter / h.delta
      = 16 * h.Γ * h.m * (h.Λ / h.lam) * (h.Bg / h.tau) ^ 2 := by
    simp only [Venter, Vflat, floorConst, delta, tau, Bg, cF]
    field_simp; ring
  simp only [Kend]
  rw [h1]

/-- The `36` of (2.14): `K_end ≤ ⌈ 36 Γ m κ_CD ⌉ + 1`, from `B_g ≤ 3 τ / 2`. -/
theorem Kend_le_thirtysix :
    h.Kend ≤ Nat.ceil (36 * h.Γ * h.m * (h.Λ / h.lam)) + 1 := by
  have hΓ : 0 < h.Γ := lt_of_lt_of_le zero_lt_one h.hΓ
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have hκ : 0 ≤ h.Λ / h.lam := div_nonneg h.hΛ.le h.hlam.le
  have hcoef : 0 ≤ 16 * h.Γ * h.m * (h.Λ / h.lam) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hΓ.le) hm.le) hκ
  have hsq : (h.Bg / h.tau) ^ 2 ≤ (3 / 2) ^ 2 := by
    have h1 : h.Bg / h.tau ≤ 3 / 2 := by
      rw [div_le_iff₀ h.tau_pos]
      nlinarith [h.Bg_le_three_halves]
    have h0 : 0 ≤ h.Bg / h.tau := div_nonneg h.Bg_pos.le h.tau_pos.le
    nlinarith [h1, h0]
  have hx : 16 * h.Γ * h.m * (h.Λ / h.lam) * (h.Bg / h.tau) ^ 2
      ≤ 36 * h.Γ * h.m * (h.Λ / h.lam) := by
    have h1 := mul_le_mul_of_nonneg_left hsq hcoef
    nlinarith [h1]
  have hceil : Nat.ceil (16 * h.Γ * h.m * (h.Λ / h.lam) * (h.Bg / h.tau) ^ 2)
      ≤ Nat.ceil (36 * h.Γ * h.m * (h.Λ / h.lam)) := by
    rw [Nat.ceil_le]
    exact hx.trans (Nat.le_ceil _)
  rw [h.Kend_eq]
  linarith

end RandLyapSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
