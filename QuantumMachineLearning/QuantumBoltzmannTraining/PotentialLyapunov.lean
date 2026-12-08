module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The potential Lyapunov argument (rounds 69-70): abstract core

Theorem 69.1 of the round-69 research draft turns a descent-and-control pair of inequalities for a
clipped Gauss-Seidel sweep into geometric decay of a potential, down to a floor set by the bias.

Two encodings live in this file.

* `LyapSetup` (round 69, the body of this docstring) is the **simplified** one: its `lower` is
  unconditional, its contraction threshold is written on the potential `V` (as `v* = 8 β₀ ^ 2 /
  lam`), and the floor `upper` then implies for the excess is `√(2 Λe v*) = 4 β₀ √(Λe / lam)`,
  not the paper's `τ`. It is kept because the round-69 consumer and the round-69 record refer to
  its declarations.
* `LyapSetup69` (round 70, the second half of the file) is the **faithful** encoding: the lower
  bound is conditional on `E k ≥ R′` (Lemma 69.1b, (3.8)), the contraction switches on the head
  excess (`E k ≥ τ`, Lemma 69.2b and Remark 69.2d), and the conclusion is the paper's "some head
  among the first `K+1` has `E k < τ`" (Theorem 69.1, (3.3)). The three differences are the ones
  the round-69 assessment (issue 3) named as the reason the round-69 core was not a faithful
  encoding; `LyapSetup69` is the one Theorem 69.1 should be read off.

The rest of this docstring describes `LyapSetup`. Write `V k` for the potential at the start of
sweep `k`, `S k ≥ 0` for the total movement of that sweep, and `E k ≥ 0` for the excess at its
start. The inequalities are

* `decrease : V (k+1) ≤ V k - S k ^ 2 / A` — every sweep spends at least `S k ^ 2 / A` of potential,
  where `A = m Λ` collects the coordinate count and the curvature;
* `control : E k ≤ β₀ + γ * S k` — the excess at the start of a sweep is at most the floor `β₀`
  (the bias `b∞ + g`, or `0` in the noiseless idealisation) plus `γ = 1 + Λ_off / Λ` times the
  movement of that sweep;
* `lower : lam * V k / 2 ≤ E k ^ 2` — a large potential forces a large excess, `lam = λ_min`;
* `upper : E k ^ 2 ≤ 2 * Λe * V k` — and a small potential forces a small excess, `Λe = Λ_eig`. This
  is the small-potential half of the round-68 Lemma 68.1f (the strong-convexity-to-smoothness
  direction); the first version of this file was missing it, and without it the excess cannot be
  bounded from above at all (see the section on the excess bound below).

`LyapSetup` records these inequalities and nothing else (plus the signs: `V`, `S`, `E` are
nonnegative and `0 < A`, `1 ≤ γ`, `0 < lam`, `0 ≤ β₀`, `0 < Λe`).

The chain behind Theorem 69.1, step by step:

1. `lam V k / 2 ≤ E k ^ 2` together with `v* ≤ V k` gives `E k ^ 2 ≥ 4 β₀ ^ 2`, hence `E k ≥ 2 β₀`
   (both sides are nonnegative);
2. `E k ≤ β₀ + γ S k` together with `E k ≥ 2 β₀` gives `γ S k ≥ E k - β₀ ≥ E k / 2`;
3. squaring, `S k ^ 2 ≥ E k ^ 2 / (4 γ ^ 2)`, so `S k ^ 2 / A ≥ E k ^ 2 / (4 A γ ^ 2)`;
4. `E k ^ 2 ≥ lam V k / 2` gives `E k ^ 2 / (4 A γ ^ 2) ≥ lam V k / (8 A γ ^ 2)`;
5. with `decrease`, `V (k+1) ≤ V k - lam V k / (8 A γ ^ 2) = (1 - c) V k`.

So the threshold is `v* = 8 β₀ ^ 2 / lam` and the contraction rate is `c = lam / (8 A γ ^ 2)`. Both
constants are sharper than the sketch this round started from (`v* = 2 (2 β₀ γ) ^ 2 / lam` and
`c = lam / (2 A γ ^ 2)`): the `γ` of `control` is cancelled by the `1 / (2 γ)` of step 2 (and step 4
loses a further factor `2`), so the sketch's `γ ^ 2` ends up inside `4 γ ^ 2 = (2 γ) ^ 2` and the
threshold carries no `γ` at all. The noiseless case `β₀ = 0` has `v* = 0`: decay holds
unconditionally.

## Proved here (for `LyapSetup`)

* `LyapSetup.den_pos` — the denominator `8 A γ ^ 2` of the rate is positive;
* `LyapSetup.vstar_nonneg` — the threshold `v* = 8 β₀ ^ 2 / lam` is nonnegative;
* `LyapSetup.rate_nonneg` — the rate `c = lam / (8 A γ ^ 2)` is nonnegative;
* `LyapSetup.one_sub_rate_nonneg` — `1 - c ≥ 0`, i.e. the contraction factor does not change sign;
* `LyapSetup.mono` — the potential never increases (`V (k+1) ≤ V k`);
* `LyapSetup.movement_bounded` — `S k ^ 2 ≤ A V k`: a sweep cannot move further than the potential
  above zero allows (`decrease` plus `V ≥ 0`);
* `LyapSetup.excess_large_above_threshold` — step 1 as a statement of its own: above the threshold
  the excess is at least `2 β₀`;
* `LyapSetup.excess_lt_of_potential` — the closing step of Theorem 69.1: below `τ ^ 2 / (2 Λe)` the
  potential forces `E k < τ` (uses `upper`);
* `LyapSetup.contraction_above_threshold` — **one-sweep contraction** (steps 1-5): above the
  threshold `v*`, `V (k+1) ≤ (1 - c) V k`;
* `LyapSetup.geometric_decay` — **the geometric decay**, by induction: for every `n`,
  `V (k + n) ≤ max v* ((1 - c) ^ n * V k)`, i.e. the potential falls at least geometrically until it
  reaches the threshold and never rises afterwards.

The field `hc : lam ≤ 8 * A * γ ^ 2` (i.e. `c ≤ 1`) is an extra hypothesis, not a consequence of the
other fields: it enters only through `one_sub_rate_nonneg` and is what makes `(1 - c) ^ n` a
legitimate (nonnegative, nonincreasing) contraction factor in `geometric_decay`. In the intended
application it is free: `lam = λ_min ≤ Λ ≤ 8 m Λ γ ^ 2 = 8 A γ ^ 2` for `m ≥ 1` and `γ ≥ 1`.

## The two directions of the excess bound, and how Theorem 69.1 closes

The first version of this file proved only the direction `v* ≤ V k → 2 β₀ ≤ E k` (step 1) and
recorded that the *converse* — "below the threshold the excess is at most `2 β₀`" — does not follow
from `decrease`, `control` and `lower`. That is right, and the reason is that `lower` bounds `E k`
from *below* while `control` only bounds it by the movement of the same sweep, which `decrease` plus
`V ≥ 0` bounds by `S k ^ 2 ≤ A V k` (`movement_bounded`), not by anything tied to `β₀`.

A counterexample against `decrease`, `control`, `lower`, `mono`'s data and `hc` (but **without**
`upper`): `A = 1`, `γ = 1`, `lam = 1`, `β₀ = 1` (so `v* = 8`), `V 0 = 5`, `E 0 = 3`, `S 0 = 2`, and
`V k = 1`, `E k = 1`, `S k = 0` for `k ≥ 1`. Then `decrease` at `0` is `1 ≤ 5 - 4`, at `k ≥ 1` it is
`1 ≤ 1`; `control` at `0` is `3 ≤ 1 + 2`, at `k ≥ 1` it is `1 ≤ 1`; `lower` at `0` is `2.5 ≤ 9`, at
`k ≥ 1` it is `0.5 ≤ 1`; `hc` is `1 ≤ 8`. Every one of those fields holds, `V 0 = 5 ≤ 8 = v*`, and
yet `E 0 = 3 > 2 = 2 β₀`. This instance is not a `LyapSetup`: `upper` fails at `0`, since
`E 0 ^ 2 = 9 > 2 Λe · 5` for every `Λe ≤ 9/10`.

The missing inequality is exactly `upper : E k ^ 2 ≤ 2 Λe V k`, the small-potential-to-small-excess
half of the round-68 Lemma 68.1f. With it the correct closing statement is
`excess_lt_of_potential`: `E k ≥ 0` and `E k ^ 2 ≤ 2 Λe V k < τ ^ 2` give `E k < τ` whenever
`V k < τ ^ 2 / (2 Λe)`.

Theorem 69.1 combines the two halves. `geometric_decay` gives, for every `n`,
`V (k+n) ≤ max v* ((1 - c) ^ n V k)`; applying `upper` to that bound gives the excess at sweep `k+n`,
`E (k+n) ≤ √(2 Λe · max v* ((1 - c) ^ n V k))`, so the excess decays geometrically with the
potential down to the floor `√(2 Λe v*)`. In particular, once the potential is below
`τ ^ 2 / (2 Λe)` the excess is below `τ` (`excess_lt_of_potential`), which is the form in which the
theorem is applied to the stopping rule.

Not covered (for `LyapSetup`): the derivation of the **four** inequalities themselves from the sweep
analysis (the quadratic energy identity, the clipping map, the sign argument), the concrete values of
`m`, `Λ`, `Λ_off`, `Λ_eig` and `λ_min`, the square-root form of the excess bound at sweep `k+n`, the
derivation of `upper` from Lemma 68.1f, and the stochastic part (the sequence `V` is deterministic
here; the noise enters only through the floor `β₀`). The old list here also said "the threshold written
in terms of the stopping tolerance `τ`"; that was a gap of `LyapSetup` only, whose threshold is written on
the potential `V` (as `v* = 8 β₀ ^ 2 / lam`). It is **not** a gap of the faithful structure: `LyapSetup69`
below writes the contraction threshold on the head excess (`E k ≥ τ`) and the floor as `τ` itself.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- Abstract core of the round-69 potential Lyapunov argument (Theorem 69.1): a nonnegative
potential `V`, a per-sweep movement `S`, a sweep-start excess `E`, and the four inequalities that
link them.

The constants are `A = m Λ` (coordinate count times curvature), `γ = 1 + Λ_off / Λ`, `lam = λ_min`
and the floor `β₀ = b∞ + g` (or `0` in the noiseless idealisation); `hc` is the arithmetic side
condition `c ≤ 1` needed by `geometric_decay` (see the module docstring).

The minimum eigenvalue is called `lam` and not `λ`: `λ` is the lambda-binder token of Lean and can
occur in an identifier neither alone nor as a suffix (the same kind of restriction that forces
`binf` for `b∞` in `FuelMachine`).

`decrease` is (i), `control` is (ii) with the constant term kept, and `lower` is (iii) with the
dimension factors folded into `lam`.

Simplified version: `lower` is unconditional and the threshold is written on `V`; the faithful
version of Theorem 69.1 is `LyapSetup69` below (conditional `lower_cond` on `E k ≥ R′`, threshold
on the head excess `E k ≥ τ`, floor `τ`). -/
structure LyapSetup where
  A : ℝ      -- m·Λ
  γ : ℝ      -- 1 + Λ_off/Λ
  lam : ℝ    -- λ_min (written `λ` in the draft; `λ` cannot be a Lean identifier)
  β₀ : ℝ     -- the floor (b∞ + g), or 0 in the noiseless idealisation
  Λe : ℝ     -- Λ_eig
  hA : 0 < A
  hγ : 1 ≤ γ
  hlam : 0 < lam
  hβ₀ : 0 ≤ β₀
  hΛe : 0 < Λe
  -- sequences (sweep-indexed); `k` ranges over ℕ
  V : ℕ → ℝ
  S : ℕ → ℝ
  E : ℕ → ℝ
  hV : ∀ k, 0 ≤ V k
  hS : ∀ k, 0 ≤ S k
  hE : ∀ k, 0 ≤ E k
  decrease : ∀ k, V (k + 1) ≤ V k - S k ^ 2 / A
  control : ∀ k, E k ≤ β₀ + γ * S k
  lower : ∀ k, lam * V k / 2 ≤ E k ^ 2        -- E² ≥ lam·V/2 (dimension factors folded into lam)
  upper : ∀ k, E k ^ 2 ≤ 2 * Λe * V k         -- E² ≤ 2 Λ_eig V (Lemma 68.1f, the small-potential half)
  hc : lam ≤ 8 * A * γ ^ 2                    -- c = lam/(8Aγ²) ≤ 1 (see the module docstring)

namespace LyapSetup

variable (h : LyapSetup)

/-- The denominator `8 A γ ^ 2` of the contraction rate is positive. -/
lemma den_pos : 0 < 8 * h.A * h.γ ^ 2 :=
  mul_pos (mul_pos (by norm_num) h.hA) (pow_pos (lt_of_lt_of_le zero_lt_one h.hγ) 2)

/-- The threshold `v* = 8 β₀ ^ 2 / lam` is nonnegative. -/
lemma vstar_nonneg : 0 ≤ 8 * h.β₀ ^ 2 / h.lam :=
  div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h.hlam.le

/-- The contraction rate `c = lam / (8 A γ ^ 2)` is nonnegative. -/
lemma rate_nonneg : 0 ≤ h.lam / (8 * h.A * h.γ ^ 2) :=
  div_nonneg h.hlam.le h.den_pos.le

/-- `1 - c ≥ 0`: the contraction factor `1 - c` does not change sign. This is the only use of the
side condition `hc`. -/
lemma one_sub_rate_nonneg : 0 ≤ 1 - h.lam / (8 * h.A * h.γ ^ 2) := by
  have hle : h.lam / (8 * h.A * h.γ ^ 2) ≤ 1 := by
    rw [div_le_one h.den_pos]
    exact h.hc
  linarith

/-- The potential never increases: `V (k+1) ≤ V k`, because `decrease` spends `S k ^ 2 / A ≥ 0`. -/
lemma mono (k : ℕ) : h.V (k + 1) ≤ h.V k := by
  have hsq : 0 ≤ (h.S k) ^ 2 / h.A := div_nonneg (sq_nonneg _) h.hA.le
  linarith [h.decrease k]

/-- A sweep cannot move further than the potential above zero allows: `S k ^ 2 ≤ A * V k`. This is
`decrease` read at `V (k+1) ≥ 0`; it is what bounds the excess below the threshold (see the module
docstring). -/
lemma movement_bounded (k : ℕ) : (h.S k) ^ 2 ≤ h.A * h.V k := by
  have hV' : 0 ≤ h.V (k + 1) := h.hV (k + 1)
  have h2 : (h.S k) ^ 2 / h.A ≤ h.V k := by linarith [h.decrease k]
  have h3 : (h.S k) ^ 2 / h.A * h.A = (h.S k) ^ 2 := div_mul_cancel₀ _ (ne_of_gt h.hA)
  calc (h.S k) ^ 2 = (h.S k) ^ 2 / h.A * h.A := by rw [h3]
    _ ≤ h.V k * h.A := mul_le_mul_of_nonneg_right h2 h.hA.le
    _ = h.A * h.V k := by ring

/-- Step 1 of the contraction, as a statement of its own: above the threshold `v* = 8 β₀ ^ 2 / lam`
the excess is at least `2 β₀`. (The converse is false — see the module docstring.) -/
lemma excess_large_above_threshold {k : ℕ} (hv : 8 * h.β₀ ^ 2 / h.lam ≤ h.V k) :
    2 * h.β₀ ≤ h.E k := by
  have hkey : 8 * h.β₀ ^ 2 ≤ h.lam * h.V k := by
    have hle := (div_le_iff₀ h.hlam).mp hv
    linarith
  have hsq : (2 * h.β₀) ^ 2 ≤ (h.E k) ^ 2 := by nlinarith [hkey, h.lower k]
  exact le_of_sq_le_sq hsq (h.hE k)

/-- The closing step of Theorem 69.1: a small potential forces a small excess. Since `E k ≥ 0` and
`E k ^ 2 ≤ 2 Λe V k < τ ^ 2` whenever `V k < τ ^ 2 / (2 Λe)`, the excess is strictly below `τ`. This
is the form in which the geometric decay of `geometric_decay` is turned into an excess bound. -/
lemma excess_lt_of_potential {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hv : h.V k < τ ^ 2 / (2 * h.Λe)) : h.E k < τ := by
  have hΛ : 0 < 2 * h.Λe := by linarith [h.hΛe]
  have hkey : 2 * h.Λe * h.V k < τ ^ 2 := by
    rw [lt_div_iff₀ hΛ] at hv
    linarith
  have hsq : (h.E k) ^ 2 < τ ^ 2 := by linarith [h.upper k]
  have habs : |h.E k| < |τ| := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg (h.hE k), abs_of_pos hτ] at habs

/-- One-sweep contraction whenever the potential is above the threshold `v* = 8 β₀ ^ 2 / lam`: then
`V (k+1) ≤ (1 - c) V k` with `c = lam / (8 A γ ^ 2)`.

The proof is the five-step chain of the module docstring: the threshold forces `E k ≥ 2 β₀`, the
control inequality then forces `S k ≥ E k / (2 γ)`, and the lower bound `lam V k / 2 ≤ E k ^ 2` turns
`S k ^ 2 / A` into `lam V k / (8 A γ ^ 2)`. -/
lemma contraction_above_threshold {k : ℕ}
    (hv : 8 * h.β₀ ^ 2 / h.lam ≤ h.V k) :
    h.V (k + 1) ≤ (1 - h.lam / (8 * h.A * h.γ ^ 2)) * h.V k := by
  have hγ : 0 < h.γ := lt_of_lt_of_le zero_lt_one h.hγ
  -- step 1: the threshold forces `2 β₀ ≤ E k`
  have hE2 : 2 * h.β₀ ≤ h.E k := h.excess_large_above_threshold hv
  -- step 2: `S k ≥ E k / (2 γ)`
  have hS2 : h.E k / (2 * h.γ) ≤ h.S k := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hγ)]
    nlinarith [h.control k, hE2]
  -- step 3: squaring, `S k ^ 2 ≥ E k ^ 2 / (4 γ ^ 2)`
  have hSsq : (h.E k) ^ 2 / (4 * h.γ ^ 2) ≤ (h.S k) ^ 2 := by
    have h1 : (h.E k / (2 * h.γ)) ^ 2 ≤ (h.S k) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (h.hE k) (mul_pos (by norm_num) hγ).le) hS2 2
    have h2 : (2 * h.γ) ^ 2 = 4 * h.γ ^ 2 := by ring
    rwa [div_pow, h2] at h1
  -- step 4: `lam V k / (8 γ ^ 2) ≤ S k ^ 2`
  have hmove : h.lam * h.V k / (8 * h.γ ^ 2) ≤ (h.S k) ^ 2 := by
    have hden : 0 < 4 * h.γ ^ 2 := mul_pos (by norm_num) (pow_pos hγ 2)
    have hlow : h.lam * h.V k / 2 / (4 * h.γ ^ 2) ≤ (h.E k) ^ 2 / (4 * h.γ ^ 2) :=
      div_le_div_of_nonneg_right (h.lower k) hden.le
    have heq : h.lam * h.V k / 2 / (4 * h.γ ^ 2) = h.lam * h.V k / (8 * h.γ ^ 2) := by
      field_simp
      ring
    linarith [hlow, hSsq, heq]
  -- step 5: divide by `A` and collect the rate `c = lam / (8 A γ ^ 2)`
  calc h.V (k + 1) ≤ h.V k - (h.S k) ^ 2 / h.A := h.decrease k
    _ ≤ h.V k - h.lam * h.V k / (8 * h.γ ^ 2) / h.A := by
        have hdiv := div_le_div_of_nonneg_right hmove h.hA.le
        linarith
    _ = h.V k - h.lam * h.V k / (8 * h.A * h.γ ^ 2) := by
        field_simp
    _ = (1 - h.lam / (8 * h.A * h.γ ^ 2)) * h.V k := by
        field_simp

/-- Geometric decay up to the threshold: for all `n`,
`V (k+n) ≤ max (v*) ((1-c)^n * V k)` with `v* = 8 β₀ ^ 2 / lam` and `c = lam / (8 A γ ^ 2)`.

The induction splits on whether `V (k+n)` is still above the threshold. Above it,
`contraction_above_threshold` applies; below it, `mono` (the potential never increases) keeps it
below `v*`, which is still at most the right-hand side. The side condition `hc` is what makes
`(1 - c)` a legitimate nonnegative factor. -/
lemma geometric_decay {k : ℕ} : ∀ n : ℕ,
    h.V (k + n) ≤ max (8 * h.β₀ ^ 2 / h.lam)
      ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ n * h.V k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      show h.V (k + n + 1) ≤ max (8 * h.β₀ ^ 2 / h.lam)
        ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ (n + 1) * h.V k)
      have h1c : 0 ≤ 1 - h.lam / (8 * h.A * h.γ ^ 2) := h.one_sub_rate_nonneg
      by_cases hVk : 8 * h.β₀ ^ 2 / h.lam ≤ h.V (k + n)
      · have hcontr := h.contraction_above_threshold hVk
        have hmul : (1 - h.lam / (8 * h.A * h.γ ^ 2)) * h.V (k + n)
            ≤ (1 - h.lam / (8 * h.A * h.γ ^ 2)) *
              max (8 * h.β₀ ^ 2 / h.lam)
                ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ n * h.V k) :=
          mul_le_mul_of_nonneg_left ih h1c
        have hmax : (1 - h.lam / (8 * h.A * h.γ ^ 2)) *
              max (8 * h.β₀ ^ 2 / h.lam)
                ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ n * h.V k)
            ≤ max (8 * h.β₀ ^ 2 / h.lam)
                ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ (n + 1) * h.V k) := by
          rw [mul_max_of_nonneg (8 * h.β₀ ^ 2 / h.lam)
            ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ n * h.V k) h1c]
          refine max_le_iff.mpr ⟨?_, ?_⟩
          · have hle : (1 - h.lam / (8 * h.A * h.γ ^ 2)) * (8 * h.β₀ ^ 2 / h.lam)
                ≤ 8 * h.β₀ ^ 2 / h.lam := by
              have hc0 : 0 ≤ h.lam / (8 * h.A * h.γ ^ 2) := h.rate_nonneg
              nlinarith [h1c, hc0, h.vstar_nonneg]
            exact le_trans hle (le_max_left _ _)
          · have heq : (1 - h.lam / (8 * h.A * h.γ ^ 2)) *
                ((1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ n * h.V k)
                = (1 - h.lam / (8 * h.A * h.γ ^ 2)) ^ (n + 1) * h.V k := by ring
            rw [heq]
            exact le_max_right _ _
        linarith
      · push Not at hVk
        have hle : h.V (k + n + 1) ≤ 8 * h.β₀ ^ 2 / h.lam := by
          have hmono := h.mono (k + n)
          linarith
        exact le_trans hle (le_max_left _ _)

end LyapSetup

/-! ## The faithful encoding of Theorem 69.1: `LyapSetup69` -/

/-- The faithful encoding of Theorem 69.1 (round 69, §2.3 and §3.2): the same abstract data as
`LyapSetup`, but with the paper's constants and the paper's *conditional* bounds.

A second structure rather than an edit of `LyapSetup`, so that the round-69 declarations the
round-69 record refers to keep their meaning. The three points the round-69 assessment (issue 3)
found in the round-69 core are exactly what this structure changes:

1. **The lower bound is conditional.** The paper's Lemma 69.1b, (3.8), is
   `E_k ^ 2 ≥ λ_min V_k / (2 m)` and it holds only for `E_k ≥ R′` (it needs `max_j |f_j| ≤ R′ +
   E_k ≤ 2 E_k`, which is where `R′` enters). Here:
   `lower_cond : R ≤ E k → lam * V k / (2 * m) ≤ E k ^ 2`. `LyapSetup.lower` asserts it
   unconditionally and with `1 / 2` in place of `1 / (2 m)`, which is strictly stronger than the
   paper, i.e. weaker as a theorem statement.
2. **The threshold is on the head excess, not on the potential.** The paper contracts on
   `E_k ≥ τ` (Lemma 69.2b); Remark 69.2d says explicitly that there is no `V`-only threshold:
   flat directions make `V` large at a fixed excess, which is where `κ` comes from.
   `contraction_when_excess_large` takes `E k ≥ 2 β₀` and `E k ≥ R′`, and `existence` produces some
   `k ≤ K` with `E k < τ`, not a bound on `V`.
3. **The floor is `τ`.** In `LyapSetup` the floor is whatever `upper` makes of the `V`-threshold
   `v* = 8 β₀ ^ 2 / lam`, namely `√(2 Λe v*) = 4 β₀ √(Λe / lam)`. Here the statement is the
   paper's `τ = max(2 (b∞ + g), R′)` (any `τ` with `2 β₀ ≤ τ` and `R′ ≤ τ`).

The constants match §1.2, §2.3 and §3.2 one for one:

* `m` — the coordinate count, `m ≥ 1`. It is a field of its own because (3.8) carries `1 / (2 m)`
  and (3.9) carries `m ^ 2`; folding it into `A` would lose the ledger. (The round-69 core put
  the `1 / m` of `λ_min / m` inside `lam` and then asserted the bound unconditionally, which is
  the simplification point 1 is about.)
* `A := 2 m Λ` — the paper's `2 m Λ` of (3.4). With this choice `decrease` is *exactly* (3.4),
  `V (k+1) ≤ V k - S k ^ 2 / A`, and the rate below is `c = lam / (8 * m * A * γ ^ 2)`, which is
  (3.9)'s `c = 1 / (16 m ^ 2 κ (1 + Λ_off / Λ) ^ 2)` written with `A = 2 m Λ` and `κ = Λe / lam`
  (using `Λ ≤ Λ_eig`). The `K` of (3.2) is `⌈ 1 / c · log(2 Λe V 0 / τ ^ 2) ⌉`, and
  `existence` states it with `1 / c = 8 m A γ ^ 2 / lam`.
* `γ = 1 + Λ_off / Λ`, `lam = λ_min` (`λ` cannot be a Lean identifier), `Λe = Λ_eig`,
  `β₀ = b∞ + g`, `R = R′ = ε / 2`.

The five fields are the paper's five steps, one for one:

* `decrease` — (3.4), summed over one sweep;
* `control` — Corollary 69.2a, (3.6): `E_k ≤ (b∞ + g) + (1 + Λ_off / Λ) S_k` (concretely, the
  `E_k` here is the `R′`-excess `E_k = max_j (|f_j(x^(k))| - R′)_+` of (2.4), and the constant term
  is `b∞ + g`, not `B_g`);
* `lower_cond` — Lemma 69.1b, (3.8), under `E_k ≥ R′`;
* `upper` — Lemma 69.1a, (3.7), unconditional;
* `hc : lam ≤ 8 * A * γ ^ 2` — the side condition `c ≤ 1` (not in the paper; it makes `1 - c` a
  nonnegative contraction factor). It is free in the application: `m ≥ 1` gives
  `8 A γ ^ 2 ≤ 8 m A γ ^ 2`. -/
structure LyapSetup69 where
  m : ℝ      -- m, the coordinate count (m ≥ 1)
  A : ℝ      -- 2 m Λ (the paper's factor in (3.4))
  γ : ℝ      -- 1 + Λ_off/Λ
  lam : ℝ    -- λ_min (written `λ` in the paper; `λ` cannot be a Lean identifier)
  Λe : ℝ     -- Λ_eig
  β₀ : ℝ     -- b∞ + g
  R : ℝ      -- R′ = ε/2
  hm : 1 ≤ m
  hA : 0 < A
  hγ : 1 ≤ γ
  hlam : 0 < lam
  hΛe : 0 < Λe
  hβ : 0 ≤ β₀
  hR : 0 < R
  -- sequences (sweep-indexed, `k` = the head of sweep `k`); `k` ranges over ℕ
  V : ℕ → ℝ  -- V k = F(x^(k)) - F*
  S : ℕ → ℝ  -- S k = Σ_j |ξ_j|
  E : ℕ → ℝ  -- E k = max_j (|f_j(x^(k))| - R′)_+
  hV : ∀ k, 0 ≤ V k
  hS : ∀ k, 0 ≤ S k
  hE : ∀ k, 0 ≤ E k
  /-- (3.4): one sweep spends at least `S k ^ 2 / A` of the potential, `A = 2 m Λ`. -/
  decrease : ∀ k, V (k + 1) ≤ V k - S k ^ 2 / A
  /-- Corollary 69.2a / (3.6): the head excess is at most the floor plus `γ` times the movement. -/
  control : ∀ k, E k ≤ β₀ + γ * S k
  /-- Lemma 69.1b / (3.8), **conditional on `E k ≥ R′`**: a large excess forces a large potential. -/
  lower_cond : ∀ k, R ≤ E k → lam * V k / (2 * m) ≤ E k ^ 2
  /-- Lemma 69.1a / (3.7), unconditional: a small potential forces a small excess. -/
  upper : ∀ k, E k ^ 2 ≤ 2 * Λe * V k
  /-- `c ≤ 1` (side condition, not in the paper): makes `1 - c` a nonnegative factor. -/
  hc : lam ≤ 8 * A * γ ^ 2

namespace LyapSetup69

variable (h : LyapSetup69)

/-- The denominator `8 m A γ ^ 2` of the contraction rate `c` is positive (`m ≥ 1`). -/
lemma den_pos : 0 < 8 * h.m * h.A * h.γ ^ 2 := by
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have hγ : 0 < h.γ := lt_of_lt_of_le zero_lt_one h.hγ
  exact mul_pos (mul_pos (mul_pos (by norm_num) hm) h.hA) (pow_pos hγ 2)

/-- The contraction rate `c = lam / (8 m A γ ^ 2)` is positive. -/
lemma rate_pos : 0 < h.lam / (8 * h.m * h.A * h.γ ^ 2) :=
  div_pos h.hlam h.den_pos

/-- The contraction rate `c = lam / (8 m A γ ^ 2)` is nonnegative. -/
lemma rate_nonneg : 0 ≤ h.lam / (8 * h.m * h.A * h.γ ^ 2) := h.rate_pos.le

/-- `1 - c ≥ 0`: the contraction factor does not change sign. This is the only use of `hc`, and
the only place where `m ≥ 1` is needed beyond the positivity of the denominator. -/
lemma one_sub_rate_nonneg : 0 ≤ 1 - h.lam / (8 * h.m * h.A * h.γ ^ 2) := by
  have hm : 0 < h.m := lt_of_lt_of_le zero_lt_one h.hm
  have hγ : 0 < h.γ := lt_of_lt_of_le zero_lt_one h.hγ
  have hden : 0 < 8 * h.m * h.A * h.γ ^ 2 := h.den_pos
  have hAγ : 0 < 8 * h.A * h.γ ^ 2 :=
    mul_pos (mul_pos (by norm_num) h.hA) (pow_pos hγ 2)
  have hle : h.lam ≤ 8 * h.m * h.A * h.γ ^ 2 := by
    have h1 : 8 * h.A * h.γ ^ 2 ≤ 8 * h.m * h.A * h.γ ^ 2 := by
      calc 8 * h.A * h.γ ^ 2 = 8 * h.A * h.γ ^ 2 * 1 := by ring
        _ ≤ 8 * h.A * h.γ ^ 2 * h.m := mul_le_mul_of_nonneg_left h.hm hAγ.le
        _ = 8 * h.m * h.A * h.γ ^ 2 := by ring
    linarith [h.hc]
  have hcl : h.lam / (8 * h.m * h.A * h.γ ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    exact hle
  linarith

/-- The potential never increases: `V (k+1) ≤ V k`, because `decrease` spends `S k ^ 2 / A ≥ 0`. -/
lemma mono (k : ℕ) : h.V (k + 1) ≤ h.V k := by
  have hsq : 0 ≤ (h.S k) ^ 2 / h.A := div_nonneg (sq_nonneg _) h.hA.le
  linarith [h.decrease k]

/-- A sweep cannot move further than the potential above zero allows: `S k ^ 2 ≤ A * V k`
(`decrease` read at `V (k+1) ≥ 0`; with `A = 2 m Λ` this is the paper's (3.4) bound on `S_k`). -/
lemma movement_bounded (k : ℕ) : (h.S k) ^ 2 ≤ h.A * h.V k := by
  have hV' : 0 ≤ h.V (k + 1) := h.hV (k + 1)
  have h2 : (h.S k) ^ 2 / h.A ≤ h.V k := by linarith [h.decrease k]
  have h3 : (h.S k) ^ 2 / h.A * h.A = (h.S k) ^ 2 := div_mul_cancel₀ _ (ne_of_gt h.hA)
  calc (h.S k) ^ 2 = (h.S k) ^ 2 / h.A * h.A := by rw [h3]
    _ ≤ h.V k * h.A := mul_le_mul_of_nonneg_right h2 h.hA.le
    _ = h.A * h.V k := by ring

/-- **Lemma 69.2b, (3.9)**: one sweep contracts whenever the head excess is at least the floor and
at least `R′`, namely `2 β₀ ≤ E k` and `R ≤ E k`. Then `V (k+1) ≤ (1 - c) V k` with
`c = lam / (8 m A γ ^ 2)`.

This is the paper's step (v), with each coefficient as printed: (3.4) gives `S k ^ 2 / (2 m Λ) =
S k ^ 2 / A`; (3.6) inverted with `E k ≥ 2 β₀` gives `S k ≥ E k / (2 γ)`; (3.8), which is available
because `E k ≥ R′`, gives `E k ^ 2 ≥ lam V k / (2 m)`; and `lam V k / (2 m) / (4 γ ^ 2 A) =
lam V k / (8 m A γ ^ 2)`.

Note the hypothesis is on `E k`, not on `V k`: there is no `V`-only threshold for the contraction
(Remark 69.2d). -/
lemma contraction_when_excess_large {k : ℕ} (hβ : 2 * h.β₀ ≤ h.E k) (hR : h.R ≤ h.E k) :
    h.V (k + 1) ≤ (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) * h.V k := by
  have hγ : 0 < h.γ := lt_of_lt_of_le zero_lt_one h.hγ
  -- (3.6) inverted: `E k ≤ β₀ + γ S k` and `2 β₀ ≤ E k` give `S k ≥ E k / (2 γ)`
  have hS2 : h.E k / (2 * h.γ) ≤ h.S k := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hγ)]
    nlinarith [h.control k, hβ]
  -- squaring: `S k ^ 2 ≥ E k ^ 2 / (4 γ ^ 2)`
  have hSsq : (h.E k) ^ 2 / (4 * h.γ ^ 2) ≤ (h.S k) ^ 2 := by
    have h1 : (h.E k / (2 * h.γ)) ^ 2 ≤ (h.S k) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (h.hE k) (mul_pos (by norm_num) hγ).le) hS2 2
    have h2 : (2 * h.γ) ^ 2 = 4 * h.γ ^ 2 := by ring
    rwa [div_pow, h2] at h1
  -- (3.8) divided by `4 γ ^ 2`: `lam V k / (2 m) / (4 γ ^ 2) = lam V k / (8 m γ ^ 2)`
  have hmove : h.lam * h.V k / (2 * h.m) / (4 * h.γ ^ 2) ≤ (h.S k) ^ 2 := by
    have hden : 0 < 4 * h.γ ^ 2 := mul_pos (by norm_num) (pow_pos hγ 2)
    have hlow : h.lam * h.V k / (2 * h.m) / (4 * h.γ ^ 2) ≤ (h.E k) ^ 2 / (4 * h.γ ^ 2) :=
      div_le_div_of_nonneg_right (h.lower_cond k hR) hden.le
    linarith [hlow, hSsq]
  -- divide by `A = 2 m Λ` and collect the rate `c = lam / (8 m A γ ^ 2)`
  have hmoveA : h.lam * h.V k / (2 * h.m) / (4 * h.γ ^ 2) / h.A ≤ (h.S k) ^ 2 / h.A :=
    div_le_div_of_nonneg_right hmove h.hA.le
  calc h.V (k + 1) ≤ h.V k - (h.S k) ^ 2 / h.A := h.decrease k
    _ ≤ h.V k - h.lam * h.V k / (2 * h.m) / (4 * h.γ ^ 2) / h.A := by linarith
    _ = h.V k - h.lam * h.V k / (8 * h.m * h.A * h.γ ^ 2) := by
        field_simp
        ring
    _ = (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) * h.V k := by
        field_simp

/-- The closing step of Theorem 69.1, (3.7) with Remark 69.2d: a small potential forces a small
head excess. Since `E k ≥ 0` and `E k ^ 2 ≤ 2 Λe V k < τ ^ 2` whenever `V k < τ ^ 2 / (2 Λe)`, the
excess is strictly below `τ`; this is the half of the argument that needs no strong convexity. -/
lemma small_potential_small_excess {k : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (hv : h.V k < τ ^ 2 / (2 * h.Λe)) : h.E k < τ := by
  have hΛ : 0 < 2 * h.Λe := by linarith [h.hΛe]
  have hkey : 2 * h.Λe * h.V k < τ ^ 2 := by
    rw [lt_div_iff₀ hΛ] at hv
    linarith
  have hsq : (h.E k) ^ 2 < τ ^ 2 := by linarith [h.upper k]
  have habs : |h.E k| < |τ| := sq_lt_sq.mp hsq
  rwa [abs_of_nonneg (h.hE k), abs_of_pos hτ] at habs

/-- The analytic step behind (3.10): with the ceiling count of (3.2),
`n = ⌈ (8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ ^ 2) ⌉ + 1`, the `n`-th power of the contraction
factor already beats the target, `2 Λe V 0 (1 - c) ^ n < τ ^ 2`.

Proof: `L := 2 Λe V 0 / τ ^ 2 ≥ 0` and `c = lam / (8 m A γ ^ 2)`, so the ceiling gives
`log L ≤ (⌈ log L / c ⌉ + 1) c = c n` (strict, because the `+ 1` overshoots), and
`(1 - c) ^ n ≤ exp (-c n) < exp (-log L) = 1 / L = τ ^ 2 / (2 Λe V 0)`, where the first inequality
is `Real.one_sub_le_exp_neg` and the last equality is `Real.exp_log` at `L > 0`. `L = 0` is the
case `V 0 = 0`, where the left-hand side is already `0`. The `+ 1` is what makes the inequality
strict; the paper's `max(1, ·)` is covered because `L ≤ 1` forces `n = 1` and `(1 - c) < 1`. -/
lemma pow_contraction_bound {τ : ℝ} (hτ : 0 < τ) :
    2 * h.Λe * h.V 0 * (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^
        (Nat.ceil ((8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log (2 * h.Λe * h.V 0 / τ ^ 2)) + 1)
      < τ ^ 2 := by
  set L := 2 * h.Λe * h.V 0 / τ ^ 2 with hL
  set N := Nat.ceil ((8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log L) + 1 with hN
  have hτ2 : (0 : ℝ) < τ ^ 2 := pow_pos hτ 2
  have hc_pos : 0 < h.lam / (8 * h.m * h.A * h.γ ^ 2) := h.rate_pos
  have h1c : 0 ≤ 1 - h.lam / (8 * h.m * h.A * h.γ ^ 2) := h.one_sub_rate_nonneg
  have hck : h.lam / (8 * h.m * h.A * h.γ ^ 2) * (8 * h.m * h.A * h.γ ^ 2 / h.lam) = 1 := by
    rw [div_mul_div_comm, mul_comm (8 * h.m * h.A * h.γ ^ 2) h.lam,
      div_self (mul_ne_zero h.hlam.ne' h.den_pos.ne')]
  -- the ceiling overshoots: `log L < c · N`
  have hy_lt : (8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log L < (N : ℝ) := by
    have hle := Nat.le_ceil ((8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log L)
    rw [hN]
    push_cast
    linarith
  have hlog_lt : Real.log L < h.lam / (8 * h.m * h.A * h.γ ^ 2) * (N : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hy_lt hc_pos
    calc Real.log L
        = h.lam / (8 * h.m * h.A * h.γ ^ 2) *
            ((8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log L) := by
          rw [← mul_assoc, hck, one_mul]
      _ < h.lam / (8 * h.m * h.A * h.γ ^ 2) * (N : ℝ) := hmul
  -- `(1 - c) ^ N ≤ exp (-(c N))`
  have hpow_le : (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ N
      ≤ Real.exp (-(h.lam / (8 * h.m * h.A * h.γ ^ 2) * (N : ℝ))) := by
    have h1 : (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ N
        ≤ (Real.exp (-(h.lam / (8 * h.m * h.A * h.γ ^ 2)))) ^ N :=
      pow_le_pow_left₀ h1c (Real.one_sub_le_exp_neg _) N
    have h2 : (Real.exp (-(h.lam / (8 * h.m * h.A * h.γ ^ 2)))) ^ N
        = Real.exp (-(h.lam / (8 * h.m * h.A * h.γ ^ 2) * (N : ℝ))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    linarith [h1, h2]
  by_cases hnum : 2 * h.Λe * h.V 0 = 0
  · -- `V 0 = 0`: the left-hand side is `0`
    have hzero : 2 * h.Λe * h.V 0 * (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ N = 0 := by
      rw [hnum, zero_mul]
    rw [hzero]
    exact pow_pos hτ 2
  · -- `L > 0`: `exp (-log L) = 1 / L`
    have hnn : 0 ≤ 2 * h.Λe * h.V 0 := by
      have hV0 : 0 ≤ h.V 0 := h.hV 0
      nlinarith [h.hΛe, hV0]
    have hpos : 0 < 2 * h.Λe * h.V 0 := lt_of_le_of_ne hnn (Ne.symm hnum)
    have hLpos : 0 < L := by
      rw [hL]
      exact div_pos hpos hτ2
    have hexp_lt : Real.exp (-(h.lam / (8 * h.m * h.A * h.γ ^ 2) * (N : ℝ))) < L⁻¹ := by
      have h1 : Real.exp (-(h.lam / (8 * h.m * h.A * h.γ ^ 2) * (N : ℝ)))
          < Real.exp (-Real.log L) := Real.exp_lt_exp.mpr (by linarith [hlog_lt])
      have h2 : Real.exp (-Real.log L) = L⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hLpos]
      rw [h2] at h1
      exact h1
    have hfin : 2 * h.Λe * h.V 0 * L⁻¹ = τ ^ 2 := by
      rw [hL, inv_div]
      exact mul_div_cancel₀ (τ ^ 2) (ne_of_gt hpos)
    calc 2 * h.Λe * h.V 0 * (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ N
        ≤ 2 * h.Λe * h.V 0 * Real.exp (-(h.lam / (8 * h.m * h.A * h.γ ^ 2) * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le hnn
      _ < 2 * h.Λe * h.V 0 * L⁻¹ := mul_lt_mul_of_pos_left hexp_lt hpos
      _ = τ ^ 2 := hfin

/-- The counting core of (vi): if the potential after `n` sweeps is already below
`τ ^ 2 / (2 Λe)`, then some head among `0, …, n` has excess below `τ`.

Proof by contradiction: if every `E k ≥ τ` for `k ≤ n`, every sweep contracts
(`contraction_when_excess_large`, using `τ ≥ 2 β₀` and `τ ≥ R′`), so `V n ≤ (1 - c) ^ n V 0`, and
(3.7) would give `τ ^ 2 ≤ E n ^ 2 ≤ 2 Λe V n < τ ^ 2`. -/
lemma exists_lt_of_pow_bound {τ : ℝ} {n : ℕ} (hτ : 0 < τ) (hβ : 2 * h.β₀ ≤ τ) (hR : h.R ≤ τ)
    (hn : 2 * h.Λe * h.V 0 * (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ n < τ ^ 2) :
    ∃ k ≤ n, h.E k < τ := by
  by_contra hcon
  push Not at hcon
  have h1c : 0 ≤ 1 - h.lam / (8 * h.m * h.A * h.γ ^ 2) := h.one_sub_rate_nonneg
  -- every sweep contracts, so the potential decays geometrically
  have key : ∀ j ≤ n, h.V j ≤ (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ j * h.V 0 := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
        have hjn : j ≤ n := Nat.le_of_succ_le hj
        have hrec := ih hjn
        have hstep : h.V (j + 1) ≤ (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) * h.V j :=
          h.contraction_when_excess_large (k := j) (hβ.trans (hcon j hjn))
            (hR.trans (hcon j hjn))
        calc h.V (j + 1) ≤ (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) * h.V j := hstep
          _ ≤ (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) *
                ((1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ j * h.V 0) :=
              mul_le_mul_of_nonneg_left hrec h1c
          _ = (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ (j + 1) * h.V 0 := by ring
  have hVn : h.V n ≤ (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ n * h.V 0 := key n le_rfl
  have hEn : τ ≤ h.E n := hcon n le_rfl
  have h2Λ : 0 ≤ 2 * h.Λe := by linarith [h.hΛe]
  have hmul : 2 * h.Λe * h.V n
      ≤ 2 * h.Λe * ((1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ n * h.V 0) :=
    mul_le_mul_of_nonneg_left hVn h2Λ
  have hrew : 2 * h.Λe * ((1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ n * h.V 0)
      = 2 * h.Λe * h.V 0 * (1 - h.lam / (8 * h.m * h.A * h.γ ^ 2)) ^ n := by ring
  have hsq : (h.E n) ^ 2 < τ ^ 2 := by linarith [h.upper n, hmul, hrew, hn]
  have hτ2 : τ ^ 2 ≤ (h.E n) ^ 2 := by nlinarith [hEn, hτ]
  linarith

/-- **Theorem 69.1, the counting form (3.2)–(3.3)**: for every `τ` with `2 β₀ ≤ τ` and `R′ ≤ τ`
(in the paper `τ = max(2 (b∞ + g), R′)`), the ceiling count
`n = ⌈ (8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ ^ 2) ⌉ + 1` satisfies
`∃ k ≤ n, E k < τ`.

This is (3.3) `min_{1 ≤ k ≤ K+1} E_k < τ` with the index shifted so that `k = 0` is the first head
`x^(1)`; `n` plays the role of the paper's `K`, and is one larger in the worst case (see the last
sentence). The constant `1 / c = 8 m A γ ^ 2 / lam` is `16 m ^ 2 Λ γ ^ 2 / λ_min`, i.e. (3.2)'s
`16 m ^ 2 κ (1 + Λ_off / Λ) ^ 2` with `Λ` in place of `Λ_eig ≤ Λ_eig` (Remark 69.1d). The index is
where the encoding is deliberately slightly stronger than (3.3): `n = ⌈·⌉ + 1` is (3.2)'s
`⌈max(1, ·)⌉` plus the `+ 1` that makes the ceiling overshoot strict in `pow_contraction_bound`, and
when the ceiling lands exactly on an integer — or when the `max(1, ·)` branch is active — `n` exceeds
the paper's `K` by one. So the conclusion here is `∃ k ≤ K + 1` where the paper says "among the
`K+1` heads"; the extra head only lets the bound be one sweep weaker, but it is a worst case, not
merely the `V 0 = 0` degenerate branch.

The proof is the disjunctive induction of step (vi): either some earlier head already has
`E k < τ`, or every sweep up to `n` contracts and the potential is below `τ ^ 2 / (2 Λe)` at `n`,
which (3.7) turns into `E n < τ`. -/
theorem existence {τ : ℝ} (hτ : 0 < τ) (hβ : 2 * h.β₀ ≤ τ) (hR : h.R ≤ τ) :
    ∃ k ≤ Nat.ceil ((8 * h.m * h.A * h.γ ^ 2 / h.lam) * Real.log (2 * h.Λe * h.V 0 / τ ^ 2)) + 1,
      h.E k < τ :=
  h.exists_lt_of_pow_bound hτ hβ hR (h.pow_contraction_bound hτ)

end LyapSetup69

end QuantumMachineLearning.QuantumBoltzmannTraining
