module

public import QuantumMachineLearning.QuantumBoltzmannTraining.LyapEndToEnd
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!

# Certificate soundness and triggering (round 74): Theorem 70.1's deterministic half

Theorem 69.1 (`LyapEndToEnd.theorem_69_1`) is an existence statement about the `R'`-excess
`E (x k) = max_j (|f_j (x k)| - R')_+` at the sweep heads. The learner, however, never sees `f`:
it sees a reported residual `Φ̂`, and the excess is not a quantity it can compute. Round 70 of the
paper turns the existence statement into an algorithm by testing, at every sweep boundary `y`, the
**certificate**

  `Cert y θ`  iff  `∀ j, |Φ̂_j(y)| ≤ θ`,

with the threshold `θ := ε - ρ` and `ρ := b∞ + g`, on the **shrunk target** `ε₀ := ε - 2ρ` (the
band becomes `R' = ε₀/2`). This module proves the deterministic half of that theorem on top of the
sweep trace of `LyapEndToEnd`.

## Proved here

* `cert_sound` — **Proposition 50(B), soundness** (pointwise, with the accuracy at `y` as an
  explicit hypothesis): if the report is within `ρ = b∞ + g` of the truth at `y` and `Cert y θ`
  holds, then `∀ j, |f_j(y)| ≤ θ + ρ`. With `θ = ε - ρ` this is the paper's `max_j |f_j| ≤ ε`.
  No constant of the problem is used, only the triangle inequality. `cert_sound_at_head` is the
  same statement at a sweep head, where the accuracy comes from the field `est_le`.
* `trigger_of_small_excess` — **completeness, pointwise**: if the `R'`-excess at a sweep head
  `x k` is below `τ₀ := ε₀/2`, then `|f_j (x k)| < R' + τ₀ ≤ ε₀` (`residual_le_of_excess_lt` plus
  the band condition `R' ≤ ε₀/2`), hence `|Φ̂_j (x k)| < ε₀ + ρ = θ`: the certificate passes at that
  head. This is the step that needs the target to shrink from `ε` to `ε₀ = ε - 2ρ`: one `ρ` is
  spent on the report (`|Φ̂ - f| ≤ ρ`), one on the threshold (`θ = ε - ρ`).
* `trigger_within` — **completeness, counting**: Theorem 69.1 at `τ = τ₀` produces a head `x k`
  with `k ≤ K(ε₀)` and excess below `τ₀`; by the pointwise step the certificate passes there.
* `cert_at_sweep_end` — **every head is a boundary**: by `hnext`, `x k = query (k-1) m` is the end
  of sweep `k-1` for `k ≥ 1`. So `Cert` at the head of sweep `k` is exactly the rule evaluated at
  the end of sweep `k-1` — "the certificate fires at the end of some sweep" is the same statement
  as "it fires at some head".
* `theorem_70_1` — **Theorem 70.1, deterministic half**: some `k ≤ K(ε₀)` satisfies both
  `Cert (x k) θ` (the test the learner can run passes) and `∀ j, |f_j (x k)| ≤ ε` (the point it
  outputs is `ε`-good).

## The ledger

All the paper's constants are definitions on the data, not extra fields:

`ρ := b∞ + g` (`rho`), `ε₀ := ε - 2ρ` (`eps0`), `τ₀ := ε₀/2` (`tau0`),
`θ := ε - ρ = ε₀ + ρ` (`theta`).

The side conditions are fields of `TriggerSetup`:

* `hε : 0 < ε` — the target tolerance is positive (so that `τ₀ > 0`);
* `hρ.1 : 2ρ ≤ ε` — `ε₀ ≥ 0`;
* `hρ.2 : ρ ≤ ε/6` — the paper's (0.1), `b∞ + g ≤ ε/6`, which is equivalent to `ρ ≤ ε₀/4`; it
  gives `2ρ ≤ τ₀` (the hypothesis `2 (b∞ + g) ≤ τ` of Theorem 69.1 at `τ = τ₀`) and
  `τ₀ > 0`, since `ε₀ = ε - 2ρ ≥ 2ε/3`;
* `hband : R' ≤ ε₀/2 = τ₀` — the paper has `R' = ε₀/2` exactly and only the inequality is used.

The two `ρ`'s are booked one to each side of `cert_sound`: `hband` gives the true residual
`< R' + τ₀ ≤ ε₀ = ε - 2ρ` at the good head, the report costs `ρ`, and `θ = ε - ρ` leaves nothing
over: `ε₀ + ρ = θ`. `eps0_le_eps` records the monotonicity `ε₀ ≤ ε` used implicitly by the
paper's "the output of the learner is `ε`-good".

## The count `K(ε₀)`

The count is Theorem 69.1's, read at `τ = τ₀` (with `A = 2 m Λ` and `γ = 1 + Λ_off / Λ`):

  `K(ε₀) = ⌈ (8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ₀ ^ 2) ⌉ + 1`

i.e. `⌈ 16 m ^ 2 Λ γ ^ 2 / λ_min · log (2 Λ_eig V̄⁰ / τ₀ ^ 2) ⌉ + 1`, which is the paper's
Theorem 70.1 count `⌈ max (1, 16 m ^ 2 κ (1 + Λ_off/Λ) ^ 2 ln (2 Λ_eig V̄⁰ / τ₀ ^ 2)) ⌉`
(round-70 draft, (0.3)) with `κ = Λ_eig / λ_min` and `Λ ≤ Λ_eig`: the `+ 1` and the `max 1` are
the shifts the Lean encoding of Theorem 69.1 already carries (`LyapEndToEnd.theorem_69_1` states
the ceiling `+ 1`, and its index `k = 0` is the paper's first head `x^(1)`; the paper's `K` counts
sweeps from `x^(1)`, so its `K` is the `Nat.ceil ·` of the statement below).

## The noise (next round)

`est_le` is an assumption about the sweep heads `x k`, `k = 0, 1, …, K(ε₀)` — the only points at
which the certificate is evaluated — not about every point `y`. This is the form a finite-sample
argument can deliver: `K(ε₀) + 1` heads times `m` coordinates is a finite union, whereas a
uniform-in-`y` event is not the kind of event a finite sample gives. (Until round 75 the field was
`∀ y j`; the proof only ever used it at `x k`, so the statement was weakened without losing
anything.)

This module is the deterministic logic "given that the estimates are `ρ`-accurate at the heads,
the rule fires within `K(ε₀)` and what it accepts is `ε`-good". The stochastic half — that `n_s`
fresh estimates per coordinate satisfy `est_le` simultaneously on the `m` coordinates and the
`K + 1` heads with high probability (Hoeffding per coordinate, union bound) — is not in this
module, and neither is the construction of the learner and of the report `Φ̂` (they are
`SweepTrace` data), the concrete values of `m`, `Λ`, `Λ_off`, `Λ_eig`, `λ_min`, or the optimality
of `ε/6`.
-/

set_option autoImplicit false

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- The sweep trace of `LyapEndToEnd` plus the two things the certificate rule needs: a reported
residual `est` (the learner's `Φ̂` at the points where the rule is evaluated) with its `b∞ + g`
accuracy `est_le` **at the sweep heads**, and the ledger of Theorem 70.1 — the target `ε`, the positivity of `ε`, the
paper's condition `b∞ + g ≤ ε/6` (with `2 (b∞ + g) ≤ ε`), and the band condition `R' ≤ ε₀/2`.

Everything else is inherited from `SweepTrace`: the objective `F`, the gradient `f`, the constants
`lam`, `Λe`, `R`, `Λ`, `Λ_off`, `binf`, `noise`, the report `Φhat` of the learner and its bias
bound `bias_le`, the sweep heads `x`, the query points `query`, the moves `xi_seq` and the trace
hypotheses `hstart`, `hnext`, `step` (T1), `xi_rule` (T2), `lip` (T3). -/
structure TriggerSetup (m : ℕ) extends SweepTrace m where
  /-- The device's report of the residual at a point — the quantity the certificate tests. -/
  est : (Fin m → ℝ) → Fin m → ℝ
  /-- The estimation event: at every **sweep head** `x k`, every reported coordinate is within
  `b∞ + g` of the true one. This is the only place where the bias and the noise enter. The rule is
  evaluated only at heads (`Cert (x k) θ`), and the head set is finite — `K(ε₀) + 1` points, `m`
  coordinates each — which is exactly the event that a Hoeffding bound plus a union bound can
  supply. A uniform-in-`y` event would be strictly stronger than anything a finite sample gives. -/
  est_le : ∀ k j, |est (x k) j - f (x k) j| ≤ binf + noise
  /-- The target tolerance `ε` of the theorem. -/
  ε : ℝ
  /-- The tolerance is positive, so that the Lyapunov threshold `τ₀ = ε₀/2` is positive. -/
  hε : 0 < ε
  /-- The paper's ledger condition (0.1), `b∞ + g ≤ ε/6` (equivalently `ρ ≤ ε₀/4`), together with
  the sign `2 (b∞ + g) ≤ ε`. The first conjunct is implied by the second; it is kept as the
  paper's first inequality. -/
  hρ : 2 * (binf + noise) ≤ ε ∧ binf + noise ≤ ε / 6
  /-- The band condition `R' ≤ ε₀/2`: the paper runs the learner with the smaller band
  `R' = ε₀/2`, and only the inequality is used below. -/
  hband : R ≤ (ε - 2 * (binf + noise)) / 2

namespace TriggerSetup

noncomputable section

variable {m : ℕ}

/-- `ρ := b∞ + g`: the total per-coordinate corruption of one reported coordinate. -/
def rho (h : TriggerSetup m) : ℝ := h.binf + h.noise

/-- The shrunk target `ε₀ := ε - 2ρ`: one `ρ` for the report and one for the threshold. -/
def eps0 (h : TriggerSetup m) : ℝ := h.ε - 2 * h.rho

/-- The Lyapunov threshold `τ₀ := ε₀/2`, which is also the paper's band `R' = ε₀/2`. -/
def tau0 (h : TriggerSetup m) : ℝ := h.eps0 / 2

/-- The certificate threshold `θ := ε - ρ`. -/
def theta (h : TriggerSetup m) : ℝ := h.ε - h.rho

/-- The certificate at the point `y` with threshold `θ`: every reported coordinate is at most
`θ`. This is the paper's (0.2), the only test the learner can run. -/
def Cert (h : TriggerSetup m) (y : Fin m → ℝ) (θ : ℝ) : Prop := ∀ j, |h.est y j| ≤ θ

/-- The `R'`-excess of the trace at `y` (a view of `LyapBoundsSetup.excess` through the trace). -/
abbrev excess (h : TriggerSetup m) (y : Fin m → ℝ) : ℝ := h.toSweepTrace.excess y

/-- The potential `V y = F y - F x*` of the trace (a view of `LyapBoundsSetup.V`). -/
abbrev V (h : TriggerSetup m) (y : Fin m → ℝ) : ℝ := h.toSweepTrace.V y

/-- `ρ` is `b∞ + g` by definition. -/
lemma rho_eq (h : TriggerSetup m) : h.rho = h.binf + h.noise := rfl

/-- The shrunk target does not exceed the target: `ε₀ ≤ ε`, because `ρ ≥ 0`. -/
lemma eps0_le_eps (h : TriggerSetup m) : h.eps0 ≤ h.ε := by
  have hb : 0 ≤ h.binf + h.noise := by linarith [h.hb, h.hnoise]
  simp only [eps0, rho]
  linarith

/-- **Proposition 50(B), soundness of the certificate**: if every reported coordinate at `y` is at
most `θ` and the report is `ρ = b∞ + g`-accurate *at that point*, then every true coordinate is at
most `θ + ρ`. With `θ = ε - ρ` (the field `theta`) this is the paper's `max_j |f_j| ≤ ε`; no
constant of the problem enters, only `|f_j| ≤ |Φ̂_j| + |Φ̂_j - f_j|`.

The accuracy at `y` is an explicit hypothesis, not a global field: `est_le` holds only at the sweep
heads, see `cert_sound_at_head`. -/
theorem cert_sound (h : TriggerSetup m) {y : Fin m → ℝ} {θ : ℝ}
    (hacc : ∀ j, |h.est y j - h.f y j| ≤ h.rho) (hc : Cert h y θ) :
    ∀ j, |h.f y j| ≤ θ + h.rho := by
  intro j
  have htri : |h.f y j| ≤ |h.est y j| + |h.est y j - h.f y j| := by
    have habs := abs_add_le (h.f y j - h.est y j) (h.est y j)
    have hsum : h.f y j - h.est y j + h.est y j = h.f y j := by ring
    rw [hsum, abs_sub_comm (h.f y j) (h.est y j)] at habs
    linarith
  have h1 : |h.est y j| ≤ θ := hc j
  have h2 : |h.est y j - h.f y j| ≤ h.rho := hacc j
  linarith

/-- **Proposition 50(B) at a sweep head**: the estimation event `est_le` supplies the accuracy
`ρ = b∞ + g` at every head, so the certificate is sound there. This is the form Theorem 70.1
consumes. -/
theorem cert_sound_at_head (h : TriggerSetup m) (k : ℕ) {θ : ℝ} (hc : Cert h (h.x k) θ) :
    ∀ j, |h.f (h.x k) j| ≤ θ + h.rho :=
  h.cert_sound (h.est_le k) hc

/-- **Completeness, pointwise**: if the `R'`-excess at a sweep head `x k` is below `τ₀ = ε₀/2`,
then `Cert (x k) θ` holds with `θ = ε - ρ`. The true residual at the head is
`< R' + τ₀ ≤ ε₀` (`residual_le_of_excess_lt` and `hband`), and the report adds at most `ρ`, so
`|Φ̂_j| < ε₀ + ρ = θ`. -/
theorem trigger_of_small_excess (h : TriggerSetup m) (k : ℕ)
    (hsmall : h.excess (h.x k) < h.tau0) : Cert h (h.x k) h.theta := by
  intro j
  simp only [rho, eps0, tau0, theta] at hsmall ⊢
  have hres := h.toSweepTrace.residual_le_of_excess_lt (h.x k) hsmall j
  have hband := h.hband
  have hlow : |h.f (h.x k) j| < h.ε - 2 * (h.binf + h.noise) := by linarith
  have htri : |h.est (h.x k) j| ≤ |h.f (h.x k) j| + |h.est (h.x k) j - h.f (h.x k) j| := by
    have habs := abs_add_le (h.est (h.x k) j - h.f (h.x k) j) (h.f (h.x k) j)
    have hsum : h.est (h.x k) j - h.f (h.x k) j + h.f (h.x k) j = h.est (h.x k) j := by ring
    rw [hsum] at habs
    linarith
  have h2 : |h.est (h.x k) j - h.f (h.x k) j| ≤ h.binf + h.noise := h.est_le k j
  linarith

/-- **Completeness, counting**: the certificate passes at some sweep head among the first
`K(ε₀) = ⌈ (8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ₀ ^ 2) ⌉ + 1` (with `A = 2 m Λ` and
`γ = 1 + Λ_off / Λ`), the count of Theorem 69.1 at `τ = τ₀`.

The hypotheses of Theorem 69.1 at `τ₀` are supplied by the ledger: `τ₀ > 0` by `hε` and
`ρ ≤ ε/6`, `2 (b∞ + g) ≤ τ₀` by `ρ ≤ ε/6` again, and `R' ≤ τ₀` by `hband`. -/
theorem trigger_within (h : TriggerSetup m) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / h.tau0 ^ 2)) + 1,
      Cert h (h.x k) h.theta := by
  have hτ : 0 < h.tau0 := by
    simp only [rho, eps0, tau0]
    linarith [h.hε, h.hρ.2]
  have hβ : 2 * (h.binf + h.noise) ≤ h.tau0 := by
    simp only [rho, eps0, tau0]
    linarith [h.hρ.2]
  have hRt : h.R ≤ h.tau0 := h.hband
  obtain ⟨k, hk, hex⟩ := h.toSweepTrace.theorem_69_1 hτ hβ hRt
  exact ⟨k, hk, h.trigger_of_small_excess k hex⟩

/-- **Theorem 70.1 (deterministic half)**: some sweep head `x k` with
`k ≤ K(ε₀) = ⌈ (8 m A γ ^ 2 / lam) · log (2 Λe V 0 / τ₀ ^ 2) ⌉ + 1` passes the certificate
(`Cert (x k) θ`) and has every true residual coordinate at most `ε`.

The certificate is what the learner can evaluate; the bound `≤ ε` is `cert_sound` at
`θ + ρ = (ε - ρ) + ρ = ε`. The point `x k` is a sweep boundary: for `k ≥ 1` it is the end of sweep
`k - 1` (`cert_at_sweep_end`), so the rule fires at a boundary it can see, and the point it accepts
is the point the learner outputs. -/
theorem theorem_70_1 (h : TriggerSetup m) :
    ∃ k ≤ Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
        Real.log (2 * h.Λe * h.V (h.x 0) / h.tau0 ^ 2)) + 1,
      Cert h (h.x k) h.theta ∧ ∀ j, |h.f (h.x k) j| ≤ h.ε := by
  obtain ⟨k, hk, hc⟩ := h.trigger_within
  refine ⟨k, hk, hc, ?_⟩
  intro j
  have hs := h.cert_sound_at_head k hc j
  simp only [theta, rho] at hs ⊢
  linarith

/-- **Every head is a boundary**: for `k ≥ 1` the head `x k` of sweep `k` is the end of sweep
`k - 1`, `x k = query (k - 1) m` (`hnext`). So the certificate passing at the head of sweep `k` is
the same statement as the rule passing at the end of sweep `k - 1`. -/
lemma cert_at_sweep_end (h : TriggerSetup m) {k : ℕ} (hk : 0 < k)
    (hc : Cert h (h.x k) h.theta) : Cert h (h.query (k - 1) m) h.theta := by
  have hx : h.query (k - 1) m = h.x k := by
    have hh := h.hnext (k - 1)
    rw [show k - 1 + 1 = k from Nat.sub_add_cancel hk] at hh
    exact hh.symm
  rw [hx]
  exact hc

end

end TriggerSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
