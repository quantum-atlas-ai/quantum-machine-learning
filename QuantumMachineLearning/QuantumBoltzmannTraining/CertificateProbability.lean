module

public import QuantumMachineLearning.QuantumBoltzmannTraining.CertificateTrigger
public import QuantumMachineLearning.QuantumBoltzmannTraining.ShadowConcentration
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The probability face of the certificate (round 81): per-point Hoeffding, union bound, the
# sample size `n_s`, and the interface to Theorem 70.1

`CertificateTrigger` proves the **deterministic** half of Theorem 70.1: it carries, as a structure
field `est_le`, the hypothesis that the learner's report `est` is within `ρ = b∞ + g` of the truth
`f` at every sweep head `x k`, and concludes that some head within
`K(ε₀) = ⌈(8 m A γ²/lam) log(2 Λ_eig V 0 / τ₀²)⌉ + 1` passes the certificate and is `ε`-good.
That field is exactly the event a finite-sample argument has to deliver. This module supplies it,
with probability `≥ 1 - δ`, for `n_s` fresh copies per query point.

## The counting

The certificate is evaluated at the heads `x k` for `k = 0, …, K(ε₀)`, on each of the `m`
coordinates, so the union bound runs over at most

`N := (K(ε₀) + 1) · m`

**query points** (`ProbTriggerSetup.Kbound` is `K(ε₀)`; the paper's `2 m K` is a safe upper bound
for this count, and `ProbSetup.N` is a free parameter with the only hypothesis
`(K(ε₀) + 1) · m ≤ N`, so any larger count works too). For one query point

`P(|X̂ - μ| ≥ g) ≤ 2 exp(-n_s g² / 2)`

is Hoeffding's inequality for a mean of `n_s` independent samples in `[-1, 1]`. The **union bound**

`P(∃ a point with deviation ≥ g) ≤ N · 2 exp(-n_s g² / 2)`

then gives, at `n_s := ⌈(2/g²) · log(2N/δ)⌉`,

`N · 2 exp(-n_s g² / 2) ≤ δ`

(`ns_choice`), i.e. the certificate is reliable with probability at least `1 - δ`.

## Proved here (no extra hypotheses beyond the data)

* `hoeffding_tail` — the real-number step: if `n ≥ (2/g²) log(2/δ')` then
  `2 exp(-n g²/2) ≤ δ'`;
* `ns_choice` — the ceiling choice `n_s = ⌈(2/g²) log(2N/δ)⌉` gives `N · 2 exp(-n_s g²/2) ≤ δ`;
* `union_bound` — the measure-theoretic union bound `μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i)`
  for a finite index set (this is Mathlib's `measureReal_biUnion_finset_le`, packaged for the
  budget form used below; it needs no measurability hypotheses);
* `hoeffding_sum_tail` — **the single-point Hoeffding bound of `ShadowConcentration`**, read in the
  sample-size form (`a = -1`, `b = 1`, `ε = n g`), so the per-point tail is the library's theorem
  and not a new assumption;
* `bad_point`, `bad_event`, `joint_event`, `mem_joint_event_iff` — the joint event "every query
  point's report is within `g`" as the complement of the finite union of the per-point bad events;
* `union_bound_joint` — `μ.real (bad_event) ≤ P.δ`, from `union_bound` and `ns_choice`;
* `measurableSet_bad_event` — the bad event is measurable once the report is, so that the
  probability of its complement is `1` minus its probability;
* `ProbTriggerSetup` — the deterministic data of `TriggerSetup` **without** the field `est_le`
  (`SweepTrace` plus the ledger `ε`, `hε`, `hρ`, `hband`, with `rho`/`eps0`/`tau0`/`theta` and the
  count `Kbound`);
* `trigger_within`, `certificate_conclusion_on_event` — Theorem 70.1 re-read from the accuracy held
  *only on the finite head set* (the form the union bound delivers): excess below `τ₀` at a head
  within `Kbound` passes the certificate and is `ε`-good;
* `toTrigger`, `theorem_70_1_of_event` — the literal interface: on the event that `est` is
  `ρ`-accurate at **every** head (the structure field `est_le`), the `TriggerSetup` of
  `CertificateTrigger` is constructed and its `theorem_70_1` applies verbatim;
* `certificate_reliable` — the combined statement: `1 - δ ≤ P(joint event)` and, on the joint
  event, some head within `Kbound` passes the certificate and is `ε`-good.

## Assumed (and not proved here)

* the per-point Hoeffding tail `μ.real (bad point) ≤ 2 exp(-n_s g²/2)` enters
  `certificate_reliable` as the hypothesis `hHoeff` and `union_bound_joint` as its last step: for a
  concrete model it is `hoeffding_sum_tail` (samples in `[-1, 1]`), but the modelling step "the
  report at a query point is the sample mean of `n_s` independent fresh samples, and the samples of
  different query points are jointly independent on a common probability space" is not formalised
  here — the abstract report `est ω` is given;
* all the deterministic data and ledger of `SweepTrace` (`CertificateTrigger`, round 74): the
  objective, the gradient, the constants, the trace hypotheses (T1)–(T3), the target `ε` and the
  paper's `b∞ + g ≤ ε/6`; these are fields, not theorems, also in `CertificateTrigger`;
* the concrete values of `m`, `Λ`, `Λ_off`, `Λ_eig`, `λ_min`, and the construction of the learner
  and of its report.

Nothing in this file is stochastic beyond the measure-theoretic union bound: the randomness is
concentrated in the hypothesis `hHoeff`. `ShadowConcentration` carries the factor
`c = ((b - a)/2)²` of bounded samples (`9^k` for a weight-`k` Pauli); here the accuracy `g` is
measured in the units of the estimate, so the `[-1, 1]` normalization `c = 1` is used.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-! ### The sample-size bookkeeping -/

/-- The sample-size data of the certificate's probability face: the number `N` of query points the
union bound runs over, the accuracy `g` at which each coordinate is estimated, the failure
probability `δ`, and the natural range assumptions `0 < g`, `0 < δ < 1`, `0 < N`.

The number of copies per coordinate is not a field: it is *chosen* as
`ns = ⌈(2/g²) log(2N/δ)⌉` (`ProbSetup.ns`), the value for which `ns_choice` proves
`N · 2 exp(-ns g²/2) ≤ δ`. -/
structure ProbSetup where
  /-- The number of query points (heads times coordinates). -/
  N : ℕ
  /-- The accuracy `g` of a single coordinate estimate. -/
  g : ℝ
  /-- The tolerated failure probability `δ`. -/
  δ : ℝ
  /-- At least one query point, so that `N` is a meaningful budget. -/
  hN : 0 < N
  /-- A positive accuracy, so that the exponent `g²/2` is positive. -/
  hg : 0 < g
  /-- A positive failure probability. -/
  hδ : 0 < δ
  /-- A failure probability below one: the reliable event has positive probability. (Only the
  range is recorded; the statements below need `0 < δ` and `0 < N`.) -/
  hδ1 : δ < 1

namespace ProbSetup

/-- `n_s := ⌈(2/g²) · log(2N/δ)⌉`: the number of independent copies per query point. -/
def ns (P : ProbSetup) : ℕ := Nat.ceil ((2 / P.g ^ 2) * Real.log (2 * (P.N : ℝ) / P.δ))

/-- The per-point Hoeffding tail `2 exp(-n_s g²/2)`. -/
def tail (P : ProbSetup) : ℝ := 2 * Real.exp (-(P.ns : ℝ) * P.g ^ 2 / 2)

/-- The per-point tail is positive. -/
lemma tail_pos (P : ProbSetup) : 0 < P.tail := by
  simp only [tail]
  positivity

end ProbSetup

/-! ### The real-arithmetic layer -/

/-- **Single-point Hoeffding tail, sample-size form.** If `n ≥ (2/g²) log(2/δ')` then the
Hoeffding bound `2 exp(-n g²/2)` for `n` independent samples in `[-1, 1]` is at most `δ'`.

This is the step that turns "`n` copies" into "failure probability at most `δ'`"; it is pure real
arithmetic, the concentration inequality itself being `ShadowConcentration.abs_sum_centered_tail`
(`hoeffding_sum_tail` below). -/
theorem hoeffding_tail {n : ℕ} {g δ' : ℝ} (hg : 0 < g) (hδ' : 0 < δ')
    (hn : (2 / g ^ 2) * Real.log (2 / δ') ≤ (n : ℝ)) :
    2 * Real.exp (-(n : ℝ) * g ^ 2 / 2) ≤ δ' := by
  have hg2 : (0 : ℝ) < g ^ 2 := by positivity
  have hhalf : (0 : ℝ) < g ^ 2 / 2 := by positivity
  have hlog : Real.log (2 / δ') ≤ (n : ℝ) * g ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_right hn hhalf.le
    have hL : (2 / g ^ 2) * Real.log (2 / δ') * (g ^ 2 / 2) = Real.log (2 / δ') := by
      field_simp
    have hR : (n : ℝ) * (g ^ 2 / 2) = (n : ℝ) * g ^ 2 / 2 := by ring
    rw [hL, hR] at h
    exact h
  have hpos : (0 : ℝ) < 2 / δ' := by positivity
  have hle : Real.exp (-(n : ℝ) * g ^ 2 / 2) ≤ Real.exp (-(Real.log (2 / δ'))) := by
    apply Real.exp_le_exp.2
    linarith
  have hlogexp : Real.exp (-(Real.log (2 / δ'))) = δ' / 2 := by
    rw [Real.exp_neg, Real.exp_log hpos]
    field_simp
  calc 2 * Real.exp (-(n : ℝ) * g ^ 2 / 2)
      ≤ 2 * Real.exp (-(Real.log (2 / δ'))) := mul_le_mul_of_nonneg_left hle (by norm_num)
    _ = δ' := by rw [hlogexp]; ring

/-- **The sample size `n_s` works.** With `n_s = ⌈(2/g²) log(2N/δ)⌉`, the union-bound budget is at
most `δ`:

`N · 2 exp(-n_s g²/2) ≤ δ`.

The proof applies `hoeffding_tail` at `δ' = δ/N`: the ceiling is at least `(2/g²) log(2/(δ/N))`,
which is `(2/g²) log(2N/δ)`. -/
theorem ns_choice (P : ProbSetup) : (P.N : ℝ) * P.tail ≤ P.δ := by
  have hNpos : (0 : ℝ) < (P.N : ℝ) := by exact_mod_cast P.hN
  have hδN : (0 : ℝ) < P.δ / (P.N : ℝ) := div_pos P.hδ hNpos
  have hkey : (2 / P.g ^ 2) * Real.log (2 / (P.δ / (P.N : ℝ))) ≤ (P.ns : ℝ) := by
    have hle := Nat.le_ceil ((2 / P.g ^ 2) * Real.log (2 * (P.N : ℝ) / P.δ))
    rw [div_div_eq_mul_div]
    exact hle
  have hsingle : 2 * Real.exp (-(P.ns : ℝ) * P.g ^ 2 / 2) ≤ P.δ / (P.N : ℝ) :=
    hoeffding_tail P.hg hδN hkey
  show (P.N : ℝ) * (2 * Real.exp (-(P.ns : ℝ) * P.g ^ 2 / 2)) ≤ P.δ
  calc (P.N : ℝ) * (2 * Real.exp (-(P.ns : ℝ) * P.g ^ 2 / 2))
      ≤ (P.N : ℝ) * (P.δ / (P.N : ℝ)) := mul_le_mul_of_nonneg_left hsingle hNpos.le
    _ = P.δ := by
        have hNne : (P.N : ℝ) ≠ 0 := ne_of_gt hNpos
        field_simp

/-- **The union bound** over a finite index set: the measure of a finite union of events is at most
the sum of the budget functions `p i`. No measurability hypothesis is needed (Mathlib's
`measureReal_biUnion_finset_le`), and the budgets need not be probabilities. -/
theorem union_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {ι : Type*} (s : Finset ι)
    (E : ι → Set Ω) {p : ι → ℝ} (h : ∀ i ∈ s, μ.real (E i) ≤ p i) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p i :=
  (measureReal_biUnion_finset_le s E).trans (Finset.sum_le_sum h)

/-- **The per-point Hoeffding bound of `ShadowConcentration`**, in the form the certificate
consumes: for `n` independent samples in `[-1, 1]`, the centered sum exceeds `n g` with probability
at most `2 exp(-n g²/2)`. Equivalently, the sample mean is off by more than `g` with probability at
most `2 exp(-n g²/2)`.

This is `ShadowConcentration.abs_sum_centered_tail` at `a = -1`, `b = 1` (so the factor
`((b - a)/2)²` is `1`) and `ε = n g`, after folding `(n g)² / (2 n) = n g²/2`; the induction
hypothesis of the certificate is therefore a theorem of the library for the concrete bounded-sample
model, not a new assumption about Hoeffding's inequality. -/
theorem hoeffding_sum_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ)
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, X i ω ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 0 < n)
    {g : ℝ} (hg : 0 < g) :
    μ.real {ω | (n : ℝ) * g ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 / 2) := by
  have hε : (0 : ℝ) ≤ (n : ℝ) * g := by positivity
  have hmain := ShadowConcentration.abs_sum_centered_tail (μ := μ) h_indep hm hb n hε
  have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by norm_num
  have harg :
      -(((n : ℝ) * g) ^ 2) / (2 * (n : ℝ) * (((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
        (-(n : ℝ) * g ^ 2 / 2) := by
    rw [hc]
    push_cast
    field_simp
  simpa only [harg] using hmain

/-! ### The joint event -/

/-- The **per-point bad event**: at the sweep head `x k`, coordinate `j`, the report `est ω` is off
by more than `g`. -/
abbrev bad_point {Ω : Type*} {m : ℕ} (x : ℕ → Fin m → ℝ) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (g : ℝ) (k : ℕ) (j : Fin m) : Set Ω :=
  {ω | g < |est ω (x k) j - f (x k) j|}

/-- The **joint bad event** over the first `K + 1` sweep heads and the `m` coordinates: some query
point's report is off by more than `g`. It is a finite union, so the union bound applies. -/
abbrev bad_event {Ω : Type*} {m : ℕ} (x : ℕ → Fin m → ℝ) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (g : ℝ) (K : ℕ) : Set Ω :=
  ⋃ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.univ : Finset (Fin m)), bad_point x est f g p.1 p.2

/-- The **joint estimation event** (the complement of the joint bad event): at every head among the
first `K + 1` and every coordinate, the report is within `g` of the truth. This is the form of the
estimation hypothesis `est_le` of `CertificateTrigger` that a union bound can deliver: the
certificate rule only ever evaluates the report at sweep heads, and there are finitely many of
them. -/
abbrev joint_event {Ω : Type*} {m : ℕ} (x : ℕ → Fin m → ℝ) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (g : ℝ) (K : ℕ) : Set Ω :=
  (bad_event x est f g K)ᶜ

/-- **The joint event unfolded**: membership is exactly "every query point's report is within
`g`". -/
theorem mem_joint_event_iff {Ω : Type*} {m : ℕ} {x : ℕ → Fin m → ℝ}
    {est : Ω → (Fin m → ℝ) → Fin m → ℝ} {f : (Fin m → ℝ) → Fin m → ℝ} {g : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ joint_event x est f g K ↔ ∀ k ≤ K, ∀ j, |est ω (x k) j - f (x k) j| ≤ g := by
  constructor
  · intro h k hk j
    have hmem : (k, j) ∈ (Finset.range (K + 1)) ×ˢ (Finset.univ : Finset (Fin m)) := by
      rw [Finset.mem_product]
      exact ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), Finset.mem_univ j⟩
    have hpoint : ω ∉ bad_point x est f g k j := fun hc =>
      h (Set.mem_iUnion₂.2 ⟨(k, j), hmem, hc⟩)
    simpa only [bad_point, Set.mem_ofPred_eq, not_lt] using hpoint
  · intro h hc
    unfold bad_event at hc
    rw [Set.mem_iUnion₂] at hc
    obtain ⟨p, hp, hpoint⟩ := hc
    rw [Finset.mem_product] at hp
    have hle := h p.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp.1)) p.2
    simp only [bad_point, Set.mem_ofPred_eq] at hpoint
    linarith

/-! ### The deterministic data without the estimation field -/

/-- The **certificate predicate** `Cert y θ` of `CertificateTrigger` for an arbitrary report
`est`: every reported coordinate at `y` is at most `θ`. The paper's (0.2), separated from the data
so that the same predicate can be applied to the random report `est ω` of the probability face. -/
def CertAt {m : ℕ} (est : (Fin m → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) (θ : ℝ) : Prop :=
  ∀ j, |est y j| ≤ θ

/-- The deterministic data of `TriggerSetup` **without** the estimation field `est_le`: the sweep
trace of `LyapEndToEnd`, the reported residual `est`, the target `ε` and the ledger of Theorem 70.1
(`hε`, the paper's `b∞ + g ≤ ε/6` with `2 (b∞ + g) ≤ ε`, and the band condition `R ≤ ε₀/2`).

The accuracy of the report is deliberately *not* a field: it is the event whose probability is
estimated in `certificate_reliable`, and it is supplied at the place where it is used
(`certificate_conclusion_on_event`, or `toTrigger` for the global form). -/
structure ProbTriggerSetup (m : ℕ) extends SweepTrace m where
  /-- The target tolerance `ε` of the theorem. -/
  ε : ℝ
  /-- The tolerance is positive, so that the Lyapunov threshold `τ₀ = ε₀/2` is positive. -/
  hε : 0 < ε
  /-- The paper's ledger condition (0.1), `b∞ + g ≤ ε/6` (equivalently `ρ ≤ ε₀/4`), together with
  the sign `2 (b∞ + g) ≤ ε`. -/
  hρ : 2 * (binf + noise) ≤ ε ∧ binf + noise ≤ ε / 6
  /-- The band condition `R' ≤ ε₀/2`. -/
  hband : R ≤ (ε - 2 * (binf + noise)) / 2

namespace ProbTriggerSetup

variable {m : ℕ}

/-- `ρ := b∞ + g`: the total per-coordinate corruption of one reported coordinate. -/
def rho (h : ProbTriggerSetup m) : ℝ := h.binf + h.noise

/-- The shrunk target `ε₀ := ε - 2ρ`. -/
def eps0 (h : ProbTriggerSetup m) : ℝ := h.ε - 2 * h.rho

/-- The Lyapunov threshold `τ₀ := ε₀/2`, which is also the paper's band `R' = ε₀/2`. -/
def tau0 (h : ProbTriggerSetup m) : ℝ := h.eps0 / 2

/-- The certificate threshold `θ := ε - ρ`. -/
def theta (h : ProbTriggerSetup m) : ℝ := h.ε - h.rho

/-- `K(ε₀)`: the count of Theorem 69.1 read at `τ = τ₀`, the number of sweep heads the certificate
rule visits. It is the same expression as in `CertificateTrigger.trigger_within`. -/
def Kbound (h : ProbTriggerSetup m) : ℕ :=
  Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
    Real.log (2 * h.Λe * h.V (h.x 0) / h.tau0 ^ 2)) + 1

/-- **The interface to `CertificateTrigger`**: given the report and the global estimation event
`∀ k j, |est (x k) j - f (x k) j| ≤ b∞ + g` — i.e. exactly the field `est_le` — construct the
`TriggerSetup` of `CertificateTrigger`, whose `theorem_70_1` then applies verbatim. -/
def toTrigger (h : ProbTriggerSetup m) (est : (Fin m → ℝ) → Fin m → ℝ)
    (hle : ∀ k j, |est (h.x k) j - h.f (h.x k) j| ≤ h.binf + h.noise) : TriggerSetup m where
  toSweepTrace := h.toSweepTrace
  est := est
  est_le := hle
  ε := h.ε
  hε := h.hε
  hρ := h.hρ
  hband := h.hband

/-- **Theorem 69.1 at `τ = τ₀`**: some sweep head within `Kbound` has `R'`-excess below `τ₀`. This
is `SweepTrace.theorem_69_1` at `τ₀`, with the ledger hypotheses supplied by `hε` and `hρ` and the
band condition by `hband`. -/
theorem trigger_within (h : ProbTriggerSetup m) :
    ∃ k ≤ h.Kbound, h.excess (h.x k) < h.tau0 := by
  have hτ : 0 < h.tau0 := by
    simp only [rho, eps0, tau0]
    linarith [h.hε, h.hρ.2]
  have hβ : 2 * (h.binf + h.noise) ≤ h.tau0 := by
    simp only [rho, eps0, tau0]
    linarith [h.hρ.2]
  have hRt : h.R ≤ h.tau0 := by
    simpa only [tau0, eps0, rho] using h.hband
  exact h.toSweepTrace.theorem_69_1 hτ hβ hRt

/-- **Theorem 70.1 from accuracy on the finite head set**: if the report is `ρ`-accurate at every
head the rule visits (`∀ k ≤ Kbound`, every coordinate), then some head within `Kbound` passes the
certificate (`CertAt est (x k) θ`) and is `ε`-good (`∀ j, |f (x k) j| ≤ ε`).

This is the form in which the probability face is consumed: the union bound delivers accuracy on
the finite set of heads only, and the proof of Theorem 70.1 only ever uses the accuracy at the one
head it produces. -/
theorem certificate_conclusion_on_event (h : ProbTriggerSetup m)
    (est : (Fin m → ℝ) → Fin m → ℝ)
    (hacc : ∀ k, k ≤ h.Kbound → ∀ j, |est (h.x k) j - h.f (h.x k) j| ≤ h.rho) :
    ∃ k ≤ h.Kbound, CertAt est (h.x k) h.theta ∧ ∀ j, |h.f (h.x k) j| ≤ h.ε := by
  obtain ⟨k, hk, hex⟩ := h.trigger_within
  have hrho : 0 ≤ h.rho := by
    simp only [rho]
    linarith [h.hb, h.hnoise]
  have hband : h.R + h.tau0 ≤ h.ε - 2 * h.rho := by
    have := h.hband
    simp only [tau0, eps0, rho] at this ⊢
    linarith
  have hres : ∀ j, |h.f (h.x k) j| < h.ε - 2 * h.rho := by
    intro j
    have h1 := h.toSweepTrace.residual_le_of_excess_lt (h.x k) hex j
    linarith
  refine ⟨k, hk, ?_, ?_⟩
  · intro j
    have hacc' := hacc k hk j
    have h3 := hres j
    have htri : |est (h.x k) j| ≤ |h.f (h.x k) j| + |est (h.x k) j - h.f (h.x k) j| := by
      have habs := abs_add_le (est (h.x k) j - h.f (h.x k) j) (h.f (h.x k) j)
      have hsum : est (h.x k) j - h.f (h.x k) j + h.f (h.x k) j = est (h.x k) j := by ring
      rw [hsum] at habs
      linarith
    simp only [theta, rho] at hacc' h3 ⊢
    linarith
  · intro j
    have h1 := hres j
    have h2 : h.ε - 2 * h.rho ≤ h.ε := by linarith
    linarith

/-- **Theorem 70.1 on the global estimation event.** If the report is `ρ`-accurate at *every* sweep
head — the field `est_le` of `TriggerSetup` — then `toTrigger` builds the structure and
`CertificateTrigger.theorem_70_1` applies verbatim: some head within `K(ε₀)` passes the certificate
and is `ε`-good.

This is the round-74 statement with the estimation field supplied by the event rather than assumed
of the data; the probability that the event holds is the object of `certificate_reliable`. -/
theorem theorem_70_1_of_event (h : ProbTriggerSetup m) (est : (Fin m → ℝ) → Fin m → ℝ)
    (hle : ∀ k j, |est (h.x k) j - h.f (h.x k) j| ≤ h.binf + h.noise) :
    ∃ k ≤ h.Kbound, CertAt est (h.x k) h.theta ∧ ∀ j, |h.f (h.x k) j| ≤ h.ε :=
  (h.toTrigger est hle).theorem_70_1

end ProbTriggerSetup

/-! ### The probability of the joint event -/

/-- The joint bad event is measurable when the report is. -/
theorem measurableSet_bad_event {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {base : ProbTriggerSetup m} {P : ProbSetup} {est : Ω → (Fin m → ℝ) → Fin m → ℝ}
    (hmeas : ∀ k j, Measurable (fun ω => est ω (base.x k) j)) :
    MeasurableSet (bad_event base.x est base.f P.g base.Kbound) := by
  apply Finset.measurableSet_biUnion
  intro p _
  have hu : Measurable (fun ω => est ω (base.x p.1) p.2 - base.f (base.x p.1) p.2) :=
    (hmeas p.1 p.2).sub_const _
  have hset : bad_point base.x est base.f P.g p.1 p.2
      = {ω | P.g < est ω (base.x p.1) p.2 - base.f (base.x p.1) p.2}
        ∪ {ω | P.g < -(est ω (base.x p.1) p.2 - base.f (base.x p.1) p.2)} := by
    ext ω
    simp only [bad_point, Set.mem_ofPred_eq, Set.mem_union, lt_abs]
  rw [hset]
  exact (measurableSet_lt measurable_const hu).union
    (measurableSet_lt measurable_const hu.neg)

/-- **The joint bad event has probability at most `δ`.** This is the union bound over the
`(K(ε₀) + 1) · m` query points with the per-point budget `P.tail = 2 exp(-n_s g²/2)`, followed by
`ns_choice`. -/
theorem union_bound_joint {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ}
    (base : ProbTriggerSetup m) (P : ProbSetup) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (hHoeff : ∀ k, k ≤ base.Kbound → ∀ j,
      μ.real (bad_point base.x est base.f P.g k j) ≤ P.tail)
    (hNq : (base.Kbound + 1) * m ≤ P.N) :
    μ.real (bad_event base.x est base.f P.g base.Kbound) ≤ P.δ := by
  change μ.real (⋃ p ∈ (Finset.range (base.Kbound + 1)) ×ˢ (Finset.univ : Finset (Fin m)),
      bad_point base.x est base.f P.g p.1 p.2) ≤ P.δ
  have h1 : μ.real (⋃ p ∈ (Finset.range (base.Kbound + 1)) ×ˢ (Finset.univ : Finset (Fin m)),
        bad_point base.x est base.f P.g p.1 p.2) ≤
      (((base.Kbound + 1) * m : ℕ) : ℝ) * P.tail := by
    calc μ.real (⋃ p ∈ (Finset.range (base.Kbound + 1)) ×ˢ (Finset.univ : Finset (Fin m)),
            bad_point base.x est base.f P.g p.1 p.2)
        ≤ ∑ p ∈ (Finset.range (base.Kbound + 1)) ×ˢ (Finset.univ : Finset (Fin m)),
            μ.real (bad_point base.x est base.f P.g p.1 p.2) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ (Finset.range (base.Kbound + 1)) ×ˢ (Finset.univ : Finset (Fin m)), P.tail :=
          Finset.sum_le_sum fun p hp => by
            rw [Finset.mem_product] at hp
            exact hHoeff p.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp.1)) p.2
      _ = (((base.Kbound + 1) * m : ℕ) : ℝ) * P.tail := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range,
            Finset.card_univ, Fintype.card_fin]
  have h3 : (((base.Kbound + 1) * m : ℕ) : ℝ) * P.tail ≤ (P.N : ℝ) * P.tail := by
    have hcast : (((base.Kbound + 1) * m : ℕ) : ℝ) ≤ (P.N : ℝ) := by exact_mod_cast hNq
    exact mul_le_mul_of_nonneg_right hcast P.tail_pos.le
  have h4 : (P.N : ℝ) * P.tail ≤ P.δ := ns_choice P
  linarith

/-- **The certificate is reliable with probability at least `1 - δ`.** If each of the
`N = (K(ε₀) + 1) · m` query points has a report within `g` of the truth except with probability at
most `2 exp(-n_s g²/2)`, and the accuracy `g` is the certificate's corruption `ρ = b∞ + g`, then

* the joint estimation event has probability at least `1 - δ`, and
* **on that event Theorem 70.1 holds**: some sweep head within `K(ε₀)` passes the certificate
  `Cert (x k) θ` and is `ε`-good.

The per-point bound `hHoeff` is the only stochastic input; for a mean of independent `[-1, 1]`
samples it is `hoeffding_sum_tail`, and the sample size `n_s = ⌈(2/g²) log(2N/δ)⌉` is the
`ProbSetup.ns` chosen here (`ns_choice` shows the union-bound budget is at most `δ`). -/
theorem certificate_reliable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} (base : ProbTriggerSetup m) (P : ProbSetup)
    (hgr : P.g = base.rho) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (hmeas : ∀ k j, Measurable (fun ω => est ω (base.x k) j))
    (hHoeff : ∀ k, k ≤ base.Kbound → ∀ j,
      μ.real (bad_point base.x est base.f P.g k j) ≤ P.tail)
    (hNq : (base.Kbound + 1) * m ≤ P.N) :
    1 - P.δ ≤ μ.real (joint_event base.x est base.f P.g base.Kbound) ∧
      ∀ ω ∈ joint_event base.x est base.f P.g base.Kbound,
        ∃ k ≤ base.Kbound, CertAt (est ω) (base.x k) base.theta ∧
          ∀ j, |base.f (base.x k) j| ≤ base.ε := by
  have hbad : μ.real (bad_event base.x est base.f P.g base.Kbound) ≤ P.δ :=
    union_bound_joint μ base P est hHoeff hNq
  have hmeas_bad : MeasurableSet (bad_event base.x est base.f P.g base.Kbound) :=
    measurableSet_bad_event (base := base) (P := P) (est := est) hmeas
  have hprob : 1 - P.δ ≤ μ.real (joint_event base.x est base.f P.g base.Kbound) := by
    change 1 - P.δ ≤ μ.real ((bad_event base.x est base.f P.g base.Kbound)ᶜ)
    rw [probReal_compl_eq_one_sub hmeas_bad]
    linarith
  refine ⟨hprob, ?_⟩
  intro ω hω
  have hacc : ∀ k, k ≤ base.Kbound → ∀ j, |est ω (base.x k) j - base.f (base.x k) j| ≤ base.rho := by
    intro k hk j
    have hmem : (k, j) ∈ (Finset.range (base.Kbound + 1)) ×ˢ (Finset.univ : Finset (Fin m)) := by
      rw [Finset.mem_product]
      exact ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), Finset.mem_univ j⟩
    have hpoint : ω ∉ bad_point base.x est base.f P.g k j := fun hc =>
      hω (Set.mem_iUnion₂.2 ⟨(k, j), hmem, hc⟩)
    simpa only [bad_point, Set.mem_ofPred_eq, not_lt, hgr] using hpoint
  exact base.certificate_conclusion_on_event (est ω) hacc

end QuantumMachineLearning.QuantumBoltzmannTraining
