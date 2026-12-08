import QuantumMachineLearning.QuantumBoltzmannTraining.CertificateProbability

/-! Strict consumer for the probability face of the certificate
(the research draft, round 81): every declaration of
`CertificateProbability`, plus the literal structure/definition bodies.

* `ProbSetup` — the sample-size data `N` (query points), `g` (accuracy), `δ` (failure
  probability), the positivity/range assumptions `hN`, `hg`, `hδ`, `hδ1`, with
  `ns = ⌈(2/g²) log(2N/δ)⌉` (`ProbSetup.ns`), the per-point tail `tail = 2 exp(-ns g²/2)`
  (`ProbSetup.tail`) and `tail_pos`.
* `hoeffding_tail` — the real-arithmetic step: `n ≥ (2/g²) log(2/δ')` gives
  `2 exp(-n g²/2) ≤ δ'`.
* `ns_choice` — the ceiling choice gives `N · 2 exp(-n_s g²/2) ≤ δ`.
* `union_bound` — the finite union bound `μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p i` for budgets `p`.
* `hoeffding_sum_tail` — the single-point Hoeffding bound of `ShadowConcentration` in the
  sample-size form (`a = -1`, `b = 1`, `ε = n g`).
* `bad_point`, `bad_event`, `joint_event` — the per-point bad event, the finite joint bad event
  (`(K + 1) · m` query points) and its complement, and `mem_joint_event_iff`.
* `CertAt` — the certificate predicate `Cert y θ ↔ ∀ j, |est y j| ≤ θ` for an arbitrary report.
* `ProbTriggerSetup` — `SweepTrace` plus the Theorem 70.1 ledger `ε`, `hε`, `hρ`, `hband`, with
  `rho`, `eps0`, `tau0`, `theta`, the count `Kbound` and the interface `toTrigger`.
* `trigger_within` — Theorem 69.1 at `τ₀` within `Kbound` heads.
* `certificate_conclusion_on_event` — Theorem 70.1 from accuracy on the finite head set only.
* `theorem_70_1_of_event` — the same from the global estimation event (the literal `est_le`).
* `measurableSet_bad_event` — the joint bad event is measurable.
* `union_bound_joint` — `μ.real (bad_event) ≤ δ`.
* `certificate_reliable` — probability at least `1 - δ` of the joint event, and Theorem 70.1 on it.

Each `example` restates the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.CertificateProbabilityRegression

open MeasureTheory ProbabilityTheory
open QuantumMachineLearning.QuantumBoltzmannTraining

noncomputable section

/-! ### `ProbSetup` and the sample-size arithmetic -/

example (N : ℕ) (g δ : ℝ) (hN : 0 < N) (hg : 0 < g) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ProbSetup :=
  { N, g, δ, hN, hg, hδ, hδ1 }

example (P : ProbSetup) :
    P.ns = Nat.ceil ((2 / P.g ^ 2) * Real.log (2 * (P.N : ℝ) / P.δ)) := rfl

example (P : ProbSetup) : P.tail = 2 * Real.exp (-(P.ns : ℝ) * P.g ^ 2 / 2) := rfl

example (P : ProbSetup) : 0 < P.tail := P.tail_pos

example {n : ℕ} {g δ' : ℝ} (hg : 0 < g) (hδ' : 0 < δ')
    (hn : (2 / g ^ 2) * Real.log (2 / δ') ≤ (n : ℝ)) :
    2 * Real.exp (-(n : ℝ) * g ^ 2 / 2) ≤ δ' :=
  hoeffding_tail hg hδ' hn

example (P : ProbSetup) : (P.N : ℝ) * P.tail ≤ P.δ := ns_choice P

example {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (s : Finset ι) (E : ι → Set Ω)
    {p : ι → ℝ} (h : ∀ i ∈ s, μ.real (E i) ≤ p i) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, p i :=
  union_bound μ s E h

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, X i ω ∈ Set.Icc (-1 : ℝ) 1) {n : ℕ} (hn : 0 < n) {g : ℝ} (hg : 0 < g) :
    μ.real {ω | (n : ℝ) * g ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} ≤
      2 * Real.exp (-(n : ℝ) * g ^ 2 / 2) :=
  hoeffding_sum_tail μ h_indep hm hb hn hg

/-! ### The joint event -/

example {Ω : Type*} {m : ℕ} (x : ℕ → Fin m → ℝ) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (g : ℝ) (k : ℕ) (j : Fin m) :
    bad_point x est f g k j = {ω | g < |est ω (x k) j - f (x k) j|} := rfl

example {Ω : Type*} {m : ℕ} (x : ℕ → Fin m → ℝ) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (g : ℝ) (K : ℕ) :
    bad_event x est f g K =
      ⋃ p ∈ (Finset.range (K + 1)) ×ˢ (Finset.univ : Finset (Fin m)),
        bad_point x est f g p.1 p.2 := rfl

example {Ω : Type*} {m : ℕ} (x : ℕ → Fin m → ℝ) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (g : ℝ) (K : ℕ) :
    joint_event x est f g K = (bad_event x est f g K)ᶜ := rfl

example {Ω : Type*} {m : ℕ} {x : ℕ → Fin m → ℝ}
    {est : Ω → (Fin m → ℝ) → Fin m → ℝ} {f : (Fin m → ℝ) → Fin m → ℝ} {g : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ joint_event x est f g K ↔ ∀ k ≤ K, ∀ j, |est ω (x k) j - f (x k) j| ≤ g :=
  mem_joint_event_iff

/-! ### The deterministic data without the estimation field -/

example {m : ℕ} (est : (Fin m → ℝ) → Fin m → ℝ) (y : Fin m → ℝ) (θ : ℝ) :
    CertAt est y θ ↔ ∀ j, |est y j| ≤ θ := Iff.rfl

example {m : ℕ} (h : TriggerSetup m) : ProbTriggerSetup m :=
  { toSweepTrace := h.toSweepTrace, ε := h.ε, hε := h.hε, hρ := h.hρ, hband := h.hband }

example {m : ℕ} (h : ProbTriggerSetup m) : h.rho = h.binf + h.noise := rfl

example {m : ℕ} (h : ProbTriggerSetup m) : h.eps0 = h.ε - 2 * h.rho := rfl

example {m : ℕ} (h : ProbTriggerSetup m) : h.tau0 = h.eps0 / 2 := rfl

example {m : ℕ} (h : ProbTriggerSetup m) : h.theta = h.ε - h.rho := rfl

example {m : ℕ} (h : ProbTriggerSetup m) :
    h.Kbound = Nat.ceil ((8 * (m : ℝ) * (2 * (m : ℝ) * h.Λ) * (1 + h.Λ_off / h.Λ) ^ 2 / h.lam) *
      Real.log (2 * h.Λe * h.V (h.x 0) / h.tau0 ^ 2)) + 1 := rfl

example {m : ℕ} (h : ProbTriggerSetup m) (est : (Fin m → ℝ) → Fin m → ℝ)
    (hle : ∀ k j, |est (h.x k) j - h.f (h.x k) j| ≤ h.binf + h.noise) :
    TriggerSetup m :=
  h.toTrigger est hle

example {m : ℕ} (h : ProbTriggerSetup m) :
    ∃ k ≤ h.Kbound, h.excess (h.x k) < h.tau0 :=
  h.trigger_within

example {m : ℕ} (h : ProbTriggerSetup m) (est : (Fin m → ℝ) → Fin m → ℝ)
    (hacc : ∀ k, k ≤ h.Kbound → ∀ j, |est (h.x k) j - h.f (h.x k) j| ≤ h.rho) :
    ∃ k ≤ h.Kbound, CertAt est (h.x k) h.theta ∧ ∀ j, |h.f (h.x k) j| ≤ h.ε :=
  h.certificate_conclusion_on_event est hacc

example {m : ℕ} (h : ProbTriggerSetup m) (est : (Fin m → ℝ) → Fin m → ℝ)
    (hle : ∀ k j, |est (h.x k) j - h.f (h.x k) j| ≤ h.binf + h.noise) :
    ∃ k ≤ h.Kbound, CertAt est (h.x k) h.theta ∧ ∀ j, |h.f (h.x k) j| ≤ h.ε :=
  h.theorem_70_1_of_event est hle

/-! ### The probability of the joint event -/

example {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} {base : ProbTriggerSetup m} {P : ProbSetup}
    {est : Ω → (Fin m → ℝ) → Fin m → ℝ}
    (hmeas : ∀ k j, Measurable (fun ω => est ω (base.x k) j)) :
    MeasurableSet (bad_event base.x est base.f P.g base.Kbound) :=
  measurableSet_bad_event (base := base) (P := P) (est := est) hmeas

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m : ℕ} (base : ProbTriggerSetup m)
    (P : ProbSetup) (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (hHoeff : ∀ k, k ≤ base.Kbound → ∀ j,
      μ.real (bad_point base.x est base.f P.g k j) ≤ P.tail)
    (hNq : (base.Kbound + 1) * m ≤ P.N) :
    μ.real (bad_event base.x est base.f P.g base.Kbound) ≤ P.δ :=
  union_bound_joint μ base P est hHoeff hNq

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ}
    (base : ProbTriggerSetup m) (P : ProbSetup) (hgr : P.g = base.rho)
    (est : Ω → (Fin m → ℝ) → Fin m → ℝ)
    (hmeas : ∀ k j, Measurable (fun ω => est ω (base.x k) j))
    (hHoeff : ∀ k, k ≤ base.Kbound → ∀ j,
      μ.real (bad_point base.x est base.f P.g k j) ≤ P.tail)
    (hNq : (base.Kbound + 1) * m ≤ P.N) :
    1 - P.δ ≤ μ.real (joint_event base.x est base.f P.g base.Kbound) ∧
      ∀ ω ∈ joint_event base.x est base.f P.g base.Kbound,
        ∃ k ≤ base.Kbound, CertAt (est ω) (base.x k) base.theta ∧
          ∀ j, |base.f (base.x k) j| ≤ base.ε :=
  certificate_reliable μ base P hgr est hmeas hHoeff hNq

end

end QuantumMachineLearningTests.QuantumBoltzmannTraining.CertificateProbabilityRegression
