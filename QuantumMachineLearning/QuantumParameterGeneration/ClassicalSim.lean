module

public import QuantumMachineLearning.QuantumParameterGeneration.PipelineCost
public import Mathlib.Data.Real.Archimedean
/-! Round 3, G11 first slice: classical simulation at the uniform law.

The G11 contract asks either for a classical simulator preserving the
final output/task accuracy with explicit time, space, description and
data costs, or for a difficulty bound under explicit assumptions. For
the *declared* uniform-law model this module delivers the simulator
side, and records the honest no-advantage conclusion it forces:

* `recordProb_eq_card_toFinset`: reusable counting bridge — the record
  law of any event is its cardinality over `M ^ T`.
* `simProb` / `drawBits`: the classical simulator — `simProb` is
  defined analytically (counting), and `drawBits M = ⌈log₂ M⌉` bits
  make `M` outcomes *indexable* (`M ≤ 2 ^ drawBits M` by
  `le_two_pow_drawBits`). Exact fixed-budget uniform sampling from
  fair bits additionally requires `M ∣ 2 ^ drawBits M` (e.g. `M` a
  power of two, where the index bijection is uniform). For `M >= 2`,
  rejection sampling draws each entry in expectation `< 2 * drawBits M`
  bits; for `M = 1` the unique outcome needs zero random bits. These
  sampling facts are analytic observations, not a formalized sampler or
  expected-cost theorem in this counting API. The estimator distribution
  compared below is the *same* empirical one.
* `simProb_eq_recordProb`: the simulator realizes the record law on
  every event.
* `classical_sim_failure_le`: Theorem A's failure bound transfers
  verbatim to the classical simulator.

Consequently, at the uniform law the declared pipeline's estimation
component offers **no distributional advantage**: the quantum pipeline
still pays the `pipeline_cost_contract` budget (shots + mapper
evaluations + writes), while the classical simulator realizes the
same record law exactly (`simProb_eq_recordProb`) by counting — plus,
if sampling rather than analytic return is desired and `M >= 2`, `T`
uniform draws at `< 2 * ⌈log₂ M⌉` expected bits each by rejection sampling
(exactly `⌈log₂ M⌉` per draw when `M` is a power of two). For `M = 1`,
the unique record needs zero random bits. No executable random-bit sampler
or expected-cost implementation is formalized by the declarations below.
Any claimed advantage must therefore come from structured (non-uniform)
laws or other pipeline stages, which are outside the declared model and
remain open. No difficulty claim (the second G11 arm) is made here.

Round 3 continuation, N3 — the on-demand / partial-query accounting
(G11 deployment-mode distinction): training-time quantum use,
deployment-time full materialization, and on-demand coordinate reads
are different resource profiles, and the accounting must separate them:

* `prob_coord_gt_le`: per-coordinate Chebyshev — a single coordinate's
  failure probability is `(M-1)/(M²Tε²)`, an `M`-factor tighter than
  the ℓ₁ Markov scale (the single-coordinate second moment is
  `Moments.exp_sq_dev_eq`).
* `recordProb_query_le`: union bound over a query set `Q`.
* `on_demand_budget_sufficient`: `T ≥ Q.card·(M-1)/(M²ε²δ)` shots
  answer every queried coordinate within `ε` at failure `δ`.
* `on_demand_sim_failure_le`: the same for the classical simulator.
* `on_demand_vs_materialize`: **the accounting separation** — a
  consumer reading `q ≤ M` coordinates to per-coordinate tolerance at
  failure `δ ≤ 1` is served on-demand with total cost never exceeding
  the full-materialization contract total `(M-1)/(ε²δ²) + 2M`; the
  `M`-coordinate write/cache layer buys only the (stronger) ℓ₁
  aggregate over all `M` coordinates, which a `q < M` consumer never
  reads.

Honest scope: uniform law only; per-coordinate (ℓ∞ over `Q`) and
aggregate (ℓ₁ over all `M`) guarantees are different promises compared
here only through their sufficient budgets; single-round accounting
(no amortization over repeated query rounds); no difficulty claim. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section ClassicalSim

variable {M T : ℕ}

/-- Counting bridge for the record law on finset-coercion events. -/
theorem recordProb_eq_card_finset [NeZero M]
    (S : Finset (Fin T → Fin M)) :
    recordProb M T (↑S : Set (Fin T → Fin M))
      = ((S.card : ℕ) : ℝ) / (M : ℝ) ^ T := by
  letI : MeasurableSpace (Fin T → Fin M) := ⊤
  unfold recordProb
  have h1 :
      (PMF.uniformOfFintype' (Fin T → Fin M)).toMeasure (↑S : Set (Fin T → Fin M)) =
        Fintype.card (↑S : Set (Fin T → Fin M)) / Fintype.card (Fin T → Fin M) := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure,
      PMF.toOuterMeasure_uniformOfFintype'_apply]
  rw [h1]
  simp only [Finset.coe_sort_coe, Fintype.card_coe]
  rw [ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_recordSpace, Nat.cast_pow]

/-- Counting bridge for the record law: any event's probability is its
cardinality over `M ^ T`. -/
theorem recordProb_eq_card_toFinset [NeZero M]
    (E : Set (Fin T → Fin M)) [DecidablePred (· ∈ E)] :
    recordProb M T E = ((E.toFinset.card : ℕ) : ℝ) / (M : ℝ) ^ T := by
  have hE : (↑(E.toFinset) : Set (Fin T → Fin M)) = E := by
    ext f
    simp
  have h1 : recordProb M T E
      = recordProb M T (↑(E.toFinset) : Set (Fin T → Fin M)) := by
    rw [hE]
  rw [h1, recordProb_eq_card_finset E.toFinset]

/-- The classical simulator's law on record events: draw each entry
uniformly, run the same estimator. -/
noncomputable def simProb [_neZeroM : NeZero M]
    (E : Set (Fin T → Fin M)) [DecidablePred (· ∈ E)] : ℝ :=
  ((E.toFinset.card : ℕ) : ℝ) / (M : ℝ) ^ T

/-- Bits sufficient to *index* `M` outcomes (`M ≤ 2 ^ drawBits M` by
`le_two_pow_drawBits`); exact fixed-budget uniform sampling from fair
bits additionally requires `M ∣ 2 ^ drawBits M` (power-of-two `M`),
for `M >= 2` rejection sampling has `< 2 * drawBits M` expected bits per
draw, while `M = 1` needs zero bits. This declaration and its consumer
below only certify index capacity, not a sampler or its expected cost. -/
noncomputable def drawBits (M : ℕ) : ℕ := Nat.ceil (Real.log M / Real.log 2)

/-- `M` outcomes are indexable within `2 ^ drawBits M` values. -/
theorem le_two_pow_drawBits {M : ℕ} (_hM : 1 ≤ M) : M ≤ 2 ^ drawBits M := by
  by_contra hcon
  have hlt : 2 ^ drawBits M < M := by omega
  have hlt' : (((2 : ℕ) ^ drawBits M : ℕ) : ℝ) < ((M : ℕ) : ℝ) := by
    exact_mod_cast hlt
  have h1 : Real.log (((2 : ℕ) ^ drawBits M : ℕ) : ℝ) < Real.log ((M : ℕ) : ℝ) :=
    Real.log_lt_log (by positivity) hlt'
  push_cast at h1
  rw [Real.log_pow] at h1
  have h2 : ((drawBits M : ℕ) : ℝ) < Real.log M / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    linarith
  have h3 : drawBits M < Nat.ceil (Real.log M / Real.log 2) := (Nat.lt_ceil).mpr h2
  unfold drawBits at h3
  exact Nat.lt_irrefl _ h3

/-- The classical simulator realizes the record law on every event. -/
theorem simProb_eq_recordProb [NeZero M]
    (E : Set (Fin T → Fin M)) [DecidablePred (· ∈ E)] :
    simProb E = recordProb M T E := (recordProb_eq_card_toFinset E).symm

/-- Theorem A's failure bound transfers verbatim to the classical
simulator: with `T * drawBits M` random bits and counting, the ℓ₁
failure probability at threshold `ε` is at most `√((M-1)/T) / ε`. -/
theorem classical_sim_failure_le [NeZero M] [NeZero T] {ε : ℝ} (hε : 0 < ε) :
    simProb {f | ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) / ε := by
  rw [simProb_eq_recordProb]
  exact prob_l1_gt_le M T hε

end ClassicalSim

section OnDemand

variable {M T : ℕ}

/-- Probability of the record law is monotone in the event. -/
theorem recordProb_mono [NeZero M] {A B : Set (Fin T → Fin M)}
    (hAB : A ⊆ B) : recordProb M T A ≤ recordProb M T B := by
  classical
  rw [recordProb_eq_card_toFinset, recordProb_eq_card_toFinset]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Finset.card_le_card (Set.toFinset_mono hAB)) (by positivity)

/-- Per-coordinate Chebyshev: the single-coordinate failure probability
is at most `(M-1)/(M²Tε²)` — an `M`-factor tighter than the ℓ₁ Markov
scale, and the base of the query-graded budget. -/
theorem prob_coord_gt_le [NeZero M] [NeZero T] {ε : ℝ} (hε : 0 < ε)
    (i : Fin M) :
    recordProb M T {f | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ) * ε ^ 2) := by
  classical
  have hsub : {f : Fin T → Fin M | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ⊆ {f : Fin T → Fin M | ε ^ 2
          < (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2} := by
    intro f hf
    simp only [Set.mem_setOf_eq] at hf ⊢
    have h' : |ε| < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := by
      rw [abs_of_pos hε]
      exact hf
    exact sq_lt_sq.mpr h'
  calc recordProb M T {f | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ recordProb M T {f | ε ^ 2
          < (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2} :=
        recordProb_mono hsub
    _ ≤ expRecord M T (fun f =>
          (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) / ε ^ 2 :=
        recordProb_le_of_exp M T (fun f => sq_nonneg _) (by positivity)
    _ = (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) / ε ^ 2 :=
        by rw [exp_sq_dev_eq M T i]
    _ = ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ) * ε ^ 2) := by ring

/-- Union bound over a coordinate query set: the failure probability of
answering every queried coordinate within `ε` is at most
`Q.card * (M-1)/(M²Tε²)`. -/
theorem recordProb_query_le [NeZero M] [NeZero T] {ε : ℝ} (hε : 0 < ε)
    (Q : Finset (Fin M)) :
    recordProb M T {f | ∃ i ∈ Q, ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ ((Q.card : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ)
        / ((M : ℝ) ^ 2 * (T : ℝ) * ε ^ 2)) := by
  classical
  rw [recordProb_eq_card_toFinset,
    div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))) T)]
  have hsub : {f : Fin T → Fin M | ∃ i ∈ Q, ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}.toFinset
      ≤ Finset.biUnion Q fun i => {f : Fin T → Fin M | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}.toFinset := by
    intro f hf
    simp only [Set.mem_toFinset, Finset.mem_biUnion, Set.mem_setOf_eq] at hf ⊢
    exact hf
  have hcb := Finset.card_biUnion_le (s := Q)
    (t := fun i => {f : Fin T → Fin M | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}.toFinset)
  have h1 : ∀ i ∈ Q,
      ((({f : Fin T → Fin M | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}.toFinset).card : ℕ) : ℝ)
        ≤ (M : ℝ) ^ T * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ) * ε ^ 2)) := by
    intro i _
    have hp := prob_coord_gt_le (M := M) (T := T) hε i
    rw [recordProb_eq_card_toFinset,
      div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))) T)] at hp
    exact hp.trans_eq (by ring)
  calc ((({f : Fin T → Fin M | ∃ i ∈ Q, ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}.toFinset).card : ℕ) : ℝ)
      ≤ ((∑ i ∈ Q, ({f : Fin T → Fin M | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}.toFinset).card : ℕ) : ℝ) :=
        by exact_mod_cast (Finset.card_le_card hsub).trans hcb
    _ = ∑ i ∈ Q, ((({f : Fin T → Fin M | ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}.toFinset).card : ℕ) : ℝ) := by
        push_cast
        rfl
    _ ≤ ∑ i ∈ Q, (M : ℝ) ^ T * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ) * ε ^ 2)) :=
        Finset.sum_le_sum fun i hi => h1 i hi
    _ = (((Q.card : ℕ) : ℝ)
          * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ) * ε ^ 2))) * (M : ℝ) ^ T := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Query-graded budget: `T ≥ Q.card·(M-1)/(M²ε²δ)` shots answer every
coordinate in `Q` within `ε` at failure probability `δ` (union
Chebyshev) — the on-demand deployment profile needs no `M`-coordinate
materialization. -/
theorem on_demand_budget_sufficient [NeZero M] [NeZero T] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (Q : Finset (Fin M))
    (hT : ((Q.card : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * ε ^ 2 * δ)
      ≤ (T : ℝ)) :
    recordProb M T {f | ∃ i ∈ Q, ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ δ := by
  refine (recordProb_query_le hε Q).trans ?_
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hTpos : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
  have hε2 : (0 : ℝ) < ε ^ 2 := by nlinarith [hε]
  have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by nlinarith [hM]
  have hd1 : (0 : ℝ) < (M : ℝ) ^ 2 * (T : ℝ) * ε ^ 2 :=
    mul_pos (mul_pos hM2 hTpos) hε2
  have hd2 : (0 : ℝ) < (M : ℝ) ^ 2 * ε ^ 2 * δ :=
    mul_pos (mul_pos hM2 hε2) hδ
  rw [← mul_div_assoc, div_le_iff₀ hd1]
  rw [div_le_iff₀ hd2] at hT
  nlinarith [hT]

/-- The query-graded budget transfers verbatim to the classical
simulator. -/
theorem on_demand_sim_failure_le [NeZero M] [NeZero T] {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (Q : Finset (Fin M))
    (hT : ((Q.card : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * ε ^ 2 * δ)
      ≤ (T : ℝ)) :
    simProb {f | ∃ i ∈ Q, ε < |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ δ := by
  classical
  rw [simProb_eq_recordProb]
  exact on_demand_budget_sufficient hε hδ Q hT

/-- **On-demand vs full materialization (G11 accounting separation).**
A consumer reading `q = Q.card ≤ M` coordinates to per-coordinate
tolerance `ε` at failure `δ ≤ 1` is served on-demand with total cost
`q·(M-1)/(M²ε²δ) + q` (shots + answer evaluations; no `M`-coordinate
write/cache layer), which never exceeds the full-materialization
contract total `(M-1)/(ε²δ²) + 2M`. The materialization route
additionally delivers the stronger ℓ₁ aggregate over all `M`
coordinates, which a `q < M` consumer does not read. -/
theorem on_demand_vs_materialize {M : ℕ} [NeZero M] {q : ℕ} (hq : q ≤ M)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ((q : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * ε ^ 2 * δ) + ((q : ℕ) : ℝ)
      ≤ ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) + 2 * (M : ℝ) := by
  have hpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hq' : ((q : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hq
  have hM1 : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℕ) ≤ M - 1)
  have hqnn : (0 : ℝ) ≤ ((q : ℕ) : ℝ) := by positivity
  have h1M : (1 : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have hqδ : ((q : ℕ) : ℝ) * δ ≤ (M : ℝ) * (M : ℝ) := by
    calc ((q : ℕ) : ℝ) * δ ≤ ((q : ℕ) : ℝ) := by
          have h1d : (0 : ℝ) ≤ 1 - δ := by linarith
          have hq1d : (0 : ℝ) ≤ ((q : ℕ) : ℝ) * (1 - δ) := mul_nonneg hqnn h1d
          have hexp : ((q : ℕ) : ℝ) * (1 - δ)
              = ((q : ℕ) : ℝ) - ((q : ℕ) : ℝ) * δ := by ring
          linarith
    _ ≤ (M : ℝ) := hq'
    _ ≤ (M : ℝ) * (M : ℝ) := by nlinarith [h1M, hpos]
  have hmain : ((q : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * ε ^ 2 * δ)
      ≤ ((M - 1 : ℕ) : ℝ) / (ε ^ 2 * δ ^ 2) := by
    have hε2 : (0 : ℝ) < ε ^ 2 := by nlinarith [hε]
    have hδ2 : (0 : ℝ) < δ ^ 2 := by nlinarith [hδ]
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by nlinarith [hpos]
    have hdA : (0 : ℝ) < (M : ℝ) ^ 2 * ε ^ 2 * δ :=
      mul_pos (mul_pos hM2 hε2) hδ
    have hdB : (0 : ℝ) < ε ^ 2 * δ ^ 2 := mul_pos hε2 hδ2
    rw [div_le_div_iff₀ hdA hdB]
    have h1 : ((q : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * δ
        ≤ (M : ℝ) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
      have hr := mul_le_mul_of_nonneg_right hqδ hM1
      have he : ((q : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * δ
          = ((q : ℕ) : ℝ) * δ * ((M - 1 : ℕ) : ℝ) := by ring
      rw [he]
      exact hr
    have h2 : ((q : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) * δ * (ε ^ 2 * δ)
        ≤ (M : ℝ) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * (ε ^ 2 * δ) :=
      mul_le_mul_of_nonneg_right h1 (by nlinarith [sq_nonneg ε, hδ])
    nlinarith [h2]
  linarith

end OnDemand

end Qatlib.QuantumParameterGeneration
