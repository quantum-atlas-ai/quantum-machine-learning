module

public import Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic

/-!

# Finite probability interfaces for the learning construction

This module relates independent finite product laws to the repeated-sample
`FinDist.probEvent` interface, and records the elementary event bounds used by
both the classical hybrids and the quantum training error account.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Concepts.SketchArith.TransposeAccess
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The product law of an independent block sampled from one finite law. -/
@[nolint unusedArguments]
def independentBlock {X : Type*} [Fintype X] [DecidableEq X]
    (μ : FinDist X) (m : ℕ) : FinDist (Fin m → X) :=
  independent (fun _ : Fin m => μ)

/-- Finite event probability does not depend on the chosen decidability witness. -/
theorem eventMass_decidablePred_irrelevant {X : Type*} [Fintype X]
    (μ : FinDist X) (E : X → Prop) (d₁ d₂ : DecidablePred E) :
    @eventMass X _ μ E d₁ = @eventMass X _ μ E d₂ := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  cases h
  rfl

/-- Pointwise-equivalent finite events have the same probability. -/
theorem eventMass_congr {X : Type*} [Fintype X]
    (μ : FinDist X) (E F : X → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ x, E x ↔ F x) : eventMass μ E = eventMass μ F := by
  simp only [eventMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x
  · rw [ite_eq_left hx, ite_eq_left ((h x).mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun hF => hx ((h x).mpr hF))]

/-- Point masses in an independent block are exactly `FinDist.probOf`. -/
theorem independentBlock_prob {X : Type*} [Fintype X] [DecidableEq X]
    (μ : FinDist X) {m : ℕ} (ω : Fin m → X) :
    (independentBlock μ m).prob ω = μ.probOf ω := rfl

/-- Events in an independent block are exactly `FinDist.probEvent`. -/
theorem independentBlock_event {X : Type*} [Fintype X] [DecidableEq X]
    (μ : FinDist X) {m : ℕ} (E : (Fin m → X) → Prop) [DecidablePred E] :
    eventMass (independentBlock μ m) E = μ.probEvent E := rfl

/-- Every finite event has nonnegative probability. -/
theorem eventMass_zero_le {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] : 0 ≤ eventMass μ E :=
  eventMass_nonneg μ E

/-- Every finite event has probability at most one. -/
theorem eventMass_le_one {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] : eventMass μ E ≤ 1 := by
  classical
  unfold eventMass
  calc
    (∑ x ∈ Finset.univ.filter E, μ.prob x) ≤ ∑ x, μ.prob x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun x _ _ => μ.nonneg x)
    _ = 1 := μ.sum_one

/-- The finite event mass is the expectation of its indicator. -/
@[nolint unusedArguments]
theorem eventMass_eq_expect_indicator {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] :
    eventMass μ E = μ.expect (fun x => if E x then (1 : ℝ) else 0) := by
  simp only [eventMass, FinDist.expect, Finset.sum_filter, mul_ite, mul_one, mul_zero]

/-- The pushforward of a finite distribution under a deterministic public map. -/
@[nolint unusedArguments]
noncomputable def pushforward {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (μ : FinDist X) (f : X → Y) : FinDist Y :=
  Classical.choose (FinDist.exists_pushforward μ f)

/-- A pushforward point mass is the sum of the masses in its fiber. -/
theorem pushforward_prob {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (μ : FinDist X) (f : X → Y) (y : Y) :
    (pushforward μ f).prob y = ∑ x, if f x = y then μ.prob x else 0 :=
  Classical.choose_spec (FinDist.exists_pushforward μ f) y

/-- An event in a pushforward law has exactly the mass of its preimage event. -/
theorem eventMass_pushforward {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (μ : FinDist X) (f : X → Y)
    (E : Y → Prop) [DecidablePred E] :
    eventMass (pushforward μ f) E = eventMass μ (fun x => E (f x)) := by
  have h := FinDist.expect_eq_of_pushforward μ (pushforward μ f) f
    (fun y => if E y then (1 : ℝ) else 0) (pushforward_prob μ f)
  simpa only [eventMass_eq_expect_indicator, Function.comp_def] using h

/-- A coordinatewise pushforward of an independent product is the product of the pushforwards. -/
theorem pushforward_independent {I : Type} [Fintype I] [DecidableEq I]
    {X Y : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (Y i)]
    (μ : ∀ i, FinDist (X i)) (f : ∀ i, X i → Y i) :
    pushforward (independent μ) (fun ω i => f i (ω i)) =
      independent (fun i => pushforward (μ i) (f i)) := by
  apply FinDist.ext
  intro target
  rw [pushforward_prob]
  simp only [independent, pushforward_prob]
  rw [← Fintype.piFinset_univ, Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases h : (fun i => f i (ω i)) = target
  · simp only [h, ite_true]
    apply Finset.prod_congr rfl
    intro i _
    simp [congrFun h i]
  · have hn : ¬ ∀ i, f i (ω i) = target i := fun hi => h (funext hi)
    simp only [h, ite_false]
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Pushforwards over the two factors of an independent pair commute with the pair law. -/
theorem pushforward_independentPair {X Y Z W : Type} [Fintype X] [Fintype Y]
    [Fintype Z] [Fintype W] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]
    (μ : FinDist X) (ν : FinDist Y) (f : X → Z) (g : Y → W) :
    pushforward (μ.independentPair ν) (fun xy : X × Y => (f xy.1, g xy.2)) =
      (pushforward μ f).independentPair (pushforward ν g) := by
  apply FinDist.ext
  rintro ⟨z, w⟩
  rw [pushforward_prob, FinDist.independentPair_prob, pushforward_prob, pushforward_prob]
  simp only [Fintype.sum_prod_type, Prod.mk.injEq, FinDist.independentPair_prob]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x = z
  · simp only [hx, true_and, ite_true]
    calc
      (∑ y, if g y = w then μ.prob x * ν.prob y else 0) =
          ∑ y, μ.prob x * (if g y = w then ν.prob y else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hy : g y = w <;> simp [hy]
      _ = μ.prob x * ∑ y, if g y = w then ν.prob y else 0 := (Finset.mul_sum _ _ _).symm
  · simp [hx]

/-- Relabeling before a pushforward is composition of the two public maps. -/
theorem pushforward_relabel {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] (e : X ≃ Y) (μ : FinDist X) (f : Y → Z) :
    pushforward (relabel e μ) f = pushforward μ (fun x => f (e x)) := by
  apply FinDist.ext
  intro z
  rw [pushforward_prob, pushforward_prob]
  simpa only [relabel, Equiv.symm_apply_apply] using
    (Equiv.sum_comp e (fun y => if f y = z then μ.prob (e.symm y) else 0)).symm

/-- Relabeling by an equivalence is pushforward by that equivalence. -/
theorem pushforward_equiv {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) (μ : FinDist X) :
    pushforward μ e = relabel e μ := by
  apply FinDist.ext
  intro y
  rw [pushforward_prob]
  simp only [relabel]
  calc
    (∑ x, if e x = y then μ.prob x else 0) =
        ∑ x, if x = e.symm y then μ.prob x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : e x = y
      · have hx : x = e.symm y := by rw [← h, e.symm_apply_apply]
        simp [hx]
      · have hx : x ≠ e.symm y := by
          intro he
          apply h
          rw [he, e.apply_symm_apply]
        simp [h, hx]
    _ = μ.prob (e.symm y) := by simp

/-- An event and its complement have total probability one. -/
theorem eventMass_add_compl {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] :
    eventMass μ E + eventMass μ (fun x => ¬ E x) = 1 := by
  classical
  unfold eventMass
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  calc
    (∑ x, ((if E x then μ.prob x else 0) + (if ¬ E x then μ.prob x else 0))) =
        ∑ x, μ.prob x := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : E x <;> simp [h]
    _ = 1 := μ.sum_one

/-- The complement of a finite event has the complementary probability. -/
theorem eventMass_not {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (E : Ω → Prop) [DecidablePred E] :
    eventMass μ (fun x => ¬ E x) = 1 - eventMass μ E := by
  have h := eventMass_add_compl μ E
  linarith

/-- A finite union has probability at most the sum of the coordinate probabilities. -/
theorem eventMass_exists_finset_le {Ω I : Type*} [Fintype Ω]
    (μ : FinDist Ω) (s : Finset I) (E : I → Ω → Prop)
    [∀ i, DecidablePred (E i)] :
    eventMass μ (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, eventMass μ (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eventMass]
  | @insert i s hi ih =>
      have hfun : (fun x => ∃ j ∈ insert i s, E j x) =
          (fun x => E i x ∨ ∃ j ∈ s, E j x) := by
        funext x
        simp
      simp only [hfun, Finset.sum_insert hi]
      exact (eventMass_or_le μ (E i) (fun x => ∃ j ∈ s, E j x)).trans (by
        linarith [ih])

/-- A union over a finite type has probability at most the sum of its coordinate probabilities. -/
theorem eventMass_exists_le_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ : FinDist Ω) (E : I → Ω → Prop) [∀ i, DecidablePred (E i)] :
    eventMass μ (fun x => ∃ i, E i x) ≤ ∑ i, eventMass μ (E i) := by
  classical
  simpa using eventMass_exists_finset_le μ Finset.univ E

/-- The event of at least one coordinate failure is bounded by the sum of failure probabilities. -/
theorem eventMass_exists_not_le_sum {Ω I : Type*} [Fintype Ω] [Fintype I]
    (μ : FinDist Ω) (E : I → Ω → Prop) [∀ i, DecidablePred (E i)] :
    eventMass μ (fun x => ∃ i, ¬ E i x) ≤ ∑ i, eventMass μ (fun x => ¬ E i x) :=
  eventMass_exists_le_sum μ (fun i x => ¬ E i x)

/-- A coordinate event under a heterogeneous independent product has its marginal probability. -/
theorem independent_eventMass_coord {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FinDist (X i)) (i : I) (E : X i → Prop) [DecidablePred E] :
    eventMass (independent μ) (fun ω => E (ω i)) = eventMass (μ i) E := by
  have h := independent_expect_coord μ i (fun x => if E x then (1 : ℝ) else 0)
  simpa only [FinDist.expect, eventMass, Finset.sum_filter, mul_ite, mul_one, mul_zero] using h

/-- Independence makes the probability that every coordinate succeeds equal to the product. -/
theorem independent_eventMass_all {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (μ : ∀ i, FinDist (X i)) (E : ∀ i, X i → Prop) [∀ i, DecidablePred (E i)] :
    eventMass (independent μ) (fun ω => ∀ i, E i (ω i)) =
      ∏ i, eventMass (μ i) (E i) := by
  classical
  have h := independent_expect_product μ (fun i x => if E i x then (1 : ℝ) else 0)
  have hind (ω : ∀ i, X i) :
      (∏ i, if E i (ω i) then (1 : ℝ) else 0) =
        if ∀ i, E i (ω i) then 1 else 0 := by
    by_cases hall : ∀ i, E i (ω i)
    · simp [hall]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp only [hind] at h
  simpa only [FinDist.expect, eventMass, Finset.sum_filter, mul_ite, mul_one, mul_zero] using h

/-- Independent events in the two factors have the product of their probabilities. -/
@[nolint unusedArguments]
theorem independentPair_eventMass_and {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (μ : FinDist X) (ν : FinDist Y)
    (E : X → Prop) (F : Y → Prop) [DecidablePred E] [DecidablePred F] :
    eventMass (μ.independentPair ν) (fun pair => E pair.1 ∧ F pair.2) =
      eventMass μ E * eventMass ν F := by
  classical
  simp only [eventMass, Finset.sum_filter, Fintype.sum_prod_type,
    FinDist.independentPair_prob]
  calc
    (∑ x, ∑ y, if E x ∧ F y then μ.prob x * ν.prob y else 0) =
        ∑ x, ∑ y, (if E x then μ.prob x else 0) * (if F y then ν.prob y else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases hx : E x <;> by_cases hy : F y <;> simp [hx, hy]
    _ = (∑ x, if E x then μ.prob x else 0) * (∑ y, if F y then ν.prob y else 0) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]

/-- The coordinatewise product law whose first `k` coordinates are ideal and whose remaining
coordinates are real. -/
@[nolint unusedArguments]
def coordinateHybrid {n : ℕ} {X : Fin n → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (real ideal : ∀ i, FinDist (X i)) (k : ℕ) : FinDist (∀ i, X i) :=
  independent (fun i => if i.val < k then ideal i else real i)

/-- The initial coordinate hybrid is exactly the real product law. -/
theorem coordinateHybrid_zero {n : ℕ} {X : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (real ideal : ∀ i, FinDist (X i)) :
    coordinateHybrid real ideal 0 = independent real := by
  simp [coordinateHybrid]

/-- The final coordinate hybrid is exactly the ideal product law. -/
theorem coordinateHybrid_card {n : ℕ} {X : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (real ideal : ∀ i, FinDist (X i)) :
    coordinateHybrid real ideal n = independent ideal := by
  simp [coordinateHybrid, Fin.is_lt]

/-- Four-coordinate hybrid gaps telescope exactly for every test event. -/
theorem coordinateHybrid_four_eventMass_gap {X : Fin 4 → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (real ideal : ∀ i, FinDist (X i)) (E : (∀ i, X i) → Prop) [DecidablePred E] :
    eventMass (independent ideal) E - eventMass (independent real) E =
      ∑ i : Fin 4,
        (eventMass (coordinateHybrid real ideal (i.val + 1)) E -
          eventMass (coordinateHybrid real ideal i.val) E) := by
  rw [← coordinateHybrid_card real ideal, ← coordinateHybrid_zero real ideal]
  simp [Fin.sum_univ_four, coordinateHybrid_zero, coordinateHybrid_card]
  ring

/-- A common bound on the four adjacent gaps controls the total ideal--real event gap. -/
theorem coordinateHybrid_four_eventMass_gap_le {X : Fin 4 → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (real ideal : ∀ i, FinDist (X i)) (E : (∀ i, X i) → Prop) [DecidablePred E]
    {ε : ℝ}
    (h : ∀ i : Fin 4,
      |eventMass (coordinateHybrid real ideal (i.val + 1)) E -
        eventMass (coordinateHybrid real ideal i.val) E| ≤ ε) :
    |eventMass (independent ideal) E - eventMass (independent real) E| ≤ 4 * ε := by
  rw [coordinateHybrid_four_eventMass_gap]
  calc
    |∑ i : Fin 4,
        (eventMass (coordinateHybrid real ideal (i.val + 1)) E -
          eventMass (coordinateHybrid real ideal i.val) E)| ≤
        ∑ i : Fin 4,
          |eventMass (coordinateHybrid real ideal (i.val + 1)) E -
            eventMass (coordinateHybrid real ideal i.val) E| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ε := Finset.sum_le_sum fun i _ => h i
    _ = 4 * ε := by simp

end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
