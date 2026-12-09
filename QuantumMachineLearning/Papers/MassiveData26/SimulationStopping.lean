module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationTraceBudget
public import QuantumMachineLearning.Papers.MassiveData26.PosteriorBalancedEvents
import Mathlib.Tactic.Ring

/-!

# Stopping the two-stage simulator on shared randomness

A check may stop a round after the memory message or after the partition
index. The first check does not draw a cell. Both checks replace the
remaining trace with fixed padding. Applying that transformation to
a full trace gives exactly the law of the simulator with both checks.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_or_le)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_event observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace SimulationRounds

variable {X J : Type} [Fintype X] [Fintype J]

/-- The expectation of a round under its two conditional draws. -/
theorem round_expect {r : ℕ} (p : FinDist X) (q : X → FinDist J)
    (next : X → J → SimulationRounds X J r) (f : SimulationTrace X J (r + 1) → ℝ) :
    (.round p q next : SimulationRounds X J (r + 1)).law.expect f =
      ∑ x, p.prob x * ∑ j, (q x).prob j * (next x j).law.expect (fun w => f (x, j, w)) := by
  change (∑ t : X × J × SimulationTrace X J r,
    (p.prob t.1 * (next t.1 t.2.1).messageMass t.2.2) *
    ((q t.1).prob t.2.1 * (next t.1 t.2.1).cellMass t.2.2) * f t) = _
  simp only [Fintype.sum_prod_type, FinDist.expect, Finset.mul_sum, law]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun w _ => by ring

private theorem expect_constant {Y : Type*} [Fintype Y] (p : FinDist Y) (a : ℝ) :
    p.expect (fun _ => a) = a := by
  rw [FinDist.expect, ← Finset.sum_mul, p.sum_one, one_mul]

private theorem pointLaw_expect {Y : Type} [Fintype Y] (x : Y) (f : Y → ℝ) :
    (NOPE.pointLaw x).expect f = f x := by
  rw [FinDist.expect, Finset.sum_eq_single x]
  · simp [NOPE.pointLaw, uniformOnSupport]
  · intro y _ hy
    simp [NOPE.pointLaw, uniformOnSupport, hy]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- All entries of the tail after a halt use the fixed padding values. -/
def padTrace (x₀ : X) (j₀ : J) : (r : ℕ) → SimulationTrace X J r
  | 0 => PUnit.unit
  | r + 1 => (x₀, j₀, padTrace x₀ j₀ r)

/-- The deterministic padding law after a halt. -/
def padRounds (x₀ : X) (j₀ : J) : (r : ℕ) → SimulationRounds X J r
  | 0 => .done
  | r + 1 => .round (NOPE.pointLaw x₀) (fun _ => NOPE.pointLaw j₀)
      (fun _ _ => padRounds x₀ j₀ r)

private theorem pad_expect (x₀ : X) (j₀ : J) (r : ℕ) (f : SimulationTrace X J r → ℝ) :
    (padRounds x₀ j₀ r).law.expect f = f (padTrace x₀ j₀ r) := by
  induction r with
  | zero =>
    change (∑ w ∈ ({PUnit.unit} : Finset PUnit), (1 * 1 : ℝ) * f w) = f PUnit.unit
    rw [Finset.sum_singleton, one_mul, one_mul]
  | succ r ih =>
    rw [padRounds, round_expect]
    change (NOPE.pointLaw x₀).expect (fun x =>
      (NOPE.pointLaw j₀).expect (fun j => (padRounds x₀ j₀ r).law.expect (fun w => f (x, j, w)))) = _
    rw [pointLaw_expect, pointLaw_expect, ih]
    rfl

/-- The two stopping checks on the same adaptive process. A memory
stop occurs before any partition index is sampled. -/
inductive PrefixCut : {r : ℕ} → SimulationRounds X J r → Type
  | done : PrefixCut (SimulationRounds.done : SimulationRounds X J 0)
  | round {r : ℕ} {p : FinDist X} {q : X → FinDist J} {next : X → J → SimulationRounds X J r}
      (stopMemory : X → Bool) (stopQuery : X → J → Bool)
      (tail : ∀ x j, PrefixCut (next x j)) : PrefixCut (.round p q next)

namespace PrefixCut

/-- The capped process samples only the prefix before its first stop. -/
def stoppedRounds (x₀ : X) (j₀ : J) :
    {r : ℕ} → {P : SimulationRounds X J r} → PrefixCut P → SimulationRounds X J r
  | _, _, .done => .done
  | r + 1, .round p q _, .round stopMemory stopQuery tail =>
      .round p (fun x => if stopMemory x then NOPE.pointLaw j₀ else q x)
        (fun x j => if stopMemory x || stopQuery x j then padRounds x₀ j₀ r
          else (tail x j).stoppedRounds x₀ j₀)

/-- Couple with the full process by replacing all entries after a stop. -/
def project (x₀ : X) (j₀ : J) :
    {r : ℕ} → {P : SimulationRounds X J r} → PrefixCut P → SimulationTrace X J r →
      SimulationTrace X J r
  | _, _, .done, w => w
  | r + 1, _, .round stopMemory stopQuery tail, (x, j, w) =>
      if stopMemory x then (x, j₀, padTrace x₀ j₀ r)
      else if stopQuery x j then (x, j, padTrace x₀ j₀ r)
      else (x, j, (tail x j).project x₀ j₀ w)

/-- Whether at least one prefix triggers an additional stopping check. -/
def stopped : {r : ℕ} → {P : SimulationRounds X J r} → PrefixCut P → SimulationTrace X J r → Bool
  | _, _, .done, _ => false
  | _, _, .round stopMemory stopQuery tail, (x, j, w) =>
      stopMemory x || stopQuery x j || (tail x j).stopped w

/-- Full and stopped traces agree whenever the checks keep the full path. -/
theorem project_eq_of_not_stopped {r : ℕ} {P : SimulationRounds X J r} (C : PrefixCut P)
    (x₀ : X) (j₀ : J) (w : SimulationTrace X J r) (h : C.stopped w = false) :
    C.project x₀ j₀ w = w := by
  induction C with
  | done => rfl
  | round stopMemory stopQuery tail ih =>
    obtain ⟨x, j, w⟩ := w
    simp only [stopped, Bool.or_eq_false_iff] at h
    simp only [project, h.1.1, h.1.2, Bool.false_eq_true, ↓reduceIte, ih x j w h.2]
    all_goals rfl

/-- Shared randomness realizes the actual stopped-process expectation,
even when the first check stops before the cell draw. -/
theorem stoppedRounds_expect {r : ℕ} {P : SimulationRounds X J r} (C : PrefixCut P)
    (x₀ : X) (j₀ : J) (f : SimulationTrace X J r → ℝ) :
    (C.stoppedRounds x₀ j₀).law.expect f = P.law.expect (fun w => f (C.project x₀ j₀ w)) := by
  induction C with
  | done => rfl
  | @round r p q next stopMemory stopQuery tail ih =>
    rw [stoppedRounds, round_expect, round_expect]
    refine Finset.sum_congr rfl fun x _ => congrArg (fun t => p.prob x * t) ?_
    cases hm : stopMemory x with
    | true =>
      simp only [hm, Bool.true_or, ↓reduceIte, project, pad_expect, expect_constant]
      change (NOPE.pointLaw j₀).expect (fun j => f (x, j, padTrace x₀ j₀ r)) =
        (q x).expect (fun _ => f (x, j₀, padTrace x₀ j₀ r))
      rw [pointLaw_expect, expect_constant]
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun t => (q x).prob j * t)
      cases hj : stopQuery x j with
      | true => simp only [hj, ↓reduceIte, project, hm, Bool.false_eq_true, pad_expect, expect_constant]
      | false =>
        simpa only [hj, Bool.false_eq_true, ↓reduceIte, project, hm] using ih x j (fun w => f (x, j, w))

private theorem singleton_expect {Y : Type*} [Fintype Y] (p : FinDist Y) (y : Y) :
    p.expect (fun z => if z = y then 1 else 0) = p.prob y := by
  rw [FinDist.expect, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The pushforward of the uncapped law by the prefix cut equals the law
that actually stops sampling at the selected checks. -/
theorem stoppedRounds_law {r : ℕ} {P : SimulationRounds X J r} (C : PrefixCut P)
    (x₀ : X) (j₀ : J) :
    (C.stoppedRounds x₀ j₀).law = observe P.law (C.project x₀ j₀) := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro w
  rw [← singleton_expect _ w, ← singleton_expect _ w, C.stoppedRounds_expect, observe_expect]

/-- The actual number of queries along the retained portion of a trace.
A trial stopped at either cap incurs no queries for that trial. -/
def retainedQueryCount : {r : ℕ} → {P : SimulationRounds X J r} → PrefixCut P →
    (SimulationTrace X J r → ℕ → ℕ) → SimulationTrace X J r → ℕ
  | _, _, .done, _, _ => 0
  | _, _, .round stopMemory stopQuery tail, queries, (x, j, w) =>
      if stopMemory x || stopQuery x j then 0
      else queries (x, j, w) 0 +
        (tail x j).retainedQueryCount (fun u i => queries (x, j, u) (i + 1)) w

end PrefixCut
end SimulationRounds

private theorem sideMass_eq_eventMass {Y : Type*} [Fintype Y] (p : FinDist Y) (A : Y → Prop) :
    sideEventMass p A = eventMass p A := by
  rw [sideEventMass, eventMass, Finset.sum_filter]

/-- Two observations of the same finite record can differ in total
variation by at most the probability on which their readouts differ. -/
theorem observe_tv_le_event {Y Z : Type} [Fintype Y] [Fintype Z]
    (p : FinDist Y) (f g : Y → Z) (bad : Y → Prop) [DecidablePred bad]
    (h : ∀ x, ¬ bad x → f x = g x) :
    tvDist (observe p f) (observe p g) ≤ eventMass p bad := by
  rw [tvDist_positive_event, sideMass_eq_eventMass, sideMass_eq_eventMass, observe_event, observe_event]
  let A (z : Z) := (observe p g).prob z ≤ (observe p f).prob z
  change eventMass p (fun x => A (f x)) - eventMass p (fun x => A (g x)) ≤ eventMass p bad
  simp only [eventMass, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : bad x
  · rw [ite_eq_left hx]
    split <;> split <;> linarith [p.nonneg x]
  · rw [ite_eq_right hx, h x hx, sub_self]

private theorem observe_id_law {Y : Type} [Fintype Y] (p : FinDist Y) : observe p id = p := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro x
  rw [← SimulationRounds.PrefixCut.singleton_expect _ x,
    ← SimulationRounds.PrefixCut.singleton_expect _ x, observe_expect]
  rfl

namespace SimulationRounds

variable {X J : Type} [Fintype X] [Fintype J]

/-- The stopped-process law and the full law differ by at most the
probability of any added stop on the shared full trace. -/
theorem PrefixCut.stoppedRounds_tv_le {r : ℕ} {P : SimulationRounds X J r} (C : PrefixCut P)
    (x₀ : X) (j₀ : J) :
    tvDist (C.stoppedRounds x₀ j₀).law P.law ≤ eventMass P.law (fun w => C.stopped w = true) := by
  calc
    _ = tvDist (observe P.law (C.project x₀ j₀)) (observe P.law id) := by
      rw [C.stoppedRounds_law, observe_id_law]
    _ ≤ _ := observe_tv_le_event P.law (C.project x₀ j₀) id _ (fun w h =>
      C.project_eq_of_not_stopped x₀ j₀ w (Bool.eq_false_of_not_eq_true h))

private theorem finite_prob_le_one {Y : Type*} [Fintype Y] (p : FinDist Y) (x : Y) :
    p.prob x ≤ 1 := by
  rw [← p.sum_one]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ _)

theorem messageMass_le_one {r : ℕ} (P : SimulationRounds X J r) (w : SimulationTrace X J r) :
    P.messageMass w ≤ 1 := by
  induction P with
  | done => exact le_rfl
  | round p q next ih =>
    obtain ⟨x, j, w⟩ := w
    change p.prob x * (next x j).messageMass w ≤ 1
    exact (mul_le_mul_of_nonneg_left (ih x j w) (p.nonneg x)).trans
      (by simpa only [mul_one] using finite_prob_le_one p x)

end SimulationRounds

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

open SimulationRounds

/-- The query stop can count the selected addresses before receiving
any oracle answers. That set is independent of the oracle. -/
theorem FixedSimulationState.uncappedBranch_queried_eq (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (o o' : Fin N → Bool) (cutoff : ℝ) (x : Fin (2 ^ S)) (j : task.SimulationCellIndex) :
    (state.uncappedBranch machine layers address o cutoff x j).queried =
      (state.uncappedBranch machine layers address o' cutoff x j).queried := by
  by_cases hp : 0 < (state.messageLaw machine layers address).prob x
  · by_cases hj : j.val < (state.observedPartition machine layers address x).cellWeights.length
    · by_cases hc : cutoff ≤ state.suffixProbability machine layers address x j.val
      · simp only [uncappedBranch, dite_eq_left hp, dite_eq_left hj, ite_eq_left hc]
        all_goals rfl
      · simp [uncappedBranch, hp, hj, hc]
    · simp [uncappedBranch, hp, hj]
  · simp [uncappedBranch, hp]

/-- Install the line-20 memory stop and the line-29 query stop on the
fixed-address execution. The running message product represents
\(2^{-K}\). The remaining budget is reduced only on continuing branches. -/
def fixedSimulationCap (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ) :
    (segments : List (List (Fin M))) → (state : Option (task.FixedSimulationState params S)) →
    ℝ → ℕ → PrefixCut (executeFixedSimulation machine address oracle cutoff segments state).rounds
  | [], _, _, _ => .done
  | layers :: rest, state, incoming, budget =>
      let K := fixedSimulationKernel machine layers address oracle cutoff state
      .round (fun x => decide (incoming * K.message.prob x < floor))
        (fun x j => decide (budget < (K.branch x j).queried.card))
        (fun x j => fixedSimulationCap machine address oracle cutoff floor rest (K.branch x j).next
          (incoming * K.message.prob x) (budget - (K.branch x j).queried.card))

/-- The capped simulator at the paper's two thresholds. It checks the
memory product before drawing an index, and checks the query budget
before executing the chosen branch's oracle queries. -/
def fixedCappedSimulationRounds (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (η : ℝ) (segments : List (List (Fin M)))
    (state : task.FixedSimulationState params S) :
    SimulationRounds (Fin (2 ^ S)) task.SimulationCellIndex segments.length :=
  (fixedSimulationCap machine address oracle (simulationSuffixCutoff N b η)
    ((2 : ℝ) ^ (segments.length * S + b))⁻¹ segments (some state) 1
    (simulationQueryCap η b segments.length S)).stoppedRounds (zeroMemory S) (zeroCell task)

/-- The query cost remaining after installing both checks is bounded
on every tape, since the query guard precedes each attempted update. -/
theorem fixedSimulationCap_retainedQueries_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ) (segments : List (List (Fin M)))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) :
    let E := executeFixedSimulation machine address oracle cutoff segments state
    let C := fixedSimulationCap machine address oracle cutoff floor segments state incoming budget
    ∀ w, C.retainedQueryCount E.queries w ≤ budget := by
  induction segments generalizing state incoming budget with
  | nil => intro E C w; exact Nat.zero_le _
  | cons layers rest ih =>
    intro E C w
    obtain ⟨x, j, w⟩ := w
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    let n := (K.branch x j).queried.card
    let mass := incoming * K.message.prob x
    let next := (K.branch x j).next
    let F := executeFixedSimulation machine address oracle cutoff rest next
    let D := fixedSimulationCap machine address oracle cutoff floor rest next mass (budget - n)
    change (if decide (mass < floor) || decide (budget < n) then 0
      else n + D.retainedQueryCount F.queries w) ≤ budget
    by_cases hmem : mass < floor
    · simp [hmem]
    · by_cases hquery : budget < n
      · simp [hmem, hquery]
      · have htail := ih next mass (budget - n) w
        simp only [hmem, hquery, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        change D.retainedQueryCount F.queries w ≤ budget - n at htail
        omega

/-- A new cap can change the full trace only if its final message
product is too small or one of its query prefixes exceeds the budget. -/
theorem fixedSimulationCap_stopped_imp (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ) (segments : List (List (Fin M)))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (hincoming : 0 ≤ incoming)
    (budget : ℕ) :
    let E := executeFixedSimulation machine address oracle cutoff segments state
    let C := fixedSimulationCap machine address oracle cutoff floor segments state incoming budget
    ∀ w, C.stopped w = true →
      incoming * E.rounds.messageMass w < floor ∨
        ∃ s ≤ segments.length, budget < ∑ i ∈ Finset.range s, E.queries w i := by
  induction segments generalizing state incoming budget with
  | nil => intro E C w hw; cases hw
  | cons layers rest ih =>
    intro E C w hw
    obtain ⟨x, j, w⟩ := w
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    let n := (K.branch x j).queried.card
    let mass := incoming * K.message.prob x
    let next := (K.branch x j).next
    let F := executeFixedSimulation machine address oracle cutoff rest next
    let D := fixedSimulationCap machine address oracle cutoff floor rest next mass (budget - n)
    have hm : 0 ≤ mass := mul_nonneg hincoming (K.message.nonneg x)
    have hmass : incoming * E.rounds.messageMass (x, j, w) = mass * F.rounds.messageMass w := by
      change incoming * (K.message.prob x * F.rounds.messageMass w) = _
      exact (mul_assoc _ _ _).symm
    by_cases hmem : mass < floor
    · left
      rw [hmass]
      exact (mul_le_of_le_one_right hm (F.rounds.messageMass_le_one w)).trans_lt hmem
    · by_cases hquery : budget < n
      · right
        refine ⟨1, by simp, ?_⟩
        rw [Finset.sum_range_one]
        exact hquery
      · change (decide (mass < floor) || decide (budget < n) || D.stopped w) = true at hw
        simp only [hmem, hquery, decide_false, Bool.false_or] at hw
        obtain htail | ⟨s, hs, htail⟩ := ih next mass hm (budget - n) w hw
        · left
          rw [hmass]
          exact htail
        · right
          refine ⟨s + 1, by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hs, ?_⟩
          rw [Finset.sum_range_succ']
          change budget < (∑ i ∈ Finset.range s, F.queries w i) + n
          change budget - n < (∑ i ∈ Finset.range s, F.queries w i) at htail
          omega


/-- The two added checks trigger with probability at most twice
\(2^{-b}\). The query event uses the charges on the same uncapped path. -/
theorem fixedSimulationCap_stop_mass_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (state : task.FixedSimulationState params S)
    (h₀ : fixedSimulationDeficiency (some state) ≤ 0) :
    let E := executeFixedSimulation machine address oracle (simulationSuffixCutoff N b η) segments (some state)
    let C := fixedSimulationCap machine address oracle (simulationSuffixCutoff N b η)
      ((2 : ℝ) ^ (segments.length * S + b))⁻¹ segments (some state) 1
      (simulationQueryCap η b segments.length S)
    eventMass E.rounds.law (fun w => C.stopped w = true) ≤ 2 * ((2 : ℝ) ^ b)⁻¹ := by
  intro E C
  let cutoff := simulationSuffixCutoff N b η
  let floor := ((2 : ℝ) ^ (segments.length * S + b))⁻¹
  let budget := simulationQueryCap η b segments.length S
  let A (w : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length) :=
    E.rounds.messageMass w < floor
  let B (w : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length) :=
    (2 : ℝ) ^ (segments.length + b) < E.factors.product w
  have hcover (w : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length)
      (hw : 0 < E.rounds.law.prob w) (hc : C.stopped w = true) : A w ∨ B w := by
    obtain hm | ⟨s, hs, hspent⟩ :=
      fixedSimulationCap_stopped_imp machine address oracle cutoff floor segments
        (some state) 1 zero_le_one budget w hc
    · exact Or.inl (by simpa only [A, one_mul] using hm)
    · by_contra hbad
      obtain ⟨ha, hb⟩ := not_or.mp hbad
      let T := executeFixedSimulation_charges machine address oracle cutoff (η * b / 6920) hκ
        segments (some state) w hw
      let T₀ : QueryChargeRecord segments.length (η * b / 6920) (E.rounds.messageMass w)
          (E.factors.product w) (E.queries w) :=
        ⟨T.deficiency, T.message, T.suffix, T.initial.trans h₀, T.deficiency_nonneg,
          T.message_pos, T.message_le_one, T.suffix_pos, T.suffix_le_one, T.message_prod, T.suffix_prod, T.step⟩
      exact (not_lt_of_ge (T₀.prefix_le_of_products η hη task.bpos
        (le_of_not_gt ha) (le_of_not_gt hb) s hs)) hspent
  have hsub : eventMass E.rounds.law (fun w => C.stopped w = true) ≤
      eventMass E.rounds.law (fun w => A w ∨ B w) := by
    simp only [eventMass, Finset.sum_filter]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases hbad : A w ∨ B w
    · rw [ite_eq_left hbad]
      split
      · exact le_rfl
      · exact E.rounds.law.nonneg w
    · rw [ite_eq_right hbad]
      by_cases hw : 0 < E.rounds.law.prob w
      · rw [ite_eq_right (fun hc => hbad (hcover w hw hc))]
      · have hz : E.rounds.law.prob w = 0 := le_antisymm (le_of_not_gt hw) (E.rounds.law.nonneg w)
        rw [hz]
        split <;> exact le_rfl
  calc
    _ ≤ eventMass E.rounds.law (fun w => A w ∨ B w) := hsub
    _ ≤ eventMass E.rounds.law A + eventMass E.rounds.law B := eventMass_or_le E.rounds.law A B
    _ ≤ _ := (add_le_add (E.rounds.memory_surprisal_tail b) (E.factors.partition_surprisal_tail b)).trans_eq (by ring)

/-- The fixed-address memory and cell record satisfies (460)–(470). -/
theorem fixedCappedSimulation_tv_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (state : task.FixedSimulationState params S)
    (h₀ : fixedSimulationDeficiency (some state) ≤ 0) :
    let E := executeFixedSimulation machine address oracle (simulationSuffixCutoff N b η) segments (some state)
    tvDist (fixedCappedSimulationRounds machine address oracle η segments state).law E.rounds.law ≤
      2 * ((2 : ℝ) ^ b)⁻¹ := by
  intro E
  let C := fixedSimulationCap machine address oracle (simulationSuffixCutoff N b η)
    ((2 : ℝ) ^ (segments.length * S + b))⁻¹ segments (some state) 1
    (simulationQueryCap η b segments.length S)
  exact (C.stoppedRounds_tv_le (zeroMemory S) (zeroCell task)).trans
    (fixedSimulationCap_stop_mass_le machine address oracle η hη hκ segments state h₀)

/-- Convert the union bound to the error tolerance used in (470). -/
theorem FixedSimulationParameters.cappedComparison_error_le (params : task.FixedSimulationParameters)
    {η : ℝ} (hη₂ : η ≤ 2) :
    2 * ((2 : ℝ) ^ b)⁻¹ ≤ (2 : ℝ) ^ (-η * b / 8 - 1) := by
  have hb : (3 : ℝ) ≤ b := by
    nlinarith only [params.eps_width, mul_le_mul_of_nonneg_right params.eps_le_one (Nat.cast_nonneg (α := ℝ) b)]
  calc
    _ = (2 : ℝ) ^ (1 - (b : ℝ)) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      nlinarith only [hb, mul_le_mul_of_nonneg_right hη₂ (Nat.cast_nonneg (α := ℝ) b)])

/-- The paper's displayed error for comparing the two fixed-address
records, before comparing to the ideal learner. -/
theorem initialFixedCappedSimulation_tv_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (situation : Bool) (start : Fin (2 ^ S)) :
    let state := initialFixedSimulationState (params := params) situation start
    let E := executeFixedSimulation machine address oracle (simulationSuffixCutoff N b η) segments (some state)
    tvDist (fixedCappedSimulationRounds machine address oracle η segments state).law E.rounds.law ≤
      (2 : ℝ) ^ (-η * b / 8 - 1) := by
  intro state E
  refine (fixedCappedSimulation_tv_le machine address oracle η hη hκ segments state
    (initialFixedSimulationState_deficiency (params := params) situation start).le).trans ?_
  exact params.cappedComparison_error_le hη₂

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
