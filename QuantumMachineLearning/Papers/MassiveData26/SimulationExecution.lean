module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationRound
import Mathlib.Tactic.Linarith

/-!

# Executing fixed-address simulation rounds

The state carries the candidate supports, the free addresses, and the
current memory. Each nonterminal step samples the actual memory and
partition index. Smaller partition index sets are embedded into a fixed
finite alphabet so the adaptive transcript law can reuse SimulationRounds.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_expect observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace DensityRestoringPartition

variable {I C : Type*} {w : (I → C) → ℝ} {rate : ℝ} {D : Finset (I → C)}

/-- Each cell consumes at least one of the remaining free tables. -/
theorem cell_count_le_card (P : DensityRestoringPartition w rate D) :
    P.cellWeights.length ≤ D.card := by
  induction P with
  | nil => simp [cellWeights]
  | @cons D part tail ih =>
    have hr : densityRemainder D (densityFiber D part.fixed part.value) ⊂ D := by
      obtain ⟨x, hx⟩ := part.nonempty
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun _ h => (mem_densityRemainder.mp h).1, ?_⟩
      intro he
      exact (mem_densityRemainder.mp (he.symm ▸ (mem_densityFiber.mp hx).1)).2 hx
    have hc := Finset.card_lt_card hr
    simp only [cellWeights, List.length_cons]
    omega

end DensityRestoringPartition

/-- Embed the index law by its ordinal, assigning no probability to
indices past the end of the selected partition. -/
def extendIndexLaw {n m : ℕ} (h : n ≤ m) (p : FinDist (Fin n)) : FinDist (Fin m) :=
  observe p (Fin.castLE h)

/-- Only indices of the original partition can be sampled. -/
theorem extendIndexLaw_prob {n m : ℕ} (h : n ≤ m) (p : FinDist (Fin n)) (j : Fin m) :
    (extendIndexLaw h p).prob j = if hj : j.val < n then p.prob ⟨j.val, hj⟩ else 0 := by
  rw [extendIndexLaw, observe_mass]
  split
  · rename_i hj
    let i : Fin n := ⟨j.val, hj⟩
    have he : i.castLE h = j := Fin.ext rfl
    rw [Finset.sum_eq_single i, ite_eq_left he]
    · exact fun k _ hk => ite_eq_right (fun he' => hk (Fin.ext (congrArg (fun z : Fin m => z.val) (he'.trans he.symm))))
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  · rename_i hj
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun he => hj (show j.val < n from (congrArg Fin.val he) ▸ i.isLt))

namespace NOPE

variable {N T b M S : ℕ} (task : NOPE N T b)

/-- Parameters for the fixed-record simulation. A live round restores
density δ on its active side and retains density δ − ε on the other. -/
structure FixedSimulationParameters where
  c : ℝ
  ε : ℝ
  δ : ℝ
  γ : ℝ
  parityExponent : ℝ
  parity_bound : HasEncodingParityBound task.encoding parityExponent
  size_ge_two : 2 ≤ N
  c_ge_four : 4 ≤ c
  eps_pos : 0 < ε
  eps_le_one : ε ≤ 1
  gamma_pos : 0 < γ
  gamma_width : 1 ≤ γ * b
  eps_width : 4 < ε * b
  width_bound : c * Real.logb 2 N ≤ b
  density_le_one : δ ≤ 1
  density_sum : parityExponent + 17 / (c * ε) + γ ≤ (δ - ε) + δ

/-- The current simulation state, with the two supports oriented by
the current situation. The next change of situation exchanges their roles. -/
structure FixedSimulationState (params : task.FixedSimulationParameters) (S : ℕ) where
  situation : Bool
  memory : Fin (2 ^ S)
  free : Finset (Fin N)
  active : Finset task.SideTable
  inactive : Finset task.SideTable
  active_nonempty : active.Nonempty
  inactive_nonempty : inactive.Nonempty
  active_dense : denseOnTables (params.δ - params.ε) free active
  inactive_dense : denseOnTables params.δ free inactive

variable {task}

/-- The active support after removing dangerous rows at the beginning of the round. -/
def FixedSimulationState.pruned {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) : Finset task.SideTable :=
  task.removeDangerousTables state.situation state.free state.active state.inactive params.δ params.ε

theorem FixedSimulationState.pruned_nonempty {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) : state.pruned.Nonempty :=
  (task.removeDangerousTables_spec_of_parityBound params.parity_bound params.size_ge_two state.situation
    params.c_ge_four params.eps_pos params.eps_le_one params.gamma_pos params.eps_width
    params.width_bound params.density_le_one params.density_sum
    state.active_nonempty state.inactive_nonempty state.active_dense state.inactive_dense).1

/-- The state observation made on the given fixed-address segment. -/
def FixedSimulationState.messageLaw {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) : FinDist (Fin (2 ^ S)) :=
  task.fixedSegmentLaw machine layers state.memory address state.situation
    state.pruned state.pruned_nonempty

/-- The full-table support at the observed learner state. -/
def FixedSimulationState.observedSupport {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S)) :
    Finset task.SideTable :=
  task.restrictMemory machine layers state.memory observed address state.situation state.pruned

theorem FixedSimulationState.messageLaw_prob {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S)) :
    (state.messageLaw machine layers address).prob observed =
      ((state.observedSupport machine layers address observed).card : ℝ) / state.pruned.card :=
  task.fixedSegmentLaw_prob machine layers state.memory observed address state.situation
    state.pruned state.pruned_nonempty

/-- The partition chosen by the density-restoring procedure on the
full-table support of the observed state. -/
def FixedSimulationState.observedPartition {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S)) :
    let D := state.observedSupport machine layers address observed
    DensityRestoringPartition (freeTableWeight state.free D) ((2 : ℝ) ^ (-params.δ * b))
      (projectedTableSupport state.free D) :=
  (exists_projectedTablePartition _ _ _ (by positivity)).some

/-- A common alphabet for all partitions, including the deterministic
padding index after a halt. -/
abbrev SimulationCellIndex (task : NOPE N T b) := Fin (Fintype.card task.SideTable + 1)

private theorem projectedTableSupport_card_le {I C : Type*}
    (F : Finset I) (D : Finset (I → C)) : (projectedTableSupport F D).card ≤ D.card :=
  Finset.card_image_le

/-- An adaptive partition index fits in the common finite alphabet. -/
theorem FixedSimulationState.partition_fits {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S)) :
    (state.observedPartition machine layers address observed).cellWeights.length ≤
      Fintype.card task.SideTable + 1 := by
  let D := state.observedSupport machine layers address observed
  have h := projectedTableSupport_card_le state.free D
  exact (((state.observedPartition machine layers address observed).cell_count_le_card.trans h).trans
    D.card_le_univ).trans (Nat.le_succ _)

/-- A supported memory observation yields a nonempty restricted support. -/
theorem FixedSimulationState.observedSupport_nonempty {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S))
    (hp : 0 < (state.messageLaw machine layers address).prob observed) :
    (state.observedSupport machine layers address observed).Nonempty := by
  rw [state.messageLaw_prob] at hp
  have hG : (0 : ℝ) < state.pruned.card := by exact_mod_cast state.pruned_nonempty.card_pos
  have hD := (lt_div_iff₀ hG).mp hp
  apply Finset.card_pos.mp
  exact_mod_cast (show (0 : ℝ) < (state.observedSupport machine layers address observed).card by
    simpa only [zero_mul] using hD)

private theorem projectedWeight_total {F : Finset (Fin N)} {D : Finset (Fin N → BitString b)} :
    supportMass (freeTableWeight F D) (projectedTableSupport F D) = (D.card : ℝ) := by
  rw [projected_supportMass_eq_card, lift_projectedTableSupport]

/-- The actual cell distribution, after a positive-probability
observation and before checking the suffix stopping rule. -/
def FixedSimulationState.partitionLaw {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S))
    (hp : 0 < (state.messageLaw machine layers address).prob observed) :
    FinDist (Fin (state.observedPartition machine layers address observed).cellWeights.length) := by
  let P := state.observedPartition machine layers address observed
  let D := state.observedSupport machine layers address observed
  have hD : (0 : ℝ) < D.card := by
    exact_mod_cast (state.observedSupport_nonempty machine layers address observed hp).card_pos
  exact P.cellLaw (by simpa only [projectedWeight_total] using hD) (fun _ => by
    unfold freeTableWeight
    positivity)

/-- The chosen index survives the suffix check exactly when the actual
projection suffix mass divided by the observed support is large enough. -/
def FixedSimulationState.suffixProbability {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S)) (j : ℕ) : ℝ :=
  ((state.observedPartition machine layers address observed).cellWeights.drop j).sum /
    ((state.observedSupport machine layers address observed).card : ℝ)


/-- The deterministic law used to pad an already halted transcript. -/
def pointLaw {X : Type} [Fintype X] (x : X) : FinDist X :=
  uniformOnSupport {x} (Finset.singleton_nonempty x)

/-- The padded memory message. -/
def zeroMemory (S : ℕ) : Fin (2 ^ S) := ⟨0, pow_pos (by decide) _⟩

/-- The padded partition index. -/
def zeroCell (task : NOPE N T b) : task.SimulationCellIndex :=
  ⟨0, Nat.succ_pos _⟩

/-- Cell choices for the common alphabet. Unsupported memory messages
use a dummy index only on their zero-probability branch. -/
def FixedSimulationState.paddedCellLaw {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S)) :
    FinDist task.SimulationCellIndex :=
  if hp : 0 < (state.messageLaw machine layers address).prob observed then
    extendIndexLaw (state.partition_fits machine layers address observed)
      (state.partitionLaw machine layers address observed hp)
  else pointLaw (zeroCell task)

/-- The charged suffix probability is one on dummy branches and comes
from the observed partition on supported branches. -/
def FixedSimulationState.paddedSuffix {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S))
    (j : task.SimulationCellIndex) : ℝ :=
  if 0 < (state.messageLaw machine layers address).prob observed ∧
      j.val < (state.observedPartition machine layers address observed).cellWeights.length then
    state.suffixProbability machine layers address observed j.val
  else 1

/-- The common alphabet preserves the suffix moment for every
conditional observation, including the padded branches. -/
theorem FixedSimulationState.paddedCellLaw_moment {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (observed : Fin (2 ^ S)) :
    (state.paddedCellLaw machine layers address observed).expect
      (fun j => 1 / Real.sqrt (state.paddedSuffix machine layers address observed j)) ≤ 2 := by
  let P := state.observedPartition machine layers address observed
  let D := state.observedSupport machine layers address observed
  by_cases hp : 0 < (state.messageLaw machine layers address).prob observed
  · rw [paddedCellLaw, dite_eq_left hp, extendIndexLaw, observe_expect]
    have hD : (0 : ℝ) < D.card := by
      exact_mod_cast (state.observedSupport_nonempty machine layers address observed hp).card_pos
    have hm : 0 < supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D) :=
      projectedWeight_total.symm ▸ hD
    have hn (y : state.free → BitString b) : 0 ≤ freeTableWeight state.free D y := by
      unfold freeTableWeight
      positivity
    have he (i : Fin P.cellWeights.length) :
        state.paddedSuffix machine layers address observed
          (i.castLE (state.partition_fits machine layers address observed)) =
        (P.cellWeights.drop i.val).sum / supportMass (freeTableWeight state.free D)
          (projectedTableSupport state.free D) := by
      have hg : 0 < (state.messageLaw machine layers address).prob observed ∧
          (i.castLE (state.partition_fits machine layers address observed)).val <
            (state.observedPartition machine layers address observed).cellWeights.length :=
        ⟨hp, i.isLt⟩
      rw [paddedSuffix, ite_eq_left hg, suffixProbability, projectedWeight_total]
      rfl
    calc
      _ = ∑ i : Fin P.cellWeights.length, (P.cellLaw hm hn).prob i /
          Real.sqrt ((P.cellWeights.drop i.val).sum /
            supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D)) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl (fun i _ => ?_)
        change (state.partitionLaw machine layers address observed hp).prob i *
          (1 / Real.sqrt (state.paddedSuffix machine layers address observed
            (i.castLE (state.partition_fits machine layers address observed)))) = _
        rw [he i, mul_one_div]
        all_goals rfl
      _ ≤ _ := P.cellLaw_suffix_moment_le_two hm hn
  · rw [paddedCellLaw, dite_eq_right hp]
    simp only [FinDist.expect, paddedSuffix, hp, false_and, ↓reduceIte, Real.sqrt_one, div_one,
      mul_one, FinDist.sum_one]
    norm_num

/-- A branch records the addresses it actually queries and the state
after the change of situation. A missing state represents a halt. -/
structure FixedSimulationBranch (params : task.FixedSimulationParameters) (S : ℕ) where
  next : Option (task.FixedSimulationState params S)
  queried : Finset (Fin N)

/-- A halted branch reads no oracle addresses. -/
def haltedBranch (params : task.FixedSimulationParameters) (S : ℕ) :
    task.FixedSimulationBranch params S :=
  ⟨none, ∅⟩

/-- Complete a supported branch using the fixed addresses of the
sampled cell. The inactive answer filter only reads oracle values on
those addresses. -/
def FixedSimulationState.updateAfterCell {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (observed : Fin (2 ^ S)) (hp : 0 < (state.messageLaw machine layers address).prob observed)
    (j : Fin (state.observedPartition machine layers address observed).cellWeights.length) :
    task.FixedSimulationBranch params S := by
  let D := state.observedSupport machine layers address observed
  let P := state.observedPartition machine layers address observed
  let cell := P.selectCell j
  let J := liftFixedCoordinates state.free cell.part.fixed
  let values := fillFreeTable state.free cell.part.value (fun _ _ => false)
  let U := liftTableSupport state.free D cell.suffix
  let C := densityFiber U J values
  let R := task.restrictQueriedValues state.situation J values oracle state.inactive
  have hD := state.observedSupport_nonempty machine layers address observed hp
  have H := task.fixedSimulationRound_spec_of_parityBound
    params.parity_bound params.size_ge_two machine layers state.memory observed address state.situation oracle
    params.c_ge_four params.eps_pos params.eps_le_one params.gamma_pos params.gamma_width params.eps_width
    params.width_bound params.density_le_one params.density_sum params.δ state.active_nonempty
    state.inactive_nonempty state.active_dense state.inactive_dense hD P j
  exact ⟨some ⟨!state.situation, observed, state.free \ J, R, C,
    H.2.2.1, H.2.1, H.2.2.2.2.1, H.2.2.2.1⟩, J⟩

/-- An iteration of the modified simulator of E.3.3. Its suffix check
precedes all oracle queries. The memory and query caps are the two
additional stops used by the final, capped simulator. -/
def FixedSimulationState.uncappedBranch {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff : ℝ) (observed : Fin (2 ^ S)) (j : task.SimulationCellIndex) :
    task.FixedSimulationBranch params S :=
  if hp : 0 < (state.messageLaw machine layers address).prob observed then
    if hj : j.val < (state.observedPartition machine layers address observed).cellWeights.length then
      if cutoff ≤ state.suffixProbability machine layers address observed j.val then
        state.updateAfterCell machine layers address oracle observed hp ⟨j.val, hj⟩
      else haltedBranch params S
    else haltedBranch params S
  else haltedBranch params S

/-- All stopping branches have query cost zero. In particular the
line-25 check never observes answers for the rejected partition cell. -/
theorem FixedSimulationState.uncappedBranch_below_cutoff {params : task.FixedSimulationParameters}
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff : ℝ) (observed : Fin (2 ^ S)) (j : task.SimulationCellIndex)
    (hcut : state.suffixProbability machine layers address observed j.val < cutoff) :
    (state.uncappedBranch machine layers address oracle cutoff observed j).queried = ∅ := by
  unfold uncappedBranch
  split <;> try rfl
  split <;> try rfl
  rw [ite_eq_right (not_le_of_gt hcut)]
  rfl

/-- A probability kernel for one round, with the actual suffix statistic
and the executed branch retained next to the sampling laws. -/
structure FixedSimulationKernel (params : task.FixedSimulationParameters) (S : ℕ) where
  message : FinDist (Fin (2 ^ S))
  cell : Fin (2 ^ S) → FinDist task.SimulationCellIndex
  suffix : Fin (2 ^ S) → task.SimulationCellIndex → ℝ
  moment : ∀ x, (cell x).expect (fun j => 1 / Real.sqrt (suffix x j)) ≤ 2
  branch : Fin (2 ^ S) → task.SimulationCellIndex → task.FixedSimulationBranch params S

/-- The modified simulator kernel, with deterministic padding after
a halt and no further oracle queries there. -/
def fixedSimulationKernel {params : task.FixedSimulationParameters}
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ)
    (state : Option (task.FixedSimulationState params S)) : task.FixedSimulationKernel params S :=
  match state with
  | none =>
      ⟨pointLaw (zeroMemory S), fun _ => pointLaw (zeroCell task), fun _ _ => 1,
        fun _ => by simp [FinDist.expect, FinDist.sum_one], fun _ _ => haltedBranch params S⟩
  | some current =>
      ⟨current.messageLaw machine layers address, current.paddedCellLaw machine layers address,
        current.paddedSuffix machine layers address, current.paddedCellLaw_moment machine layers address,
        current.uncappedBranch machine layers address oracle cutoff⟩

/-- Execution with a fixed list of segments. The common trace records
the very same two draws that determine the state updates and queries. -/
structure FixedSimulationExecution (params : task.FixedSimulationParameters) (S r : ℕ) where
  rounds : SimulationRounds (Fin (2 ^ S)) task.SimulationCellIndex r
  factors : SimulationRounds.CellFactors 2 rounds
  queries : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex r → ℕ → ℕ
  final : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex r →
    Option (task.FixedSimulationState params S)

/-- Recurse along the fixed-address segments using the genuine conditional
kernel at every prefix, including the suffix stop and subsequent padding. -/
def executeFixedSimulation {params : task.FixedSimulationParameters}
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff : ℝ) : (segments : List (List (Fin M))) →
      Option (task.FixedSimulationState params S) →
      task.FixedSimulationExecution params S segments.length
  | [], state => ⟨.done, .done, fun _ _ => 0, fun _ => state⟩
  | layers :: rest, state =>
      let K := fixedSimulationKernel machine layers address oracle cutoff state
      let tail := fun x j => executeFixedSimulation machine address oracle cutoff rest (K.branch x j).next
      ⟨.round K.message K.cell (fun x j => (tail x j).rounds),
        .round (fun x j => 1 / Real.sqrt (K.suffix x j))
          (fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)) K.moment
          (fun x j => (tail x j).factors),
        fun (x, j, w) i => match i with
          | 0 => (K.branch x j).queried.card
          | i + 1 => (tail x j).queries w i,
        fun (x, j, w) => (tail x j).final w⟩

/-- Equation (468) for the actual fixed-address execution, including
adaptive choices of partition and padding after a suffix halt. -/
theorem executeFixedSimulation_suffix_tail {params : task.FixedSimulationParameters}
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff : ℝ) (segments : List (List (Fin M))) (state : Option (task.FixedSimulationState params S)) :
    let E := executeFixedSimulation machine address oracle cutoff segments state
    eventMass E.rounds.law (fun w => (2 : ℝ) ^ (segments.length + b) < E.factors.product w) ≤
      ((2 : ℝ) ^ b)⁻¹ :=
  (executeFixedSimulation machine address oracle cutoff segments state).factors.partition_surprisal_tail b


/-- The suffix threshold tested before querying, in line 25 of Algorithm 3. -/
def simulationSuffixCutoff (N b : ℕ) (η : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (2 : ℝ) ^ (-η * b / 8) * (1 / (2 * N * b))

/-- Both probability estimates in (462) and (468), for the same
execution of the modified simulator at the source suffix threshold. -/
theorem modifiedSimulation_surprisal_tails {params : task.FixedSimulationParameters}
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (η : ℝ) (segments : List (List (Fin M))) (state : task.FixedSimulationState params S) :
    let E := executeFixedSimulation machine address oracle (simulationSuffixCutoff N b η) segments (some state)
    eventMass E.rounds.law (fun w => E.rounds.messageMass w <
      ((2 : ℝ) ^ (segments.length * S + b))⁻¹) ≤ ((2 : ℝ) ^ b)⁻¹ ∧
    eventMass E.rounds.law (fun w => (2 : ℝ) ^ (segments.length + b) < E.factors.product w) ≤
      ((2 : ℝ) ^ b)⁻¹ := by
  intro E
  exact ⟨E.rounds.memory_surprisal_tail b,
    executeFixedSimulation_suffix_tail machine address oracle _ segments (some state)⟩

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
