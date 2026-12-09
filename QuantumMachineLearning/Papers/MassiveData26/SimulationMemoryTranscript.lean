module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationFixedCorrectness

/-!

# Joint memory and answer transcripts in the NOPE simulation

The observable transcript records the memory at each change of
situation and the final Boolean answer. Cell indices are internal.
A successful coupling fixes the same first memory observation on
both sides, so the suffix comparison applies to any payoff of the
joint transcript.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The (r) recorded memory states and the final answer. -/
abbrev MemoryTranscript (S r : ℕ) := (Fin r → Fin (2 ^ S)) × Bool

/-- Dropping the simulator's partition indices leaves the memory word. -/
def SimulationTrace.memoryWord {X J : Type} : {r : ℕ} → SimulationTrace X J r → Fin r → X
  | 0, _ => Fin.elim0
  | _ + 1, (x, _, w) => Fin.cons x (memoryWord w)

/-- Observe the memory word only on a successful run. -/
def readMemoryTranscript {S r : ℕ} {J : Type}
    (w : SimulationTrace (Fin (2 ^ S)) J r) (answer : Option Bool) :
    Option (MemoryTranscript S r) :=
  answer.map (fun y => (w.memoryWord, y))

/-- Add an observed memory to a successful suffix transcript. -/
def prependMemory {S r : ℕ} (x : Fin (2 ^ S)) (tail : Option (MemoryTranscript S r)) :
    Option (MemoryTranscript S (r + 1)) :=
  tail.map (fun z => (Fin.cons x z.1, z.2))

/-- Reading the transcript commutes with adding its first round. -/
theorem readMemoryTranscript_cons {S r : ℕ} {J : Type} (x : Fin (2 ^ S)) (j : J)
    (w : SimulationTrace (Fin (2 ^ S)) J r) (answer : Option Bool) :
    readMemoryTranscript (r := r + 1) (x, j, w) answer =
      prependMemory x (readMemoryTranscript w answer) := by
  cases answer <;> rfl

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Run the learner on one fixed valid pair of encodings and record
every state at a change of situation. -/
def fixedIdealMemoryTranscript (machine : task.Machine M S) (address : Fin M → Fin N)
    (last : List (Fin M)) :
    (segments : List (List (Fin M))) → Bool → Fin (2 ^ S) →
      (task.SideTable × task.SideTable) → MemoryTranscript S segments.length
  | [], situation, memory, z =>
      (Fin.elim0, machine.answer (machine.runFixedSituation last memory address situation z.1))
  | layers :: rest, situation, memory, z =>
      let x := machine.runFixedSituation layers memory address situation z.1
      let tail := fixedIdealMemoryTranscript machine address last rest (!situation) x (z.2, z.1)
      (Fin.cons x tail.1, tail.2)

/-- The ideal observable transcript under the uniform valid pair law. -/
def FixedSimulationState.fixedIdealMemoryTranscriptLaw (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (address : Fin M → Fin N)
    (segments : List (List (Fin M))) (last : List (Fin M)) (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    FinDist (Option (MemoryTranscript S segments.length)) :=
  observe (state.idealPairLaw oracle h) (fun z =>
    some (fixedIdealMemoryTranscript machine address last segments state.situation state.memory z))

/-- The observable transcript of the modified simulator, including its
actual draws of all memory labels and its terminal sample. -/
def fixedModifiedMemoryTranscriptLaw (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) :
    FinDist (Option (MemoryTranscript S segments.length)) :=
  let E := executeFixedSimulation machine address oracle cutoff segments state
  observe (conditionalPairLaw E.rounds.law (fun w => fixedTerminalOutputLaw machine last address (E.final w)))
    (fun z => readMemoryTranscript z.1 z.2)

/-- With no remaining change of situation, the observable memory word
is empty and the terminal answer has its actual distribution. -/
theorem fixedModifiedMemoryTranscript_nil_expect (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (f : Option (MemoryTranscript S 0) → ℝ) :
    (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff [] last state).expect f =
      (fixedTerminalOutputLaw machine last address state).expect (fun y => f (y.map fun a => (Fin.elim0, a))) := by
  rw [fixedModifiedMemoryTranscriptLaw, observe_expect, conditionalPairLaw_expect]
  change (SimulationRounds.done : SimulationRounds (Fin (2 ^ S)) task.SimulationCellIndex 0).law.expect
    (fun _ => (fixedTerminalOutputLaw machine last address state).expect
      (fun y => f (y.map fun a => (Fin.elim0, a)))) = _
  exact FinDist.expect_const _ _

/-- The first real memory label is prefixed to each successful
continuation of the modified simulator. -/
theorem fixedModifiedMemoryTranscript_cons_expect (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (layers : List (Fin M)) (rest : List (List (Fin M)))
    (last : List (Fin M)) (state : Option (task.FixedSimulationState params S))
    (f : Option (MemoryTranscript S (rest.length + 1)) → ℝ) :
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff (layers :: rest) last state).expect f =
      (conditionalPairLaw K.message K.cell).expect (fun k =>
        (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff rest last
          (K.branch k.1 k.2).next).expect (fun y => f (prependMemory k.1 y))) := by
  intro K
  simp only [fixedModifiedMemoryTranscriptLaw, observe_expect, conditionalPairLaw_expect]
  let tail x j := executeFixedSimulation machine address oracle cutoff rest (K.branch x j).next
  change (SimulationRounds.round K.message K.cell (fun x j => (tail x j).rounds)).law.expect
    (fun w => (fixedTerminalOutputLaw machine last address ((tail w.1 w.2.1).final w.2.2)).expect
      (fun y => f (readMemoryTranscript w y))) = _
  rw [SimulationRounds.round_expect]
  simp only [readMemoryTranscript_cons]
  rfl

/-- The error budget for the modified simulation bounds every
([0,1])-valued payoff of all memories and the answer together. -/
theorem fixedModifiedMemoryTranscript_expect_gap_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1)
    (segments : List (List (Fin M))) (last : List (Fin M))
    (f : Option (MemoryTranscript S segments.length) → ℝ) (hf₀ : ∀ y, 0 ≤ f y) (hf₁ : ∀ y, f y ≤ 1)
    (state : task.FixedSimulationState params S) (h : state.agreesOffFree oracle)
    (hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff segments last (some state)).expect f -
      (state.fixedIdealMemoryTranscriptLaw machine address segments last oracle hv).expect f ≤
      (segments.length : ℝ) * (2 * (2 : ℝ) ^ (-params.γ * b) + cutoff) +
        (2 : ℝ) ^ (-params.γ * b) := by
  let θ := (2 : ℝ) ^ (-params.γ * b)
  let ε := 2 * θ + cutoff
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  induction segments generalizing state with
  | nil =>
    rw [fixedModifiedMemoryTranscript_nil_expect, FixedSimulationState.fixedIdealMemoryTranscriptLaw]
    let read := fun table : task.SideTable =>
      some ((Fin.elim0 : Fin 0 → Fin (2 ^ S)),
        machine.answer (machine.runFixedSituation last state.memory address state.situation table))
    let p := uniformOnSupport state.active state.active_nonempty
    let q := state.idealPairLaw oracle hv
    simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    change (fixedTerminalOutputLaw machine last address (some state)).expect
      (fun y => f (y.map fun a => (Fin.elim0, a))) -
      (observe q (read ∘ Prod.fst)).expect f ≤ θ
    rw [fixedTerminalOutputLaw, ← observe_comp_readout q Prod.fst read, observe_expect, observe_expect]
    obtain ⟨_, hTV⟩ := state.idealActiveLaw_tv_le oracle h params.γ
      params.gamma_pos.le params.marginal_density_budget
    exact (bounded_expect_gap_le_tv p (state.idealActiveLaw oracle hv) (f ∘ read)
      (fun a => hf₀ (read a)) (fun a => hf₁ (read a))).trans hTV
  | cons layers rest ih =>
    let J := state.segmentCoupling machine layers address oracle hv
    let bad := state.segmentCouplingBad machine layers address cutoff
    let fTail (x : Fin (2 ^ S)) (z : Option (MemoryTranscript S rest.length)) := f (prependMemory x z)
    let future := fun label : Option (Fin (2 ^ S) × task.SimulationCellIndex) =>
      (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff rest last
        (label.bind fun k => (state.uncappedBranch machine layers address oracle cutoff k.1 k.2).next)).expect
        (fTail ((label.map Prod.fst).getD (zeroMemory S)))
    let nextCost := fun x z => fTail x (some (fixedIdealMemoryTranscript machine address last rest
      (!state.situation) x z))
    let g := fun z : task.SideTable × task.SideTable =>
      nextCost (machine.runFixedSituation layers state.memory address state.situation z.1) (z.2, z.1)
    let d := (rest.length : ℝ) * ε + θ
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hfuture (a : Option (Fin (2 ^ S) × task.SimulationCellIndex)) : future a ≤ 1 := by
      dsimp only [future]
      let L := fixedModifiedMemoryTranscriptLaw machine address oracle cutoff rest last
        (a.bind fun k => (state.uncappedBranch machine layers address oracle cutoff k.1 k.2).next)
      change L.expect _ ≤ 1
      rw [FinDist.expect, ← L.sum_one]
      exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (L.nonneg y) (hf₁ _)
    have hleft : (observe J Prod.fst).expect future =
        (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff (layers :: rest) last (some state)).expect f := by
      dsimp only [J]
      rw [FixedSimulationState.segmentCoupling, readoutCoupling_observe_fst, observe_expect,
        fixedModifiedMemoryTranscript_cons_expect]
      rfl
    have hright : (observe J Prod.snd).expect g =
        (state.fixedIdealMemoryTranscriptLaw machine address (layers :: rest) last oracle hv).expect f := by
      dsimp only [J]
      rw [FixedSimulationState.segmentCoupling, readoutCoupling_observe_snd,
        FixedSimulationState.fixedIdealMemoryTranscriptLaw, observe_expect]
      rfl
    have hbad : eventMass J bad ≤ ε := by
      obtain ⟨_, hm⟩ := state.segmentCoupling_bad_le_of_agreesOffFree machine layers address oracle
        h cutoff hcutoff hunit
      refine (le_of_eq ?_).trans hm
      unfold eventMass
      apply Finset.sum_congr
      · apply Finset.filter_congr
        intro z _
        obtain ⟨label, pair⟩ := z
        cases label <;> rfl
      · intro z _
        rfl
    have ht (x : Fin (2 ^ S)) (k : task.SimulationCellIndex) (next : task.FixedSimulationState params S)
        (he : (state.uncappedBranch machine layers address oracle cutoff x k).next = some next)
        (ha : next.agreesOffFree oracle) (hs : next.situation = !state.situation)
        (hm : next.memory = x) (hn : (task.orientedRectangle next.situation oracle next.active next.inactive).Nonempty) :
        future (some (x, k)) - (next.idealPairLaw oracle hn).expect (nextCost x) ≤ d := by
      have hh := ih (fTail x) (fun z => hf₀ _) (fun z => hf₁ _) next ha hn
      rw [FixedSimulationState.fixedIdealMemoryTranscriptLaw, observe_expect, hs, hm] at hh
      change (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff rest last
        (state.uncappedBranch machine layers address oracle cutoff x k).next).expect (fTail x) - _ ≤ d
      rw [he]
      exact hh
    have hstep := coupling_expect_gap_le J future g bad d hd hfuture (fun z => hf₀ _)
      (state.segmentCoupling_continuing_cost_le machine address oracle cutoff layers h hv future nextCost d ht)
    rw [hleft, hright] at hstep
    refine hstep.trans (le_trans (add_le_add hbad le_rfl) (le_of_eq ?_))
    change ε + ((rest.length : ℝ) * ε + θ) = ((layers :: rest).length : ℝ) * ε + θ
    simp only [List.length_cons, Nat.cast_succ]
    ring

/-- The modified simulator is close to the ideal full memory and
answer transcript under the fixed-record error budget. -/
theorem fixedModifiedMemoryTranscript_tv_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1)
    (segments : List (List (Fin M))) (last : List (Fin M))
    (state : task.FixedSimulationState params S) (h : state.agreesOffFree oracle)
    (hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    tvDist (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff segments last (some state))
      (state.fixedIdealMemoryTranscriptLaw machine address segments last oracle hv) ≤
      (segments.length : ℝ) * (2 * (2 : ℝ) ^ (-params.γ * b) + cutoff) +
        (2 : ℝ) ^ (-params.γ * b) := by
  let p := fixedModifiedMemoryTranscriptLaw machine address oracle cutoff segments last (some state)
  let q := state.fixedIdealMemoryTranscriptLaw machine address segments last oracle hv
  let f (y : Option (MemoryTranscript S segments.length)) : ℝ := if q.prob y ≤ p.prob y then 1 else 0
  have hf₀ (y : Option (MemoryTranscript S segments.length)) : 0 ≤ f y := by dsimp only [f]; split <;> norm_num
  have hf₁ (y : Option (MemoryTranscript S segments.length)) : f y ≤ 1 := by dsimp only [f]; split <;> norm_num
  have he (r : FinDist (Option (MemoryTranscript S segments.length))) :
      r.expect f = sideEventMass r (fun y => q.prob y ≤ p.prob y) := by
    simp only [FinDist.expect, f, mul_ite, mul_one, mul_zero, sideEventMass]
  change tvDist p q ≤ _
  rw [tvDist_positive_event, ← he p, ← he q]
  exact fixedModifiedMemoryTranscript_expect_gap_le
    machine address oracle cutoff hcutoff hunit segments last f hf₀ hf₁ state h hv

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
