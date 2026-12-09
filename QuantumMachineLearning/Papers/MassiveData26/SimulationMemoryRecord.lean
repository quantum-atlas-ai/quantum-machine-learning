module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationMemoryTranscript
public import QuantumMachineLearning.Papers.MassiveData26.SimulationQueryTree

/-!

# The learner's memory transcript and finite-record averaging

The actual branching-program transcript is sampled using the original
NOPE data law. For each fixed situation and address record, the capped
simulator's readout approximates that transcript before averaging over
records and randomized learner seeds.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Run the branching program on its actual samples, recording the
state after each nonterminal segment and the answer after the last. -/
def Machine.recordedMemoryTranscript (machine : task.Machine M S) (inputs : Fin M → task.Sample)
    (last : List (Fin M)) :
    (segments : List (List (Fin M))) → Fin (2 ^ S) → MemoryTranscript S segments.length
  | [], memory => (Fin.elim0, machine.answer (last.foldl (fun x i => machine.next i x (inputs i)) memory))
  | layers :: rest, memory =>
    let x := layers.foldl (fun x i => machine.next i x (inputs i)) memory
    let tail := machine.recordedMemoryTranscript inputs last rest x
    (Fin.cons x tail.1, tail.2)

/-- The answer of the segmented transcript equals the final answer
after running the concatenated sequence of steps. -/
theorem Machine.recordedMemoryTranscript_answer (machine : task.Machine M S) (inputs : Fin M → task.Sample)
    (segments : List (List (Fin M))) (last : List (Fin M)) (memory : Fin (2 ^ S)) :
    (machine.recordedMemoryTranscript inputs last segments memory).2 =
      machine.answer ((segments.flatten ++ last).foldl (fun x i => machine.next i x (inputs i)) memory) := by
  induction segments generalizing memory with
  | nil => rfl
  | cons layers rest ih =>
    simp only [Machine.recordedMemoryTranscript, List.flatten_cons, List.append_assoc, List.foldl_append]
    simpa only [List.foldl_append] using ih _

/-- The ideal trace is the actual trace on samples from the one
encoded pair, including the memory at every change of situation. -/
theorem fixedIdealMemoryTranscript_eq_recorded (machine : task.Machine M S)
    {o : task.Oracle} (draw : task.SampledData o M) (segments : List (List (Fin M)))
    (last : List (Fin M)) (situation : Bool) (memory : Fin (2 ^ S))
    (h : SegmentsRespect draw.situation.val last segments situation) :
    fixedIdealMemoryTranscript machine draw.address last segments situation memory
        (draw.encoding.val situation, draw.encoding.val (!situation)) =
      machine.recordedMemoryTranscript (task.transcript draw) last segments memory := by
  induction segments generalizing situation memory with
  | nil =>
    simp only [fixedIdealMemoryTranscript, Machine.recordedMemoryTranscript]
    rw [machine.runFixedSituation_eq draw last memory situation h]
  | cons layers rest ih =>
    obtain ⟨hfirst, hrest⟩ := h
    simp only [fixedIdealMemoryTranscript, Machine.recordedMemoryTranscript]
    rw [machine.runFixedSituation_eq draw layers memory situation hfirst]
    have he := ih (!situation) (layers.foldl (fun x i => machine.next i x (task.transcript draw i)) memory) hrest
    rw [Bool.not_not] at he
    rw [he]

/-- The ideal uniform valid rectangle gives the learner's complete
transcript on the genuine data conditional on the record. -/
theorem initialFixedIdealMemoryTranscript_eq_model (machine : task.Machine M S)
    (o : task.Oracle) (address : Fin M → Fin N) (α : task.BlockSituation M)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool)
    (h : SegmentsRespect α.val last segments situation) :
    let state := initialFixedSimulationState (params := params) situation machine.initial
    state.fixedIdealMemoryTranscriptLaw machine address segments last o.val
      (initialFixedSimulationState_valid_nonempty situation machine.initial o.val) =
      observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
        some (machine.recordedMemoryTranscript (task.transcript ⟨Y, address, α⟩) last segments machine.initial)) := by
  intro state
  let e := initialOrientedEncodingEquiv (task := task) o situation
  have hp : observe (uniformLaw (task.EncodingFiber o)) (fun Y => (e Y).val) =
      state.idealPairLaw o.val (initialFixedSimulationState_valid_nonempty situation machine.initial o.val) :=
    observe_uniform_equiv_support _ _ e
  rw [FixedSimulationState.fixedIdealMemoryTranscriptLaw, ← hp, observe_comp_readout]
  congr 1
  funext Y
  exact congrArg some (fixedIdealMemoryTranscript_eq_recorded machine ⟨Y, address, α⟩ segments last situation _ h)

/-- The two caps add at most their stopping probability to the error
in the distribution of the whole transcript. -/
theorem fixedCappedMemoryTranscript_tv_le_modified (machine : task.Machine M S)
    (address : Fin M → Fin N) (oracle : Fin N → Bool) (cutoff floor : ℝ)
    (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) :
    let E := executeFixedSimulation machine address oracle cutoff segments state
    let C := fixedSimulationCap machine address oracle cutoff floor segments state incoming budget
    tvDist (fixedCappedReadoutLaw machine address oracle cutoff floor segments last state incoming budget
        (none : Option (MemoryTranscript S segments.length)) readMemoryTranscript)
      (fixedModifiedMemoryTranscriptLaw machine address oracle cutoff segments last state) ≤
      eventMass E.rounds.law (fun w => C.stopped w = true) := by
  intro E C
  let terminal := fun w => fixedTerminalOutputLaw machine last address (E.final w)
  let p := conditionalPairLaw E.rounds.law terminal
  change tvDist (observe p (fun z => if C.stopped z.1 then none else readMemoryTranscript z.1 z.2))
    (observe p (fun z => readMemoryTranscript z.1 z.2)) ≤ _
  refine (observe_tv_le_event p _ _ (fun z => C.stopped z.1 = true)
    (fun z hz => ite_eq_right hz)).trans_eq ?_
  exact conditionalPairLaw_event_fst E.rounds.law terminal (fun w => C.stopped w = true)

/-- The actual capped simulator compares to the genuine distribution
of the entire memory and answer transcript on each sampled record. -/
theorem sourceFixedCappedMemoryTranscript_tv_le_model (machine : task.Machine M S)
    (o : task.Oracle) (address : Fin M → Fin N) (α : task.BlockSituation M)
    (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool)
    (h : SegmentsRespect α.val last segments situation)
    (hsegments : segments.length + 1 ≤ 2 * N * b)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) :
    let state := initialFixedSimulationState (params := params) situation machine.initial
    let cutoff := simulationSuffixCutoff N b η
    let floor := ((2 : ℝ) ^ (segments.length * S + b))⁻¹
    let budget := simulationQueryCap η b segments.length S
    tvDist (fixedCappedReadoutLaw machine address o.val cutoff floor segments last (some state) 1 budget
        (none : Option (MemoryTranscript S segments.length)) readMemoryTranscript)
      (observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
        some (machine.recordedMemoryTranscript (task.transcript ⟨Y, address, α⟩) last segments machine.initial)))
      ≤ (2 : ℝ) ^ (-η * b / 8) := by
  intro state cutoff floor budget
  let valid := initialFixedSimulationState_valid_nonempty (params := params) situation machine.initial o.val
  let p := fixedCappedReadoutLaw machine address o.val cutoff floor segments last (some state) 1 budget
    (none : Option (MemoryTranscript S segments.length)) readMemoryTranscript
  let q := fixedModifiedMemoryTranscriptLaw machine address o.val cutoff segments last (some state)
  let r := state.fixedIdealMemoryTranscriptLaw machine address segments last o.val valid
  have he := initialFixedIdealMemoryTranscript_eq_model (params := params) machine o address α
    segments last situation h
  change r = _ at he
  rw [← he]
  change tvDist p r ≤ _
  have hstop := fixedSimulationCap_stop_mass_le machine address o.val η hη hκ segments state
    (initialFixedSimulationState_deficiency (params := params) situation machine.initial).le
  have hcap : tvDist p q ≤ (2 : ℝ) ^ (-η * b / 8 - 1) :=
    ((fixedCappedMemoryTranscript_tv_le_modified machine address o.val cutoff floor segments last
      (some state) 1 budget).trans hstop).trans (params.cappedComparison_error_le hη₂)
  obtain ⟨hcut, hunit, herror⟩ :=
    simulationSuffixCutoff_round_error params η hη segments.length hsegments hlocal
  have hmod : tvDist q r ≤ (2 : ℝ) ^ (-η * b / 8 - 1) :=
    (fixedModifiedMemoryTranscript_tv_le machine address o.val cutoff hcut hunit segments last state
      (initialFixedSimulationState_agreesOffFree situation machine.initial o.val) valid).trans herror
  calc
    _ ≤ tvDist p q + tvDist q r := readout_tv_triangle p q r
    _ ≤ (2 : ℝ) ^ (-η * b / 8 - 1) + (2 : ℝ) ^ (-η * b / 8 - 1) := add_le_add hcap hmod
    _ = _ := by rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, add_halves]

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
