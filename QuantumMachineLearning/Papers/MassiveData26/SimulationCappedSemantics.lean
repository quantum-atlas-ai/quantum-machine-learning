module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationBoundedTrees

/-!

# One-step semantics for the actual capped simulation

The output law samples the memory label, runs the memory stop, samples
a cell, runs the query stop, then continues at the actual updated state.
This interface follows from the existing stopped transcript law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

open SimulationRounds

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Apply an observable readout to the internal trace and final sample,
returning the chosen error value when a cap triggers. -/
def fixedCappedReadoutLaw {Z : Type} [Fintype Z]
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff floor : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ)
    (error : Z) (readout : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length → Option Bool → Z) :
    FinDist Z :=
  let E := executeFixedSimulation machine address oracle cutoff segments state
  let C := fixedSimulationCap machine address oracle cutoff floor segments state incoming budget
  observe (conditionalPairLaw E.rounds.law (fun w => fixedTerminalOutputLaw machine last address (E.final w)))
    (fun z => if C.stopped z.1 then error else readout z.1 z.2)

/-- Changing the observable output commutes with the cap and its error value. -/
theorem observe_fixedCappedReadoutLaw {Z Y : Type} [Fintype Z] [Fintype Y]
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff floor : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ)
    (error : Z) (readout : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length → Option Bool → Z)
    (map : Z → Y) :
    observe (fixedCappedReadoutLaw machine address oracle cutoff floor segments last state incoming budget
      error readout) map =
      fixedCappedReadoutLaw machine address oracle cutoff floor segments last state incoming budget
        (map error) (fun w y => map (readout w y)) := by
  rw [fixedCappedReadoutLaw, observe_comp_readout, fixedCappedReadoutLaw]
  congr 1
  funext z
  exact apply_ite map _ _ _

/-- The stopped trace determines the expectation of every bounded-type readout. -/
theorem fixedCappedReadout_expect {Z : Type} [Fintype Z]
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff floor : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ)
    (error : Z) (readout : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length → Option Bool → Z)
    (f : Z → ℝ) :
    let E := executeFixedSimulation machine address oracle cutoff segments state
    let C := fixedSimulationCap machine address oracle cutoff floor segments state incoming budget
    (fixedCappedReadoutLaw machine address oracle cutoff floor segments last state incoming budget
      error readout).expect f =
      E.rounds.law.expect (fun w => if C.stopped w then f error
        else (fixedTerminalOutputLaw machine last address (E.final w)).expect (fun y => f (readout w y))) := by
  intro E C
  rw [fixedCappedReadoutLaw, observe_expect, conditionalPairLaw_expect]
  apply congrArg E.rounds.law.expect
  funext w
  change (fixedTerminalOutputLaw machine last address (E.final w)).expect
    (fun y => f (if C.stopped w then error else readout w y)) = _
  cases C.stopped w
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, FinDist.expect_const]

/-- With an empty trace the readout only consumes the terminal sample. -/
theorem fixedCappedReadout_nil_expect {Z : Type} [Fintype Z]
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff floor : ℝ) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ)
    (error : Z) (readout : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex 0 → Option Bool → Z)
    (f : Z → ℝ) :
    (fixedCappedReadoutLaw machine address oracle cutoff floor [] last state incoming budget
      error readout).expect f =
      (fixedTerminalOutputLaw machine last address state).expect (f ∘ readout PUnit.unit) := by
  rw [fixedCappedReadout_expect]
  have he : (fun w : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex 0 =>
      (fixedTerminalOutputLaw machine last address state).expect (fun y => f (readout w y))) =
        fun _ => (fixedTerminalOutputLaw machine last address state).expect (f ∘ readout PUnit.unit) := by
    funext w
    cases w
    rfl
  change (SimulationRounds.done : SimulationRounds (Fin (2 ^ S)) task.SimulationCellIndex 0).law.expect
    (fun w => (fixedTerminalOutputLaw machine last address state).expect (fun y => f (readout w y))) = _
  rw [he, FinDist.expect_const]

/-- A readout of the capped simulation uses the actual memory and
cell at this round, and then consumes the remaining trace. -/
theorem fixedCappedReadout_cons_expect {Z : Type} [Fintype Z]
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff floor : ℝ) (layers : List (Fin M)) (rest : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ)
    (error : Z)
    (readout : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex (rest.length + 1) → Option Bool → Z)
    (f : Z → ℝ) :
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    (fixedCappedReadoutLaw machine address oracle cutoff floor (layers :: rest) last state incoming budget
      error readout).expect f =
      K.message.expect (fun x =>
        if incoming * K.message.prob x < floor then f error
        else (K.cell x).expect (fun j =>
          if budget < (K.branch x j).queried.card then f error
          else (fixedCappedReadoutLaw machine address oracle cutoff floor rest last (K.branch x j).next
            (incoming * K.message.prob x) (budget - (K.branch x j).queried.card)
            error (fun w => readout (x, j, w))).expect f)) := by
  intro K
  rw [fixedCappedReadout_expect]
  let tail x j := executeFixedSimulation machine address oracle cutoff rest (K.branch x j).next
  let cut := fixedSimulationCap machine address oracle cutoff floor (layers :: rest) state incoming budget
  change (SimulationRounds.round K.message K.cell (fun x j => (tail x j).rounds)).law.expect
    (fun w => if cut.stopped w then f error
      else (fixedTerminalOutputLaw machine last address ((tail w.1 w.2.1).final w.2.2)).expect (fun y => f (readout w y))) = _
  rw [SimulationRounds.round_expect]
  change (∑ x, K.message.prob x * _) = ∑ x, K.message.prob x * _
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg (fun v => K.message.prob x * v)
  have hcut (j : task.SimulationCellIndex)
      (w : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex rest.length) :
      cut.stopped (x, j, w) = (decide (incoming * K.message.prob x < floor) ||
        decide (budget < (K.branch x j).queried.card) ||
        (fixedSimulationCap machine address oracle cutoff floor rest (K.branch x j).next
          (incoming * K.message.prob x) (budget - (K.branch x j).queried.card)).stopped w) := rfl
  by_cases hx : incoming * K.message.prob x < floor
  · rw [ite_eq_left hx]
    simp only [hcut, hx, decide_true, Bool.true_or, ite_true, FinDist.expect_const,
      ← Finset.sum_mul, (K.cell x).sum_one, one_mul]
  · rw [ite_eq_right hx]
    change (∑ j, (K.cell x).prob j * _) = ∑ j, (K.cell x).prob j * _
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun v => (K.cell x).prob j * v)
    by_cases hj : budget < (K.branch x j).queried.card
    · rw [ite_eq_left hj]
      simp only [hcut, hx, hj, decide_true, decide_false, Bool.false_or, Bool.true_or,
        ite_true, FinDist.expect_const]
    · rw [ite_eq_right hj, fixedCappedReadout_expect]
      simp only [hcut, hx, hj, decide_false, Bool.false_or, tail]

/-- The terminal result of the actual capped transcript, starting with
the given remaining budget and incoming message probability. -/
def fixedCappedTerminalOutputLaw (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) : FinDist (Option Bool) :=
  let E := executeFixedSimulation machine address oracle cutoff segments state
  let C := fixedSimulationCap machine address oracle cutoff floor segments state incoming budget
  observe (C.withTerminalLaw (zeroMemory S) (zeroCell task)
    (fun w => fixedTerminalOutputLaw machine last address (E.final w)) none) Prod.snd

/-- The capped payoff agrees with the full trace payoff up to the first
stop, where the simulator returns the error result. -/
theorem fixedCappedTerminalOutput_expect (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) (f : Option Bool → ℝ) :
    let E := executeFixedSimulation machine address oracle cutoff segments state
    let C := fixedSimulationCap machine address oracle cutoff floor segments state incoming budget
    (fixedCappedTerminalOutputLaw machine address oracle cutoff floor segments last state incoming budget).expect f =
      E.rounds.law.expect (fun w =>
        if C.stopped w then f none else (fixedTerminalOutputLaw machine last address (E.final w)).expect f) := by
  intro E C
  rw [fixedCappedTerminalOutputLaw, PrefixCut.withTerminalLaw_eq_observe,
    observe_expect, observe_expect, conditionalPairLaw_expect]
  apply congrArg E.rounds.law.expect
  funext w
  change (fixedTerminalOutputLaw machine last address (E.final w)).expect
    (fun y => f (if C.stopped w then none else y)) = _
  cases C.stopped w
  · simp only [Bool.false_eq_true, ite_false]
  · simp only [ite_true, FinDist.expect_const]

/-- With no internal rounds left, only the terminal sample is drawn. -/
theorem fixedCappedTerminalOutput_nil (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) :
    fixedCappedTerminalOutputLaw machine address oracle cutoff floor [] last state incoming budget =
      fixedTerminalOutputLaw machine last address state := by
  apply finiteLaw_ext_of_expect
  intro f
  rw [fixedCappedTerminalOutput_expect]
  change (SimulationRounds.done : SimulationRounds (Fin (2 ^ S)) task.SimulationCellIndex 0).law.expect
    (fun _ => (fixedTerminalOutputLaw machine last address state).expect f) = _
  exact FinDist.expect_const _ _

/-- Discarding the readout's internal trace gives the original terminal law. -/
theorem fixedCappedReadout_terminal_eq (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) :
    fixedCappedReadoutLaw machine address oracle cutoff floor segments last state incoming budget
        (none : Option Bool) (fun _ y => y) =
      fixedCappedTerminalOutputLaw machine address oracle cutoff floor segments last state incoming budget := by
  apply finiteLaw_ext_of_expect
  intro f
  rw [fixedCappedReadout_expect, fixedCappedTerminalOutput_expect]

/-- The actual capped law performs the two checks in their original order.
In the query check the new set of addresses is counted before its answers
can influence the next state. -/
theorem fixedCappedTerminalOutput_cons_expect (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff floor : ℝ)
    (layers : List (Fin M)) (rest : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ)
    (f : Option Bool → ℝ) :
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    (fixedCappedTerminalOutputLaw machine address oracle cutoff floor (layers :: rest) last
      state incoming budget).expect f =
      K.message.expect (fun x =>
        if incoming * K.message.prob x < floor then f none
        else (K.cell x).expect (fun j =>
          if budget < (K.branch x j).queried.card then f none
          else (fixedCappedTerminalOutputLaw machine address oracle cutoff floor rest last
            (K.branch x j).next (incoming * K.message.prob x) (budget - (K.branch x j).queried.card)).expect f)) := by
  simp only [← fixedCappedReadout_terminal_eq]
  exact fixedCappedReadout_cons_expect machine address oracle cutoff floor layers rest last state incoming
    budget none (fun _ y => y) f

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
