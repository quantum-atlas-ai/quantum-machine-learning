module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationStopping

/-!

# The terminal learner output of the two fixed-address simulators

The final, unchanged-situation segment reads the current uniform active
support and applies the learner's terminal Boolean map. Its randomness
is shared on paths where both simulators reach that segment. An error
is represented by no Boolean output.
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

/-- A finite draw followed by a finite conditional draw. -/
def conditionalPairLaw {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : X → FinDist Y) : FinDist (X × Y) where
  prob z := p.prob z.1 * (q z.1).prob z.2
  nonneg z := mul_nonneg (p.nonneg z.1) ((q z.1).nonneg z.2)
  sum_one := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, (q _).sum_one, mul_one, p.sum_one]

theorem conditionalPairLaw_expect {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : X → FinDist Y) (f : X × Y → ℝ) :
    (conditionalPairLaw p q).expect f = p.expect (fun x => (q x).expect (fun y => f (x, y))) := by
  simp only [conditionalPairLaw, FinDist.expect, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_assoc _ _ _

theorem conditionalPairLaw_event_fst {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : X → FinDist Y) (bad : X → Prop) [DecidablePred bad] :
    eventMass (conditionalPairLaw p q) (fun z => bad z.1) = eventMass p bad := by
  simp only [eventMass, Finset.sum_filter, conditionalPairLaw, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : bad x
  · simp only [hx, ↓reduceIte, ← Finset.mul_sum, (q x).sum_one, mul_one]
  · simp [hx]

private theorem pointLaw_expect_output {Y : Type} [Fintype Y] (x : Y) (f : Y → ℝ) :
    (NOPE.pointLaw x).expect f = f x := by
  rw [FinDist.expect, Finset.sum_eq_single x]
  · simp [NOPE.pointLaw, uniformOnSupport]
  · intro y _ hy
    simp [NOPE.pointLaw, uniformOnSupport, hy]
  · exact fun h => (h (Finset.mem_univ _)).elim

namespace SimulationRounds.PrefixCut

variable {X J : Type} [Fintype X] [Fintype J]

/-- Padding the trace retains the fact that a cap was triggered. -/
theorem stopped_project {r : ℕ} {P : SimulationRounds X J r} (C : PrefixCut P)
    (x₀ : X) (j₀ : J) (w : SimulationTrace X J r) :
    C.stopped (C.project x₀ j₀ w) = C.stopped w := by
  induction C with
  | done => rfl
  | round stopMemory stopQuery tail ih =>
    obtain ⟨x, j, w⟩ := w
    cases hx : stopMemory x <;> cases hj : stopQuery x j <;> simp [project, stopped, hx, hj, ih]

/-- A simulator that reaches the end samples its terminal output there.
A cap-triggered halt returns the error symbol instead. -/
def withTerminalLaw {r : ℕ} {P : SimulationRounds X J r} {Z : Type} [Fintype Z]
    (C : PrefixCut P) (x₀ : X) (j₀ : J) (terminal : SimulationTrace X J r → FinDist Z) (err : Z) :
    FinDist (SimulationTrace X J r × Z) :=
  conditionalPairLaw (C.stoppedRounds x₀ j₀).law
    (fun w => if C.stopped w then NOPE.pointLaw err else terminal w)

/-- On paths stopped by a cap, both later trace entries and the terminal
answer are replaced. Otherwise the two executions use the same draw. -/
def projectWithTerminal {r : ℕ} {P : SimulationRounds X J r} {Z : Type}
    (C : PrefixCut P) (x₀ : X) (j₀ : J) (err : Z) (z : SimulationTrace X J r × Z) :
    SimulationTrace X J r × Z :=
  (C.project x₀ j₀ z.1, if C.stopped z.1 then err else z.2)

private theorem singleton_expect_output {Y : Type} [Fintype Y] [DecidableEq Y] (p : FinDist Y) (y : Y) :
    p.expect (fun z => if z = y then 1 else 0) = p.prob y := by
  rw [FinDist.expect, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The shared terminal draw has the actual capped law as its first
marginal, including the error on cap-triggered paths. -/
theorem withTerminalLaw_eq_observe {r : ℕ} {P : SimulationRounds X J r} {Z : Type} [Fintype Z]
    (C : PrefixCut P) (x₀ : X) (j₀ : J) (terminal : SimulationTrace X J r → FinDist Z) (err : Z) :
    C.withTerminalLaw x₀ j₀ terminal err =
      observe (conditionalPairLaw P.law terminal) (C.projectWithTerminal x₀ j₀ err) := by
  have he (f : SimulationTrace X J r × Z → ℝ) :
      (C.withTerminalLaw x₀ j₀ terminal err).expect f =
        (observe (conditionalPairLaw P.law terminal) (C.projectWithTerminal x₀ j₀ err)).expect f := by
    rw [withTerminalLaw, conditionalPairLaw_expect, C.stoppedRounds_expect, observe_expect,
      conditionalPairLaw_expect]
    apply Finset.sum_congr rfl
    intro w _
    apply congrArg (fun a => P.law.prob w * a)
    by_cases hs : C.stopped w = true
    · have ht : C.stopped (C.project x₀ j₀ w) = true := (C.stopped_project x₀ j₀ w).trans hs
      simp only [ht, ↓reduceIte, pointLaw_expect_output, projectWithTerminal, hs]
      rw [FinDist.expect, ← Finset.sum_mul, (terminal w).sum_one, one_mul]
    · have hfalse := Bool.eq_false_of_not_eq_true hs
      have hproject := C.project_eq_of_not_stopped x₀ j₀ w hfalse
      simp only [hproject, hfalse, Bool.false_eq_true, ↓reduceIte, projectWithTerminal]
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro z
  let f (y : SimulationTrace X J r × Z) := if y = z then (1 : ℝ) else 0
  calc
    _ = (C.withTerminalLaw x₀ j₀ terminal err).expect f := (singleton_expect_output _ z).symm
    _ = (observe (conditionalPairLaw P.law terminal) (C.projectWithTerminal x₀ j₀ err)).expect f := he f
    _ = _ := singleton_expect_output _ z

/-- Capping costs at most the probability of an added stop even when
the observed record includes the terminal random output. -/
theorem withTerminalLaw_tv_le {r : ℕ} {P : SimulationRounds X J r} {Z : Type} [Fintype Z]
    (C : PrefixCut P) (x₀ : X) (j₀ : J) (terminal : SimulationTrace X J r → FinDist Z) (err : Z) :
    tvDist (C.withTerminalLaw x₀ j₀ terminal err) (conditionalPairLaw P.law terminal) ≤
      eventMass P.law (fun w => C.stopped w = true) := by
  let p := conditionalPairLaw P.law terminal
  have hid : observe p id = p := by
    apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
    intro z
    rw [← singleton_expect_output _ z, ← singleton_expect_output _ z, observe_expect]
    rfl
  calc
    _ = tvDist (observe p (C.projectWithTerminal x₀ j₀ err)) (observe p id) := by
      rw [withTerminalLaw_eq_observe, hid]
    _ ≤ eventMass p (fun z => C.stopped z.1 = true) := by
      apply observe_tv_le_event
      intro z hz
      have hfalse := Bool.eq_false_of_not_eq_true hz
      have hproject := C.project_eq_of_not_stopped x₀ j₀ z.1 hfalse
      simp [projectWithTerminal, hfalse, hproject]
    _ = _ := conditionalPairLaw_event_fst P.law terminal (fun w => C.stopped w = true)

end SimulationRounds.PrefixCut

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

open SimulationRounds

/-- Lines 35–40 of Algorithm 3. A live terminal segment uses the active
table without another pruning or density-restoring step. -/
def fixedTerminalOutputLaw (machine : task.Machine M S)
    (last : List (Fin M)) (address : Fin M → Fin N) :
    Option (task.FixedSimulationState params S) → FinDist (Option Bool)
  | none => pointLaw none
  | some state =>
      observe (uniformOnSupport state.active state.active_nonempty) (fun table =>
        some (machine.answer (machine.runFixedSituation last state.memory address state.situation table)))

/-- The first comparison in E.3.3 with the terminal learner output
attached. Only the comparison of the modified simulator to the ideal
learner requires the separate per-segment posterior coupling. -/
theorem fixedCappedSimulation_terminal_tv_le (machine : task.Machine M S)
    (address : Fin M → Fin N) (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (last : List (Fin M))
    (state : task.FixedSimulationState params S) (h₀ : fixedSimulationDeficiency (some state) ≤ 0) :
    let cutoff := simulationSuffixCutoff N b η
    let E := executeFixedSimulation machine address oracle cutoff segments (some state)
    let C := fixedSimulationCap machine address oracle cutoff ((2 : ℝ) ^ (segments.length * S + b))⁻¹
      segments (some state) 1 (simulationQueryCap η b segments.length S)
    let terminal := fun w => fixedTerminalOutputLaw machine last address (E.final w)
    tvDist (C.withTerminalLaw (zeroMemory S) (zeroCell task) terminal none)
      (conditionalPairLaw E.rounds.law terminal) ≤ 2 * ((2 : ℝ) ^ b)⁻¹ := by
  intro cutoff E C terminal
  exact (C.withTerminalLaw_tv_le (zeroMemory S) (zeroCell task) terminal none).trans
    (fixedSimulationCap_stop_mass_le machine address oracle η hη hκ segments state h₀)

/-- The first comparison of E.3.3 from the paper's initial rectangle,
with the final Boolean included and the tolerance from (470). -/
theorem initialFixedCappedSimulation_terminal_tv_le (machine : task.Machine M S)
    (address : Fin M → Fin N) (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool) (start : Fin (2 ^ S)) :
    let state := initialFixedSimulationState (params := params) situation start
    let cutoff := simulationSuffixCutoff N b η
    let E := executeFixedSimulation machine address oracle cutoff segments (some state)
    let C := fixedSimulationCap machine address oracle cutoff ((2 : ℝ) ^ (segments.length * S + b))⁻¹
      segments (some state) 1 (simulationQueryCap η b segments.length S)
    let terminal := fun w => fixedTerminalOutputLaw machine last address (E.final w)
    tvDist (C.withTerminalLaw (zeroMemory S) (zeroCell task) terminal none)
      (conditionalPairLaw E.rounds.law terminal) ≤ (2 : ℝ) ^ (-η * b / 8 - 1) := by
  intro state cutoff E C terminal
  exact (fixedCappedSimulation_terminal_tv_le machine address oracle η hη hκ segments last state
    (initialFixedSimulationState_deficiency (params := params) situation start).le).trans
    (params.cappedComparison_error_le hη₂)

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
