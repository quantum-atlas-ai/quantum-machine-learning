module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationCappedSemantics

/-!

# Compiling the capped simulator to bounded query trees

All local sampling is independent of the oracle until the selected
batch of free addresses is queried. At each answer word the compiler
samples the continuation for the corresponding updated state. The
remaining budget is part of the type of every resulting tree.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (independent)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace BoundedOracleTree

variable {σ Z : Type} [Fintype σ] [Fintype Z]

/-- Sample one continuation per possible batch answer and install the
ordered queries before the selected continuation. -/
def batchLaw {n budget : ℕ} (addresses : Fin n → σ) (h : n ≤ budget)
    (tail : (Fin n → Bool) → FinDist (BoundedOracleTree σ Z (budget - n))) :
    FinDist (BoundedOracleTree σ Z budget) :=
  observe (independent tail) (fun family => cast (Nat.sub_add_cancel h) (prependQueries n addresses family))

/-- Evaluating the batch law selects the marginal for the actual answer
word, with no dependence on the unselected continuations. -/
theorem observe_eval_batchLaw (o : σ → Bool) {n budget : ℕ} (addresses : Fin n → σ)
    (h : n ≤ budget) (tail : (Fin n → Bool) → FinDist (BoundedOracleTree σ Z (budget - n))) :
    observe (batchLaw addresses h tail) (eval o budget) =
      observe (tail (fun i => o (addresses i))) (eval o (budget - n)) := by
  rw [batchLaw, observe_comp_readout]
  have he : (eval (Z := Z) o budget ∘ fun family => cast (Nat.sub_add_cancel h) (prependQueries n addresses family)) =
      fun family => eval o (budget - n) (family (fun i => o (addresses i))) := by
    funext family
    rw [Function.comp_apply, eval_cast, eval_prependQueries]
  rw [he]
  calc
    _ = observe (observe (independent tail) (fun family => family (fun i => o (addresses i))))
        (eval o (budget - n)) := (observe_comp_readout _ _ _).symm
    _ = _ := by rw [observe_independent_at]

/-- Sampling a constant padded tree and evaluating it reproduces the
original output sample. -/
theorem observe_eval_constant [DecidableEq Z] (p : FinDist Z) (dummy : σ) (o : σ → Bool)
    (budget : ℕ) :
    observe (observe p (fun z => constant dummy z budget)) (eval o budget) = p := by
  apply finiteLaw_ext_of_expect
  intro f
  simp only [observe_expect, eval_constant]

end BoundedOracleTree

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

open BoundedOracleTree

/-- Fill a full oracle from the returned bits, with a fixed arbitrary
value outside the queried batch. -/
def completeBatch (I : Finset (Fin N)) (answers : Fin I.card → Bool) (i : Fin N) : Bool :=
  if hi : i ∈ I then answers ((queryEnumeration I).symm ⟨i, hi⟩) else false

/-- Completing the actual answers recovers all queried values. -/
theorem completeBatch_of_answers (I : Finset (Fin N)) (o : Fin N → Bool) (i : Fin N) (hi : i ∈ I) :
    completeBatch I (fun j => o (queryEnumeration I j).val) i = o i := by
  rw [completeBatch, dite_eq_left hi, Equiv.apply_symm_apply]

/-- The batch addresses can be obtained independently of the oracle. -/
theorem fixedSimulationKernel_queried_eq (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (cutoff : ℝ)
    (state : Option (task.FixedSimulationState params S)) (o o' : Fin N → Bool)
    (x : Fin (2 ^ S)) (j : task.SimulationCellIndex) :
    ((fixedSimulationKernel machine layers address o cutoff state).branch x j).queried =
      ((fixedSimulationKernel machine layers address o' cutoff state).branch x j).queried := by
  cases state with
  | none => rfl
  | some s => exact s.uncappedBranch_queried_eq machine layers address o o' cutoff x j

/-- The branch of the actual simulation kernel depends on the oracle
only through its indicated batch. -/
theorem fixedSimulationKernel_branch_eq_of_agree (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (cutoff : ℝ)
    (state : Option (task.FixedSimulationState params S)) (o o' : Fin N → Bool)
    (x : Fin (2 ^ S)) (j : task.SimulationCellIndex)
    (h : ∀ i ∈ ((fixedSimulationKernel machine layers address o cutoff state).branch x j).queried,
      o i = o' i) :
    (fixedSimulationKernel machine layers address o cutoff state).branch x j =
      (fixedSimulationKernel machine layers address o' cutoff state).branch x j := by
  cases state with
  | none => rfl
  | some s => exact s.uncappedBranch_eq_of_agree machine layers address o o' cutoff x j h

/-- Compile a capped simulator and its trace readout into finite
deterministic trees of the given depth, without accessing the oracle. -/
def compileFixedCappedReadoutTreeLaw {Z : Type} [Fintype Z]
    (machine : task.Machine M S) (address : Fin M → Fin N) (cutoff floor : ℝ)
    (last : List (Fin M)) (error : Z) :
    (segments : List (List (Fin M))) →
      (SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length → Option Bool → Z) →
      Option (task.FixedSimulationState params S) →
        ℝ → (budget : ℕ) → FinDist (BoundedOracleTree (Fin N) Z budget)
  | [], readout, state, _, budget =>
    observe (fixedTerminalOutputLaw machine last address state)
      (fun y => constant ⟨0, task.Npos⟩ (readout PUnit.unit y) budget)
  | layers :: rest, readout, state, incoming, budget =>
    let K := fixedSimulationKernel machine layers address (fun _ => false) cutoff state
    let stop := observe (pointLaw error) (fun y => constant ⟨0, task.Npos⟩ y budget)
    finiteMixtureLaw K.message (fun x =>
      let mass := incoming * K.message.prob x
      if mass < floor then stop
      else finiteMixtureLaw (K.cell x) (fun j =>
        let I := (K.branch x j).queried
        if h : I.card ≤ budget then
          batchLaw (fun i => (queryEnumeration I i).val) h (fun answers =>
            let next := ((fixedSimulationKernel machine layers address (completeBatch I answers) cutoff state).branch x j).next
            compileFixedCappedReadoutTreeLaw machine address cutoff floor last error rest
              (fun w => readout (x, j, w)) next mass (budget - I.card))
        else stop))

/-- The compiled tree realizes the capped distribution of the chosen
trace readout for each oracle. -/
theorem observe_eval_compileFixedCappedReadoutTreeLaw {Z : Type} [Fintype Z]
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff floor : ℝ) (last : List (Fin M)) (error : Z) (segments : List (List (Fin M)))
    (readout : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length → Option Bool → Z)
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) :
    observe (compileFixedCappedReadoutTreeLaw machine address cutoff floor last error
      segments readout state incoming budget) (eval oracle budget) =
      fixedCappedReadoutLaw machine address oracle cutoff floor segments last state incoming budget error readout := by
  induction segments generalizing state incoming budget with
  | nil =>
    apply finiteLaw_ext_of_expect
    intro f
    rw [compileFixedCappedReadoutTreeLaw, fixedCappedReadout_nil_expect]
    simp only [observe_expect, eval_constant]
    rfl
  | cons layers rest ih =>
    let K := fixedSimulationKernel machine layers address (fun _ => false) cutoff state
    let Ko := fixedSimulationKernel machine layers address oracle cutoff state
    have hm : K.message = Ko.message := by cases state <;> rfl
    have hcell : K.cell = Ko.cell := by cases state <;> rfl
    have hI (x : Fin (2 ^ S)) (j : task.SimulationCellIndex) :
        (K.branch x j).queried = (Ko.branch x j).queried :=
      fixedSimulationKernel_queried_eq machine layers address cutoff state _ oracle x j
    let stop : FinDist (BoundedOracleTree (Fin N) Z budget) :=
      observe (pointLaw error) (fun y => constant ⟨0, task.Npos⟩ y budget)
    have hstop : observe stop (eval oracle budget) = pointLaw error :=
      observe_eval_constant _ _ _ _
    apply finiteLaw_ext_of_expect
    intro f
    have hpoint : (pointLaw error).expect f = f error := by
      simp [FinDist.expect, pointLaw, uniformOnSupport]
    rw [fixedCappedReadout_cons_expect, compileFixedCappedReadoutTreeLaw, observe_finiteMixtureLaw,
      finiteMixtureLaw_expect]
    change K.message.expect _ = Ko.message.expect _
    rw [← hm]
    apply congrArg K.message.expect
    funext x
    let mass := incoming * K.message.prob x
    let branchLaw (j : task.SimulationCellIndex) :=
      let I := (K.branch x j).queried
      if h : I.card ≤ budget then
        batchLaw (fun i => (queryEnumeration I i).val) h (fun answers =>
          let next :=
            ((fixedSimulationKernel machine layers address (completeBatch I answers) cutoff state).branch x j).next
          compileFixedCappedReadoutTreeLaw machine address cutoff floor last error rest
            (fun w => readout (x, j, w)) next mass (budget - I.card))
      else stop
    change (observe (if mass < floor then stop else finiteMixtureLaw (K.cell x) branchLaw)
      (eval oracle budget)).expect f =
      if mass < floor then f error
      else (Ko.cell x).expect (fun j =>
        if budget < (Ko.branch x j).queried.card then f error
        else (fixedCappedReadoutLaw machine address oracle cutoff floor rest last
          (Ko.branch x j).next mass (budget - (Ko.branch x j).queried.card) error (fun w => readout (x, j, w))).expect f)
    by_cases hx : mass < floor
    · simp only [hx, ite_true, hstop, hpoint]
    · simp only [hx, ite_false]
      rw [observe_finiteMixtureLaw, finiteMixtureLaw_expect, ← hcell]
      apply congrArg (K.cell x).expect
      funext j
      let I := (K.branch x j).queried
      have hIeq : (Ko.branch x j).queried = I := (hI x j).symm
      rw [hIeq]
      dsimp only [branchLaw]
      by_cases hq : I.card ≤ budget
      · rw [dite_eq_left hq, ite_eq_right (not_lt.mpr hq), observe_eval_batchLaw]
        let completion := completeBatch I (fun i => oracle (queryEnumeration I i).val)
        have hbranch : (fixedSimulationKernel machine layers address completion cutoff state).branch x j =
            Ko.branch x j := by
          symm
          apply fixedSimulationKernel_branch_eq_of_agree
          intro i hi
          have hii : i ∈ I := hIeq ▸ hi
          exact (completeBatch_of_answers I oracle i hii).symm
        change (observe (compileFixedCappedReadoutTreeLaw machine address cutoff floor last error rest
            (fun w => readout (x, j, w))
          ((fixedSimulationKernel machine layers address completion cutoff state).branch x j).next
          mass (budget - I.card)) (eval oracle (budget - I.card))).expect f = _
        rw [hbranch, ih]
      · rw [dite_eq_right hq, ite_eq_left (lt_of_not_ge hq), hstop, hpoint]
/-- The original terminal Boolean compiler, using the readout that
discards every memory and partition index. -/
def compileFixedCappedTreeLaw (machine : task.Machine M S) (address : Fin M → Fin N)
    (cutoff floor : ℝ) (last : List (Fin M)) (segments : List (List (Fin M)))
    (state : Option (task.FixedSimulationState params S)) (incoming : ℝ) (budget : ℕ) :
    FinDist (BoundedOracleTree (Fin N) (Option Bool) budget) :=
  compileFixedCappedReadoutTreeLaw machine address cutoff floor last none segments (fun _ y => y)
    state incoming budget

/-- The compiler realizes the capped output law on every full oracle.
All uses of an oracle in the simulated update are replaced by the
answers returned by the tree. -/
theorem observe_eval_compileFixedCappedTreeLaw (machine : task.Machine M S)
    (address : Fin M → Fin N) (oracle : Fin N → Bool) (cutoff floor : ℝ)
    (last : List (Fin M)) (segments : List (List (Fin M))) (state : Option (task.FixedSimulationState params S))
    (incoming : ℝ) (budget : ℕ) :
    observe (compileFixedCappedTreeLaw machine address cutoff floor last segments state incoming budget)
      (eval oracle budget) =
      fixedCappedTerminalOutputLaw machine address oracle cutoff floor segments last state incoming budget := by
  rw [compileFixedCappedTreeLaw, observe_eval_compileFixedCappedReadoutTreeLaw,
    fixedCappedReadout_terminal_eq]

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
