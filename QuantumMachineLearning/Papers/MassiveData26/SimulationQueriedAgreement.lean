module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationIdealMarginal

/-!

# Agreement on all queried coordinates

Every pair in a live simulator rectangle encodes the correct answers
outside its free set. The invariant reduces validity of a candidate
pair to its output on the free coordinates, as required by E.19.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open scoped Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- The current rectangle encodes the oracle at every coordinate the
simulator has already fixed. -/
def FixedSimulationState.agreesOffFree (state : task.FixedSimulationState params S)
    (oracle : Fin N → Bool) : Prop :=
  ∀ a ∈ state.active, ∀ d ∈ state.inactive, ∀ i ∉ state.free,
    (if state.situation then task.encoding (d i) (a i)
      else task.encoding (a i) (d i)) = oracle i

/-- The initial unrestricted rectangle has no fixed coordinates. -/
theorem initialFixedSimulationState_agreesOffFree (situation : Bool) (start : Fin (2 ^ S))
    (oracle : Fin N → Bool) :
    (initialFixedSimulationState (params := params) situation start).agreesOffFree oracle := by
  intro a ha d hd i hi
  exact (hi (Finset.mem_univ i)).elim

/-- The unrestricted rectangle contains an encoding of every oracle. -/
theorem initialFixedSimulationState_valid_nonempty (situation : Bool) (start : Fin (2 ^ S))
    (oracle : Fin N → Bool) :
    let state := initialFixedSimulationState (params := params) situation start
    (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty := by
  intro state
  obtain ⟨Y, hY⟩ := task.encoding_nonempty oracle
  refine ⟨(Y situation, Y (!situation)), mem_orientedRectangle.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
  cases situation <;> simpa only [state, initialFixedSimulationState, matchesOracle, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true] using hY

/-- The actual query record characterizes validity on a live rectangle
because every omitted answer has been enforced already. -/
theorem FixedSimulationState.matchesOracle_iff_freeRecord (state : task.FixedSimulationState params S)
    (oracle : Fin N → Bool) (h : state.agreesOffFree oracle)
    {a d : task.SideTable} (ha : a ∈ state.active) (hd : d ∈ state.inactive) :
    task.matchesOracle state.situation oracle a d ↔
      task.queryRecord state.situation state.free a d = fun j => oracle (queryEnumeration state.free j).val := by
  constructor
  · intro hm
    funext j
    exact hm (queryEnumeration state.free j).val
  · intro hm i
    by_cases hi : i ∈ state.free
    · have hk := congrFun hm ((queryEnumeration state.free).symm ⟨i, hi⟩)
      simpa only [queryRecord, Equiv.apply_symm_apply] using hk
    · exact h a ha d hd i hi

/-- Selecting a cell and imposing the oracle answers preserves agreement
on all fixed coordinates, including the newly queried ones. -/
theorem FixedSimulationState.updateAfterCell_agreesOffFree (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (h : state.agreesOffFree oracle)
    (x : Fin (2 ^ S)) (hp : 0 < (state.messageLaw machine layers address).prob x)
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
    ∀ next, (state.updateAfterCell machine layers address oracle x hp j).next = some next →
      next.agreesOffFree oracle := by
  intro next hn
  let actual := (state.updateAfterCell machine layers address oracle x hp j).next.getD state
  have he : actual = next := by
    dsimp only [actual]
    rw [hn]
    all_goals rfl
  rw [← he]
  let D := state.observedSupport machine layers address x
  let P := state.observedPartition machine layers address x
  let cell := P.selectCell j
  let J := liftFixedCoordinates state.free cell.part.fixed
  let values := fillFreeTable state.free cell.part.value (fun _ _ => false)
  let U := liftTableSupport state.free D cell.suffix
  let C := densityFiber U J values
  let R := task.restrictQueriedValues state.situation J values oracle state.inactive
  intro d hd a ha i hi
  change d ∈ R at hd
  change a ∈ C at ha
  change i ∉ state.free \ J at hi
  change (if !state.situation then task.encoding (a i) (d i)
    else task.encoding (d i) (a i)) = oracle i
  have hsame : (if !state.situation then task.encoding (a i) (d i)
    else task.encoding (d i) (a i)) =
      (if state.situation then task.encoding (d i) (a i) else task.encoding (a i) (d i)) := by
    cases state.situation <;> rfl
  rw [hsame]
  obtain ⟨hdold, hanswer⟩ := Finset.mem_filter.mp hd
  obtain ⟨haU, hfixed⟩ := mem_densityFiber.mp ha
  by_cases hj : i ∈ J
  · simpa only [hfixed i hj] using hanswer i hj
  · have hfree : i ∉ state.free := fun hf => hi (Finset.mem_sdiff.mpr ⟨hf, hj⟩)
    have haD : a ∈ D := (mem_liftTableSupport.mp haU).1
    have hap : a ∈ state.pruned := (Finset.mem_filter.mp haD).1
    exact h a (Finset.mem_filter.mp hap).1 d hdold i hfree

/-- A live result of the modified simulation kernel inherits the fixed
answers of its starting state. -/
theorem FixedSimulationState.uncappedBranch_agreesOffFree (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (h : state.agreesOffFree oracle)
    (cutoff : ℝ) (x : Fin (2 ^ S)) (j : task.SimulationCellIndex)
    (next : task.FixedSimulationState params S)
    (hn : (state.uncappedBranch machine layers address oracle cutoff x j).next = some next) :
    next.agreesOffFree oracle := by
  unfold FixedSimulationState.uncappedBranch at hn
  split at hn
  · rename_i hp
    split at hn
    · rename_i hj
      split at hn
      · exact state.updateAfterCell_agreesOffFree machine layers address oracle h x hp ⟨j.val, hj⟩ next hn
      · cases hn
    · cases hn
  · cases hn

/-- Agreement on fixed addresses is preserved throughout the actual
fixed-address recursive simulator, for every trace with a live final state. -/
theorem executeFixedSimulation_final_agreesOffFree
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (cutoff : ℝ) (segments : List (List (Fin M))) (state : Option (task.FixedSimulationState params S))
    (h : ∀ s, state = some s → s.agreesOffFree oracle)
    (w : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex segments.length)
    (next : task.FixedSimulationState params S)
    (hn : (executeFixedSimulation machine address oracle cutoff segments state).final w = some next) :
    next.agreesOffFree oracle := by
  induction segments generalizing state with
  | nil => exact h next hn
  | cons layers rest ih =>
    obtain ⟨x, j, w⟩ := w
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    refine ih (K.branch x j).next (fun s hs => ?_) w hn
    cases state with
    | none => cases hs
    | some current =>
      exact current.uncappedBranch_agreesOffFree machine layers address oracle
        (h current rfl) cutoff x j s hs

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
