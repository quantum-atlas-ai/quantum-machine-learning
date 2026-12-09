module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationSourceParameters

/-!

# Oracle locality of the simulator's state transitions

A selected branch reads only its queried addresses. In particular the
answer-filtered support and the next simulation state depend only on
the transcript of those queries.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Filtering the inactive support uses only oracle values at the
queried coordinates. -/
theorem restrictQueriedValues_eq_of_agree (situation : Bool) (I : Finset (Fin N))
    (values : task.SideTable) (o o' : Fin N → Bool) (R : Finset task.SideTable)
    (h : ∀ i ∈ I, o i = o' i) :
    task.restrictQueriedValues situation I values o R =
      task.restrictQueriedValues situation I values o' R := by
  unfold restrictQueriedValues
  apply Finset.filter_congr
  intro y _
  constructor
  · intro hy i hi
    rw [← h i hi]
    exact hy i hi
  · intro hy i hi
    rw [h i hi]
    exact hy i hi

/-- The data fields determine the state; the remaining fields are proofs. -/
private theorem FixedSimulationState.eq_of_data (a d : task.FixedSimulationState params S)
    (h : (a.situation, a.memory, a.free, a.active, a.inactive) =
      (d.situation, d.memory, d.free, d.active, d.inactive)) : a = d := by
  cases a
  cases d
  simp only [Prod.mk.injEq] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  subst_vars
  rfl

/-- After the memory and cell are chosen, the next state depends only
on the answers at the selected addresses. -/
theorem FixedSimulationState.updateAfterCell_eq_of_agree
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (o o' : Fin N → Bool)
    (x : Fin (2 ^ S)) (hp : 0 < (state.messageLaw machine layers address).prob x)
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length)
    (h : ∀ i ∈ (state.updateAfterCell machine layers address o x hp j).queried, o i = o' i) :
    state.updateAfterCell machine layers address o x hp j =
      state.updateAfterCell machine layers address o' x hp j := by
  let cell := (state.observedPartition machine layers address x).selectCell j
  let I := liftFixedCoordinates state.free cell.part.fixed
  let values := fillFreeTable state.free cell.part.value (fun _ _ => false)
  have he := restrictQueriedValues_eq_of_agree state.situation I values o o' state.inactive h
  let C := densityFiber (liftTableSupport state.free (state.observedSupport machine layers address x)
    cell.suffix) I values
  simp only [FixedSimulationState.updateAfterCell, FixedSimulationBranch.mk.injEq,
    Option.some.injEq, and_true]
  apply FixedSimulationState.eq_of_data
  exact congrArg (fun R => (!state.situation, x, state.free \ I, R, C)) he

/-- On a surviving branch, replaying the returned answers against any
oracle completion produces the same simulated branch. -/
theorem FixedSimulationState.uncappedBranch_eq_of_agree
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (o o' : Fin N → Bool)
    (cutoff : ℝ) (x : Fin (2 ^ S)) (j : task.SimulationCellIndex)
    (h : ∀ i ∈ (state.uncappedBranch machine layers address o cutoff x j).queried, o i = o' i) :
    state.uncappedBranch machine layers address o cutoff x j =
      state.uncappedBranch machine layers address o' cutoff x j := by
  by_cases hp : 0 < (state.messageLaw machine layers address).prob x
  · by_cases hj : j.val < (state.observedPartition machine layers address x).cellWeights.length
    · by_cases hc : cutoff ≤ state.suffixProbability machine layers address x j.val
      · simp only [FixedSimulationState.uncappedBranch, dite_eq_left hp, dite_eq_left hj, ite_eq_left hc] at h ⊢
        exact state.updateAfterCell_eq_of_agree machine layers address o o' x hp ⟨j.val, hj⟩ h
      · simp only [FixedSimulationState.uncappedBranch, dite_eq_left hp, dite_eq_left hj, ite_eq_right hc]
    · simp only [FixedSimulationState.uncappedBranch, dite_eq_left hp, dite_eq_right hj]
  · simp only [FixedSimulationState.uncappedBranch, dite_eq_right hp]

end NOPE
end
end QuantumMachineLearning.Papers.MassiveData26
