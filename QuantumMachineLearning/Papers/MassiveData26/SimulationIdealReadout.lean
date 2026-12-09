module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationOutput

/-!

# Reading a partition cell from the ideal encoded table

For the posterior coupling in E.3.3, the same deterministic rule reads
the memory state and its density-restoring cell from a simulated or an
ideal active table. The readout fibers identify the exact supports
that the simulator keeps after memory and cell selection.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace DensityRestoringPartition

variable {I C : Type*} {w : (I → C) → ℝ} {rate : ℝ} {D : Finset (I → C)}

/-- The projected support of the cell at the specified partition index. -/
def cellSupport (P : DensityRestoringPartition w rate D) (j : Fin P.cellWeights.length) :
    Finset (I → C) :=
  let cell := P.selectCell j
  densityFiber cell.suffix cell.part.fixed cell.part.value

theorem cellSupport_subset (P : DensityRestoringPartition w rate D) (j : Fin P.cellWeights.length) :
    P.cellSupport j ⊆ D :=
  fun _ hx => (P.selectCell j).subset (mem_densityFiber.mp hx).1

/-- Look up the unique cell containing a projected table, in the
partition's actual removal order. -/
def locate : {D : Finset (I → C)} → (P : DensityRestoringPartition w rate D) →
    (I → C) → Option (Fin P.cellWeights.length)
  | _, .nil, _ => none
  | D, .cons part tail, x =>
    if x ∈ densityFiber D part.fixed part.value then
      some ⟨0, Nat.zero_lt_succ _⟩
    else (locate tail x).map Fin.succ

/-- Index lookup and the selected support have exactly the same fiber. -/
theorem locate_eq_some_iff (P : DensityRestoringPartition w rate D) (x : I → C)
    (j : Fin P.cellWeights.length) : P.locate x = some j ↔ x ∈ P.cellSupport j := by
  induction P with
  | nil => exact Fin.elim0 j
  | @cons D part tail ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · change (if x ∈ densityFiber D part.fixed part.value then some (0 : Fin (tail.cellWeights.length + 1))
          else (tail.locate x).map Fin.succ) = some 0 ↔ x ∈ densityFiber D part.fixed part.value
      by_cases hx : x ∈ densityFiber D part.fixed part.value
      · simp [hx]
      · cases tail.locate x <;> simp [hx]
    · change (if x ∈ densityFiber D part.fixed part.value then some (0 : Fin (tail.cellWeights.length + 1))
          else (tail.locate x).map Fin.succ) = some k.succ ↔ x ∈ tail.cellSupport k
      by_cases hx : x ∈ densityFiber D part.fixed part.value
      · have hnot : x ∉ tail.cellSupport k := fun h =>
          (mem_densityRemainder.mp (tail.cellSupport_subset k h)).2 hx
        have hne : (0 : Fin (tail.cellWeights.length + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
        simp [hx, hnot, hne]
      · rw [ite_eq_right hx, ← ih k]
        cases tail.locate x <;> simp

/-- A projected table has a successful lookup exactly on the support
that the partition was built from. -/
theorem exists_locate_iff (P : DensityRestoringPartition w rate D) (x : I → C) :
    (∃ j, P.locate x = some j) ↔ x ∈ D := by
  constructor
  · rintro ⟨j, hj⟩
    exact P.cellSupport_subset j ((P.locate_eq_some_iff x j).mp hj)
  · induction P with
    | nil => simp
    | @cons D part tail ih =>
      intro hx
      by_cases hc : x ∈ densityFiber D part.fixed part.value
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, ite_eq_left hc⟩
      · obtain ⟨j, hj⟩ := ih (mem_densityRemainder.mpr ⟨hx, hc⟩)
        refine ⟨j.succ, ?_⟩
        change (if x ∈ densityFiber D part.fixed part.value then some (0 : Fin (tail.cellWeights.length + 1))
          else (tail.locate x).map Fin.succ) = some j.succ
        rw [ite_eq_right hc, hj]
        rfl

end DensityRestoringPartition

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- The readout on one active table. A dangerous table has no readout.
For a pruned table, memory selects the partition and the free table
selects its index. -/
def FixedSimulationState.segmentReadout (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (y : task.SideTable) : Option (Fin (2 ^ S) × task.SimulationCellIndex) :=
  if y ∈ state.pruned then
    let x := machine.runFixedSituation layers state.memory address state.situation y
    let P := state.observedPartition machine layers address x
    (P.locate (freeTable state.free y)).map
      (fun j => (x, j.castLE (state.partition_fits machine layers address x)))
  else none

/-- The full-table support at a chosen memory message and partition index. -/
def FixedSimulationState.readoutSupport (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (x : Fin (2 ^ S)) (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
    Finset task.SideTable :=
  let D := state.observedSupport machine layers address x
  let P := state.observedPartition machine layers address x
  liftTableSupport state.free D (P.cellSupport j)

/-- The support for an observed memory contains exactly the pruned
tables which give that memory on the fixed segment. -/
theorem FixedSimulationState.mem_observedSupport
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (x : Fin (2 ^ S)) (y : task.SideTable) :
    y ∈ state.observedSupport machine layers address x ↔
      y ∈ state.pruned ∧ machine.runFixedSituation layers state.memory address state.situation y = x :=
  Finset.mem_filter

/-- Reading a given memory and cell from a table is exactly membership
in the lifted full-table cell. The partition used is the one associated
with that observed memory. -/
theorem FixedSimulationState.segmentReadout_eq_some_iff
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (x : Fin (2 ^ S))
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length) (y : task.SideTable) :
    state.segmentReadout machine layers address y =
      some (x, j.castLE (state.partition_fits machine layers address x)) ↔
        y ∈ state.readoutSupport machine layers address x j := by
  let P := state.observedPartition machine layers address x
  let z := machine.runFixedSituation layers state.memory address state.situation y
  change _ ↔ y ∈ liftTableSupport state.free (state.observedSupport machine layers address x) (P.cellSupport j)
  rw [mem_liftTableSupport, state.mem_observedSupport]
  have hread := P.locate_eq_some_iff (freeTable state.free y) j
  by_cases hg : y ∈ state.pruned
  · by_cases hz : z = x
    · have hz' : machine.runFixedSituation layers state.memory address state.situation y = x := hz
      unfold segmentReadout
      rw [ite_eq_left hg]
      dsimp only
      rw [hz']
      simp only [hg, true_and, ← hread]
      change (P.locate (freeTable state.free y)).map
        (fun i => (x, i.castLE (state.partition_fits machine layers address x))) = _ ↔ _
      cases hc : P.locate (freeTable state.free y) with
      | none => simp
      | some i =>
        constructor
        · intro hi
          have hv := congrArg (fun p : Fin (2 ^ S) × task.SimulationCellIndex => p.2.val) (Option.some.inj hi)
          exact congrArg some (Fin.ext hv)
        · intro hi
          exact congrArg (fun k => some (x, k.castLE (state.partition_fits machine layers address x)))
            (Option.some.inj hi)
    · have hz' : machine.runFixedSituation layers state.memory address state.situation y ≠ x := hz
      unfold segmentReadout
      rw [ite_eq_left hg]
      dsimp only
      cases (state.observedPartition machine layers address z).locate (freeTable state.free y) <;>
        simp [hg, hz']
  · simp [segmentReadout, hg]


/-- Every retained full table reads a legal cell and a positive-probability
memory message. -/
theorem FixedSimulationState.exists_segmentReadout
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (y : task.SideTable) (hy : y ∈ state.pruned) :
    let x := machine.runFixedSituation layers state.memory address state.situation y
    0 < (state.messageLaw machine layers address).prob x ∧
    ∃ j : Fin (state.observedPartition machine layers address x).cellWeights.length,
      state.segmentReadout machine layers address y =
        some (x, j.castLE (state.partition_fits machine layers address x)) := by
  intro x
  let D := state.observedSupport machine layers address x
  let P := state.observedPartition machine layers address x
  have hD : y ∈ D := (state.mem_observedSupport machine layers address x y).mpr ⟨hy, rfl⟩
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast (Finset.card_pos.mpr ⟨y, hD⟩)
  have hGpos : (0 : ℝ) < state.pruned.card := by exact_mod_cast state.pruned_nonempty.card_pos
  have hproj : freeTable state.free y ∈ projectedTableSupport state.free D :=
    mem_projectedTableSupport.mpr ⟨y, hD, rfl⟩
  obtain ⟨j, hj⟩ := (P.exists_locate_iff (freeTable state.free y)).mpr hproj
  refine ⟨?_, j, (state.segmentReadout_eq_some_iff machine layers address x j y).mpr ?_⟩
  · rw [state.messageLaw_prob]
    exact div_pos hDpos hGpos
  · exact mem_liftTableSupport.mpr ⟨hD, (P.locate_eq_some_iff (freeTable state.free y) j).mp hj⟩

/-- On the simulator's pruned side the two-stage draw has the same
point mass as the deterministic memory and cell readout on one table. -/
theorem FixedSimulationState.segmentReadout_prob
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (x : Fin (2 ^ S))
    (hp : 0 < (state.messageLaw machine layers address).prob x)
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
    let i := j.castLE (state.partition_fits machine layers address x)
    (observe (uniformOnSupport state.pruned state.pruned_nonempty)
      (state.segmentReadout machine layers address)).prob (some (x, i)) =
    (state.messageLaw machine layers address).prob x *
      (state.paddedCellLaw machine layers address x).prob i := by
  intro i
  let D := state.observedSupport machine layers address x
  let P := state.observedPartition machine layers address x
  let A (y : task.SideTable) := state.segmentReadout machine layers address y = some (x, i)
  let C := state.readoutSupport machine layers address x j
  have he : state.pruned.filter A = C := by
    ext y
    constructor
    · intro hy
      exact (state.segmentReadout_eq_some_iff machine layers address x j y).mp (Finset.mem_filter.mp hy).2
    · intro hy
      have hD := (mem_liftTableSupport.mp hy).1
      exact Finset.mem_filter.mpr ⟨((state.mem_observedSupport machine layers address x y).mp hD).1,
        (state.segmentReadout_eq_some_iff machine layers address x j y).mpr hy⟩
  have hmass : (observe (uniformOnSupport state.pruned state.pruned_nonempty)
      (state.segmentReadout machine layers address)).prob (some (x, i)) =
      eventMass (uniformOnSupport state.pruned state.pruned_nonempty) A := by
    rw [observe_mass, eventMass, Finset.sum_filter]
  have hw : P.cellWeights[j.val] = (C.card : ℝ) :=
    (P.selected_lifted_weights state.free D j).1
  have hcell : (state.paddedCellLaw machine layers address x).prob i = (C.card : ℝ) / D.card := by
    have hj : i.val < (state.observedPartition machine layers address x).cellWeights.length := j.isLt
    rw [FixedSimulationState.paddedCellLaw, dite_eq_left hp, extendIndexLaw_prob, dite_eq_left hj]
    change P.cellWeights[j.val] /
      supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D) = _
    rw [projected_supportMass_eq_card, lift_projectedTableSupport, hw]
  have hD : (D.card : ℝ) ≠ 0 := by
    exact_mod_cast (state.observedSupport_nonempty machine layers address x hp).card_pos.ne'
  rw [hmass, uniformOnSupport_event, he, state.messageLaw_prob, hcell]
  change _ = (D.card : ℝ) / state.pruned.card * ((C.card : ℝ) / D.card)
  rw [div_mul_div_comm, mul_comm (D.card : ℝ) (C.card : ℝ), mul_div_mul_right _ _ hD]

/-- Drawing the memory message and then the cell has precisely the law
of reading both from one uniform pruned table, including all zero-mass
messages, invalid indices, and absent readouts. -/
theorem FixedSimulationState.segmentReadout_law
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) :
    observe (uniformOnSupport state.pruned state.pruned_nonempty)
      (state.segmentReadout machine layers address) =
    observe (conditionalPairLaw (state.messageLaw machine layers address)
      (state.paddedCellLaw machine layers address)) some := by
  let U := uniformOnSupport state.pruned state.pruned_nonempty
  let read := state.segmentReadout machine layers address
  let p := state.messageLaw machine layers address
  let q := state.paddedCellLaw machine layers address
  change observe U read = observe (conditionalPairLaw p q) some
  have hzero (label : Option (Fin (2 ^ S) × task.SimulationCellIndex))
      (h : ∀ y ∈ state.pruned, read y ≠ label) : (observe U read).prob label = 0 := by
    rw [observe_mass]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : y ∈ state.pruned
    · exact ite_eq_right (h y hy)
    · have hU : U.prob y = 0 := by simp [U, uniformOnSupport, hy]
      simp [hU]
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro label
  cases label with
  | none =>
    rw [hzero none]
    · rw [observe_mass]
      simp
    · intro y hy h
      obtain ⟨_, j, hj⟩ := state.exists_segmentReadout machine layers address y hy
      exact Option.some_ne_none _ (hj.symm.trans h)
  | some z =>
    obtain ⟨x, i⟩ := z
    have hmass : (observe (conditionalPairLaw p q) some).prob (some (x, i)) = p.prob x * (q x).prob i := by
      rw [observe_mass]
      simp [conditionalPairLaw]
    rw [hmass]
    by_cases hp : 0 < p.prob x
    · by_cases hi : i.val < (state.observedPartition machine layers address x).cellWeights.length
      · let j : Fin (state.observedPartition machine layers address x).cellWeights.length := ⟨i.val, hi⟩
        have he : j.castLE (state.partition_fits machine layers address x) = i := Fin.ext rfl
        have h := state.segmentReadout_prob machine layers address x hp j
        dsimp only at h
        rw [he] at h
        exact h
      · have hq : (q x).prob i = 0 := by
          change (state.paddedCellLaw machine layers address x).prob i = 0
          rw [FixedSimulationState.paddedCellLaw, dite_eq_left hp, extendIndexLaw_prob, dite_eq_right hi]
        rw [hq, mul_zero]
        apply hzero
        intro y hy hyread
        obtain ⟨_, j, hj⟩ := state.exists_segmentReadout machine layers address y hy
        obtain ⟨hobs, hidx⟩ := Prod.mk.inj (Option.some.inj (hj.symm.trans hyread))
        exact hi (by
          rw [← hobs, ← hidx]
          exact j.isLt)
    · have hpx : p.prob x = 0 := le_antisymm (le_of_not_gt hp) (p.nonneg x)
      rw [hpx, zero_mul]
      apply hzero
      intro y hy hyread
      obtain ⟨hobspos, j, hj⟩ := state.exists_segmentReadout machine layers address y hy
      have hobs := (Prod.mk.inj (Option.some.inj (hj.symm.trans hyread))).1
      exact hp (by
        change 0 < (state.messageLaw machine layers address).prob x
        rwa [← hobs])

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
