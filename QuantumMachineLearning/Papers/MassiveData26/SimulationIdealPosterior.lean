module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationIdealReadout
import Mathlib.Tactic.FieldSimp

/-!

# Posterior transport through one simulator readout

The ideal rectangle is stored in active-first order. Reading a memory
state and a partition cell restricts exactly the active support. The
queried oracle values restrict the other support without losing any
valid pair from the chosen cell. Swapping the pair expresses the
posterior in the orientation of the next situation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- The valid encoding pairs in a rectangle in active-first order. -/
def orientedRectangle (task : NOPE N T b) (situation : Bool) (oracle : Fin N → Bool)
    (A B : Finset task.SideTable) : Finset (task.SideTable × task.SideTable) :=
  (A.product B).filter fun z => task.matchesOracle situation oracle z.1 z.2

theorem mem_orientedRectangle {situation : Bool} {oracle : Fin N → Bool} {A B : Finset task.SideTable}
    {z : task.SideTable × task.SideTable} :
    z ∈ task.orientedRectangle situation oracle A B ↔
      z.1 ∈ A ∧ z.2 ∈ B ∧ task.matchesOracle situation oracle z.1 z.2 := by
  constructor
  · intro hz
    obtain ⟨hp, ho⟩ := Finset.mem_filter.mp hz
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
    exact ⟨hA, hB, ho⟩
  · rintro ⟨hA, hB, ho⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, ho⟩

private theorem matchesOracle_swap (situation : Bool) (oracle : Fin N → Bool) (u v : task.SideTable) :
    task.matchesOracle (!situation) oracle v u ↔ task.matchesOracle situation oracle u v := by
  cases situation <;> simp [matchesOracle]

/-- Changing situation swaps the two coordinates of every valid pair. -/
theorem orientedRectangle_swap (situation : Bool) (oracle : Fin N → Bool)
    (A B : Finset task.SideTable) :
    (task.orientedRectangle situation oracle A B).map
      (Equiv.prodComm task.SideTable task.SideTable).toEmbedding =
      task.orientedRectangle (!situation) oracle B A := by
  ext z
  constructor
  · intro hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hA, hB, ho⟩ := mem_orientedRectangle.mp hu
    exact mem_orientedRectangle.mpr
      ⟨hB, hA, (matchesOracle_swap situation oracle u.1 u.2).mpr ho⟩
  · intro hz
    obtain ⟨hB, hA, ho⟩ := mem_orientedRectangle.mp hz
    exact Finset.mem_map.mpr ⟨(z.2, z.1),
      mem_orientedRectangle.mpr ⟨hA, hB, (matchesOracle_swap situation oracle z.2 z.1).mp ho⟩,
      Prod.eta _⟩

private theorem FixedSimulationState.readoutSupport_subset_active
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (x : Fin (2 ^ S))
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
    state.readoutSupport machine layers address x j ⊆ state.active := by
  intro y hy
  let P := state.observedPartition machine layers address x
  change y ∈ liftTableSupport state.free (state.observedSupport machine layers address x)
    (P.cellSupport j) at hy
  have hD := (mem_liftTableSupport.mp hy).1
  have hg : y ∈ state.pruned := (Finset.mem_filter.mp hD).1
  exact (Finset.mem_filter.mp hg).1

/-- Conditioning the ideal pair on the common memory and cell readout,
then switching its orientation, gives exactly the next valid rectangle
of the simulator. This applies on any continuing branch. -/
theorem FixedSimulationState.updateAfterCell_posterior_support
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (x : Fin (2 ^ S)) (hp : 0 < (state.messageLaw machine layers address).prob x)
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
    let E := fun z : task.SideTable × task.SideTable =>
      state.segmentReadout machine layers address z.1 =
        some (x, j.castLE (state.partition_fits machine layers address x))
    let before := task.orientedRectangle state.situation oracle state.active state.inactive
    let after := ((state.updateAfterCell machine layers address oracle x hp j).next.map
      (fun next => task.orientedRectangle next.situation oracle next.active next.inactive)).getD ∅
    (before.filter E).map (Equiv.prodComm task.SideTable task.SideTable).toEmbedding = after := by
  intro E before after
  let D := state.observedSupport machine layers address x
  let P := state.observedPartition machine layers address x
  let cell := P.selectCell j
  let J := liftFixedCoordinates state.free cell.part.fixed
  let y := fillFreeTable state.free cell.part.value (fun _ _ => false)
  let U := liftTableSupport state.free D cell.suffix
  let C := densityFiber U J y
  let R := task.restrictQueriedValues state.situation J y oracle state.inactive
  have hC : state.readoutSupport machine layers address x j = C := by
    exact lift_densityFiber state.free D cell.suffix cell.part.fixed cell.part.value (fun _ _ => false)
  have hfilter : before.filter E = task.orientedRectangle state.situation oracle C state.inactive := by
    ext z
    have hE : E z ↔ z.1 ∈ C := by
      change state.segmentReadout machine layers address z.1 =
        some (x, j.castLE (state.partition_fits machine layers address x)) ↔ _
      rw [state.segmentReadout_eq_some_iff, hC]
    have hsub := state.readoutSupport_subset_active machine layers address x j
    rw [hC] at hsub
    rw [Finset.mem_filter, hE]
    change z ∈ task.orientedRectangle state.situation oracle state.active state.inactive ∧ z.1 ∈ C ↔ _
    rw [mem_orientedRectangle, mem_orientedRectangle]
    constructor
    · rintro ⟨⟨_, hB, ho⟩, hx⟩
      exact ⟨hx, hB, ho⟩
    · rintro ⟨hx, hB, ho⟩
      exact ⟨⟨hsub hx, hB, ho⟩, hx⟩
  have hquery : task.orientedRectangle state.situation oracle C R =
      task.orientedRectangle state.situation oracle C state.inactive :=
    task.queried_filter_preserves_valid_pairs state.situation J y oracle U state.inactive
  rw [hfilter, ← hquery, orientedRectangle_swap]
  rfl

/-- Bayesian form of the successful readout step. The same ideal pair,
in the orientation of the next round, is uniform on the next valid
rectangle, with an exact retained-mass formula. -/
theorem FixedSimulationState.updateAfterCell_posterior_bayes
    (state : task.FixedSimulationState params S) (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (oracle : Fin N → Bool)
    (x : Fin (2 ^ S)) (hp : 0 < (state.messageLaw machine layers address).prob x)
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
    let E := fun z : task.SideTable × task.SideTable =>
      state.segmentReadout machine layers address z.1 =
        some (x, j.castLE (state.partition_fits machine layers address x))
    let before := task.orientedRectangle state.situation oracle state.active state.inactive
    let after := ((state.updateAfterCell machine layers address oracle x hp j).next.map
      (fun next => task.orientedRectangle next.situation oracle next.active next.inactive)).getD ∅
    ∀ (hb : before.Nonempty) (ha : after.Nonempty),
      eventMass (uniformOnSupport before hb) E = (after.card : ℝ) / before.card ∧
      ∀ z, (uniformOnSupport after ha).prob (z.2, z.1) =
        (if E z then (uniformOnSupport before hb).prob z else 0) /
          eventMass (uniformOnSupport before hb) E := by
  intro E before after hb ha
  let sw := (Equiv.prodComm task.SideTable task.SideTable).toEmbedding
  have hs : (before.filter E).map sw = after :=
    state.updateAfterCell_posterior_support machine layers address oracle x hp j
  have hcard : (before.filter E).card = after.card := by rw [← hs, Finset.card_map]
  have hm := uniformOnSupport_event before hb E
  rw [hcard] at hm
  refine ⟨hm, fun z => ?_⟩
  have hz : (z.2, z.1) ∈ after ↔ z ∈ before ∧ E z := by
    rw [← hs]
    change sw z ∈ (before.filter E).map sw ↔ _
    change (Equiv.prodComm task.SideTable task.SideTable) z ∈ (before.filter E).map
      (Equiv.prodComm task.SideTable task.SideTable).toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_filter]
  have hb₀ : (before.card : ℝ) ≠ 0 := by exact_mod_cast hb.card_pos.ne'
  have ha₀ : (after.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  rw [hm]
  change (if (z.2, z.1) ∈ after then (after.card : ℝ)⁻¹ else 0) =
    (if E z then (if z ∈ before then (before.card : ℝ)⁻¹ else 0) else 0) / _
  by_cases hmem : z ∈ before
  · by_cases hE : E z
    · simp only [hz, hmem, hE, true_and, ite_true]
      field_simp [hb₀, ha₀]
    · simp [hz, hE]
  · simp [hz, hmem]

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
