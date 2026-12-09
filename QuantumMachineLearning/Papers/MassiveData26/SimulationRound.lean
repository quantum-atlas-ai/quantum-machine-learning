module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationBiasingUnion
public import QuantumMachineLearning.Papers.MassiveData26.SimulationProjection
public import QuantumMachineLearning.Papers.MassiveData26.SimulationPartitionLoss
public import QuantumMachineLearning.Papers.MassiveData26.SimulationQueryBudget
import Mathlib.Tactic.Linarith

/-!

# A fixed-address iteration of Algorithm 3

A memory observation restricts the actual pruned table support. The
density partition uses projections with their full-table weights. Selecting
a partition index gives both its cell and its suffix in the removal order.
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

section Projection

variable {I C : Type*}

/-- The free tables that occur in the given full-table support. -/
def projectedTableSupport (F : Finset I) (D : Finset (I → C)) : Finset (F → C) :=
  D.image (freeTable F)

/-- Membership records a full-table preimage of the projected table. -/
theorem mem_projectedTableSupport {F : Finset I} {D : Finset (I → C)} {y : F → C} :
    y ∈ projectedTableSupport F D ↔ ∃ x ∈ D, freeTable F x = y :=
  Finset.mem_image

/-- A lifted table belongs to the full support and projects into the chosen set. -/
theorem mem_liftTableSupport {F : Finset I} {D : Finset (I → C)}
    {U : Finset (F → C)} {x : I → C} :
    x ∈ liftTableSupport F D U ↔ x ∈ D ∧ freeTable F x ∈ U :=
  Finset.mem_filter

/-- View a set of free coordinates as a set of ambient addresses. -/
def liftFixedCoordinates (F : Finset I) (J : Finset F) : Finset I :=
  J.image Subtype.val

private theorem mem_liftFixedCoordinates {F : Finset I} {J : Finset F} {i : I} :
    i ∈ liftFixedCoordinates F J ↔ ∃ j ∈ J, j.val = i :=
  Finset.mem_image

private theorem liftFixedCoordinates_card (F : Finset I) (J : Finset F) :
    (liftFixedCoordinates F J).card = J.card :=
  Finset.card_image_of_injective _ Subtype.val_injective

/-- Lifting the actual projected support recovers every available full table. -/
theorem lift_projectedTableSupport (F : Finset I) (D : Finset (I → C)) :
    liftTableSupport F D (projectedTableSupport F D) = D := by
  ext x
  constructor
  · intro hx
    exact (Finset.mem_filter.mp hx).1
  · intro hx
    exact Finset.mem_filter.mpr ⟨hx, Finset.mem_image_of_mem _ hx⟩

/-- The density-restoring procedure uses the actual projected support
and its positive full-table preimage counts. -/
theorem exists_projectedTablePartition [Fintype C] (F : Finset I) (D : Finset (I → C))
    (rate : ℝ) (hrate : 0 < rate) :
    Nonempty (DensityRestoringPartition (freeTableWeight F D) rate (projectedTableSupport F D)) := by
  apply exists_densityRestoringPartition _ _ hrate
  intro y hy
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hy
  have h : (D.filter fun z => freeTable F z = y).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
  change (0 : ℝ) < (D.filter fun z => freeTable F z = y).card
  exact_mod_cast h.card_pos

variable {b : ℕ}

/-- The lifted active cell is dense on exactly the remaining free coordinates.
Each marginal fiber counts full tables, including repeated projections. -/
theorem lifted_restored_cell_dense [DecidableEq I] (F : Finset I) (D : Finset (I → BitString b))
    (U : Finset (F → BitString b)) (δ : ℝ)
    (part : RestoredDensityPart (freeTableWeight F D) ((2 : ℝ) ^ (-δ * b)) U) :
    denseOnTables δ (F \ liftFixedCoordinates F part.fixed)
      (liftTableSupport F D (densityFiber U part.fixed part.value)) := by
  intro K hK y
  let L := (Finset.univ : Finset F).filter fun i => i.val ∈ K
  have hi : liftFixedCoordinates F L = K := by
    ext i
    constructor
    · intro hm
      obtain ⟨j, hj, rfl⟩ := mem_liftFixedCoordinates.mp hm
      exact (Finset.mem_filter.mp hj).2
    · intro hm
      have hiF : i ∈ F := (Finset.mem_sdiff.mp (hK hm)).1
      exact mem_liftFixedCoordinates.mpr ⟨⟨i, hiF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  have hdis : Disjoint part.fixed L := by
    apply Finset.disjoint_left.mpr
    intro j hj hjL
    have hjK := (Finset.mem_filter.mp hjL).2
    exact (Finset.mem_sdiff.mp (hK hjK)).2 (mem_liftFixedCoordinates.mpr ⟨j, hj, rfl⟩)
  have hfill : fillFreeTable F (freeTable F y) y = y := by
    funext i
    by_cases h : i ∈ F <;> simp [fillFreeTable, freeTable, h]
  have hcard : L.card = K.card := by
    rw [← hi, liftFixedCoordinates_card]
  let P := densityFiber U part.fixed part.value
  have hfiber : liftTableSupport F D (densityFiber P L (freeTable F y)) =
      densityFiber (liftTableSupport F D P) (liftFixedCoordinates F L) y := by
    simpa only [hfill, liftFixedCoordinates] using lift_densityFiber F D P L (freeTable F y) y
  have hd := part.dense L (freeTable F y) hdis
  rw [projected_supportMass_eq_card, projected_supportMass_eq_card, hfiber, hi, hcard,
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at hd
  exact hd

end Projection

namespace DensityRestoringPartition

variable {I C : Type*} {w : (I → C) → ℝ} {rate : ℝ} {D : Finset (I → C)}

/-- A cell at a chosen position, with the actual remaining support at
the moment it is removed. -/
structure SelectedCell (w : (I → C) → ℝ) (rate : ℝ) (D : Finset (I → C)) where
  suffix : Finset (I → C)
  subset : suffix ⊆ D
  part : RestoredDensityPart w rate suffix

/-- The ordered partition's index recovers the cell and its original suffix. -/
def selectCell : {D : Finset (I → C)} → (P : DensityRestoringPartition w rate D) →
    Fin P.cellWeights.length → SelectedCell w rate D
  | _, .nil, j => Fin.elim0 j
  | D, .cons part tail, j =>
    Fin.cases ⟨D, Finset.Subset.rfl, part⟩ (fun k =>
      let cell := selectCell tail k
      ⟨cell.suffix, cell.subset.trans (fun _ hx => (mem_densityRemainder.mp hx).1), cell.part⟩) j

/-- The selected cell's mass is the entry at that position in the list
used by the partition sampling law. -/
theorem selected_cell_weight (P : DensityRestoringPartition w rate D)
    (j : Fin P.cellWeights.length) :
    let cell := P.selectCell j
    supportMass w (densityFiber cell.suffix cell.part.fixed cell.part.value) =
      P.cellWeights[j.val] := by
  induction P with
  | nil => exact Fin.elim0 j
  | cons part tail ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · exact ih k

/-- The mass of the remaining support at index j is the sum of all
entries from j onward. This is the suffix mass in (464). -/
theorem selected_suffix_weight (P : DensityRestoringPartition w rate D)
    (j : Fin P.cellWeights.length) :
    supportMass w (P.selectCell j).suffix = (P.cellWeights.drop j.val).sum := by
  induction P with
  | nil => exact Fin.elim0 j
  | cons part tail ih =>
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (cellWeights_sum (.cons part tail)).symm
    · exact ih k

/-- The conditional law of the partition index when the current active
support has positive weight. -/
def cellLaw (P : DensityRestoringPartition w rate D) (hD : 0 < supportMass w D)
    (hw : ∀ y, 0 ≤ w y) : FinDist (Fin P.cellWeights.length) where
  prob j := P.cellWeights[j.val] / supportMass w D
  nonneg j := div_nonneg (P.cellWeights_nonneg hw _ (List.getElem_mem j.isLt)) hD.le
  sum_one := by
    rw [← Finset.sum_div, ← List.sum_ofFn, List.ofFn_getElem, P.cellWeights_sum, div_self hD.ne']

private theorem suffixHalfMoment_eq_sum (xs : List ℝ) :
    suffixHalfMoment xs =
      ∑ j : Fin xs.length, xs[j.val] / Real.sqrt ((xs.drop j.val).sum) := by
  induction xs with
  | nil => simp [suffixHalfMoment]
  | cons x xs ih => simp [suffixHalfMoment, Fin.sum_univ_succ, ih]

/-- The actual conditional distribution on ordered cells satisfies
the inverse-square-root suffix moment in (464). The weights before
normalization are full-table counts. -/
theorem cellLaw_suffix_moment_le_two (P : DensityRestoringPartition w rate D)
    (hD : 0 < supportMass w D) (hw : ∀ y, 0 ≤ w y) :
    (∑ j : Fin P.cellWeights.length, (P.cellLaw hD hw).prob j /
      Real.sqrt ((P.cellWeights.drop j.val).sum / supportMass w D)) ≤ 2 := by
  let m := supportMass w D
  have hscale (x y : ℝ) :
      (x / m) / Real.sqrt (y / m) = (x / Real.sqrt y) / Real.sqrt m := by
    rw [Real.sqrt_div' _ hD.le, div_div_eq_mul_div]
    calc
      _ = (x * (Real.sqrt m / m)) / Real.sqrt y := by ring
      _ = _ := by rw [Real.sqrt_div_self, ← div_eq_mul_inv, div_right_comm]
  calc
    _ = ∑ j : Fin P.cellWeights.length,
        (P.cellWeights[j.val] / Real.sqrt ((P.cellWeights.drop j.val).sum)) / Real.sqrt m := by
      exact Finset.sum_congr rfl fun j _ => hscale P.cellWeights[j.val] (P.cellWeights.drop j.val).sum
    _ = suffixHalfMoment P.cellWeights / Real.sqrt m := by
      rw [← Finset.sum_div, ← suffixHalfMoment_eq_sum]
    _ ≤ 2 := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 hD)).mpr
      have h := suffixHalfMoment_le P.cellWeights (P.cellWeights_nonneg hw)
      rw [P.cellWeights_sum] at h
      exact h

/-- In a full-table projection, the index's cell and suffix weights are
their actual lifted cardinalities. -/
theorem selected_lifted_weights (F : Finset I) (D : Finset (I → C))
    (P : DensityRestoringPartition (freeTableWeight F D) rate (projectedTableSupport F D))
    (j : Fin P.cellWeights.length) :
    let cell := P.selectCell j
    P.cellWeights[j.val] =
      ((liftTableSupport F D (densityFiber cell.suffix cell.part.fixed cell.part.value)).card : ℝ) ∧
    (P.cellWeights.drop j.val).sum = ((liftTableSupport F D cell.suffix).card : ℝ) := by
  refine ⟨(P.selected_cell_weight j).symm.trans (projected_supportMass_eq_card F D _), ?_⟩
  exact (P.selected_suffix_weight j).symm.trans (projected_supportMass_eq_card F D _)

end DensityRestoringPartition

namespace NOPE

variable {N T b M S : ℕ} (task : NOPE N T b)

/-- The memory-message law at a fixed-address segment, using the
actual uniform active-table draw. -/
def fixedSegmentLaw (machine : task.Machine M S) (layers : List (Fin M))
    (start : Fin (2 ^ S)) (address : Fin M → Fin N) (situation : Bool)
    (A : Finset task.SideTable) (hA : A.Nonempty) : FinDist (Fin (2 ^ S)) :=
  observe (uniformOnSupport A hA) (machine.runFixedSituation layers start address situation)

/-- A memory atom has exactly the full-table proportion kept by the
observed-state filter, including observations of zero probability. -/
theorem fixedSegmentLaw_prob (machine : task.Machine M S) (layers : List (Fin M))
    (start observed : Fin (2 ^ S)) (address : Fin M → Fin N) (situation : Bool)
    (A : Finset task.SideTable) (hA : A.Nonempty) :
    (task.fixedSegmentLaw machine layers start address situation A hA).prob observed =
      ((task.restrictMemory machine layers start observed address situation A).card : ℝ) / A.card := by
  let E (x : task.SideTable) := machine.runFixedSituation layers start address situation x = observed
  have hmass : (task.fixedSegmentLaw machine layers start address situation A hA).prob observed =
      eventMass (uniformOnSupport A hA) E := by
    rw [fixedSegmentLaw, observe_mass, eventMass, Finset.sum_filter]
  rw [hmass, uniformOnSupport_event]
  rfl


/-- The support update uses only the active values on the selected coordinates. -/
private theorem restrictQueriedValues_congr_active (situation : Bool) (J : Finset (Fin N))
    (x values : task.SideTable) (oracle : Fin N → Bool) (B : Finset task.SideTable)
    (hx : ∀ i ∈ J, x i = values i) :
    task.restrictQueriedValues situation J x oracle B =
      task.restrictQueriedValues situation J values oracle B := by
  ext y
  simp only [restrictQueriedValues, Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h i hi
    simpa only [hx i hi] using h i hi
  · intro h i hi
    simpa only [hx i hi] using h i hi

/-- For a supported memory observation and a sampled partition index,
Algorithm 3's continuing iteration has nonempty next supports, retains
the prescribed density on each side, and incurs the deficiency charge
with the actual message and suffix probabilities. The bounds apply
before imposing the two transcript stopping rules. -/
theorem fixedSimulationRound_spec_of_parityBound {κ : ℝ}
    (henc : HasEncodingParityBound task.encoding κ) (hN : 2 ≤ N)
    (machine : task.Machine M S) (layers : List (Fin M)) (start observed : Fin (2 ^ S))
    (address : Fin M → Fin N) (situation : Bool) (oracle : Fin N → Bool)
    {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 < γ) (hγb : 1 ≤ γ * b) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b)
    (hδ₁ : δ₁ ≤ 1) (hτ : κ + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    (δ : ℝ) {F : Finset (Fin N)} {A B : Finset task.SideTable}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdA : denseOnTables δ₀ F A) (hdB : denseOnTables δ₁ F B) :
    let G := task.removeDangerousTables situation F A B δ₁ ε
    let D := task.restrictMemory machine layers start observed address situation G
    ∀ (_hD : D.Nonempty)
      (P : DensityRestoringPartition (freeTableWeight F D) ((2 : ℝ) ^ (-δ * b))
        (projectedTableSupport F D)) (j : Fin P.cellWeights.length),
      let cell := P.selectCell j
      let J := liftFixedCoordinates F cell.part.fixed
      let values := fillFreeTable F cell.part.value (fun _ _ => false)
      let U := liftTableSupport F D cell.suffix
      let C := densityFiber U J values
      let R := task.restrictQueriedValues situation J values oracle B
      let p := (D.card : ℝ) / G.card
      let q := (P.cellWeights.drop j.val).sum / (D.card : ℝ)
      J ⊆ F ∧ C.Nonempty ∧ R.Nonempty ∧
        denseOnTables δ (F \ J) C ∧ denseOnTables (δ₁ - ε) (F \ J) R ∧
        0 < p ∧ 0 < q ∧
        rectangleDeficiency C R (F \ J) ≤
          rectangleDeficiency A B F + Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 2 -
            ((1 - δ) * b - 1) * J.card := by
  intro G D hD P j cell J values U C R p q
  have hGA : G ⊆ A := fun _ hx => (Finset.mem_filter.mp hx).1
  have hDG : D ⊆ G := fun _ hx => (Finset.mem_filter.mp hx).1
  have hUD : U ⊆ D := fun _ hx => (mem_liftTableSupport.mp hx).1
  have hG := hD.mono hDG
  obtain ⟨_, hretain, hsafe⟩ :=
    task.removeDangerousTables_spec_of_parityBound henc hN situation hc hε hε₁ hγ hεb hb hδ₁ hτ hA hB hdA hdB
  have hhalf : (1 / 2 : ℝ) * A.card ≤ (G.card : ℝ) := by
    have hloss : (2 : ℝ) ^ (-γ * b) ≤ (1 / 2 : ℝ) := by
      calc
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := by rw [Real.rpow_neg_one, one_div]
    exact (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - (2 : ℝ) ^ (-γ * b))
      (Nat.cast_nonneg A.card)).trans hretain
  obtain ⟨hJF, hcellMass⟩ := lifted_restored_cell_mass F D cell.suffix
    ((2 : ℝ) ^ (-δ * b)) cell.part (fun _ _ => false)
  have hCeq : liftTableSupport F D (densityFiber cell.suffix cell.part.fixed cell.part.value) = C :=
    lift_densityFiber F D cell.suffix cell.part.fixed cell.part.value (fun _ _ => false)
  have hC : C.Nonempty := by
    rw [← hCeq]
    obtain ⟨y, hy⟩ := cell.part.nonempty
    obtain ⟨x, hx, hxy⟩ := mem_projectedTableSupport.mp (cell.subset (mem_densityFiber.mp hy).1)
    exact ⟨x, mem_liftTableSupport.mpr ⟨hx, hxy.symm ▸ hy⟩⟩
  have hCU : C ⊆ U := fun _ hx => (mem_densityFiber.mp hx).1
  have hU := hC.mono hCU
  obtain ⟨x, hx⟩ := hC
  obtain ⟨hanswer, hR, hdR⟩ := hsafe x (hDG (hUD (hCU hx))) J hJF oracle
  have he := task.restrictQueriedValues_congr_active situation J x values oracle B
    (mem_densityFiber.mp hx).2
  rw [he] at hanswer hR hdR
  have hdC : denseOnTables δ (F \ J) C := by
    rw [← hCeq]
    exact lifted_restored_cell_dense F D cell.suffix δ cell.part
  have hGpos : (0 : ℝ) < G.card := by exact_mod_cast hG.card_pos
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hUpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  have hp : 0 < p := div_pos hDpos hGpos
  have hqEq : q = (U.card : ℝ) / D.card := by
    change (P.cellWeights.drop j.val).sum / (D.card : ℝ) = _
    rw [(P.selected_lifted_weights F D j).2]
  have hq : 0 < q := hqEq.symm ▸ div_pos hUpos hDpos
  have hmessage : p * G.card ≤ (D.card : ℝ) :=
    (div_mul_cancel₀ _ hGpos.ne').le
  have hsuffix : q * D.card ≤ (U.card : ℝ) := by
    rw [hqEq, div_mul_cancel₀ _ hDpos.ne']
  refine ⟨hJF, ⟨x, hx⟩, hR, hdC, hdR, hp, hq, ?_⟩
  exact simulation_round_deficiency_le task situation oracle F A B G D U hGA hDG hUD hU hB
    δ J values hJF hcellMass p q hp hq hhalf hmessage hsuffix hanswer

/-- The verified round estimate for the inner-product gadget. -/
theorem fixedSimulationRound_spec (henc : task.encoding = innerProductNoise) (hN : 2 ≤ N)
    (machine : task.Machine M S) (layers : List (Fin M)) (start observed : Fin (2 ^ S))
    (address : Fin M → Fin N) (situation : Bool) (oracle : Fin N → Bool)
    {c δ₀ δ₁ ε γ : ℝ} (hc : 4 ≤ c) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hγ : 0 < γ) (hγb : 1 ≤ γ * b) (hεb : 4 < ε * b) (hb : c * Real.logb 2 N ≤ b)
    (hδ₁ : δ₁ ≤ 1) (hτ : 3 / 2 + 17 / (c * ε) + γ ≤ δ₀ + δ₁)
    (δ : ℝ) {F : Finset (Fin N)} {A B : Finset task.SideTable}
    (hA : A.Nonempty) (hB : B.Nonempty) (hdA : denseOnTables δ₀ F A) (hdB : denseOnTables δ₁ F B) :
    let G := task.removeDangerousTables situation F A B δ₁ ε
    let D := task.restrictMemory machine layers start observed address situation G
    ∀ (_hD : D.Nonempty)
      (P : DensityRestoringPartition (freeTableWeight F D) ((2 : ℝ) ^ (-δ * b))
        (projectedTableSupport F D)) (j : Fin P.cellWeights.length),
      let cell := P.selectCell j
      let J := liftFixedCoordinates F cell.part.fixed
      let values := fillFreeTable F cell.part.value (fun _ _ => false)
      let U := liftTableSupport F D cell.suffix
      let C := densityFiber U J values
      let R := task.restrictQueriedValues situation J values oracle B
      let p := (D.card : ℝ) / G.card
      let q := (P.cellWeights.drop j.val).sum / (D.card : ℝ)
      J ⊆ F ∧ C.Nonempty ∧ R.Nonempty ∧
        denseOnTables δ (F \ J) C ∧ denseOnTables (δ₁ - ε) (F \ J) R ∧
        0 < p ∧ 0 < q ∧
        rectangleDeficiency C R (F \ J) ≤
          rectangleDeficiency A B F + Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 2 -
            ((1 - δ) * b - 1) * J.card :=
  task.fixedSimulationRound_spec_of_parityBound (henc.symm ▸ innerProduct_encodingParityBound b)
    hN machine layers start observed address situation oracle hc hε hε₁ hγ hγb hεb hb
    hδ₁ hτ δ hA hB hdA hdB

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
