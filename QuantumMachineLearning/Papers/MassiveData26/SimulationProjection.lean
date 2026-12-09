module

public import QuantumMachineLearning.Papers.MassiveData26.DensityRestoringPartition
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!

# Lifting a density-restoring cell of free coordinates

Algorithm 3 partitions the projected law on the free coordinates.
The projected table weights count their full-table preimages. Lifting
a selected cell yields exactly a fiber in the lifted suffix support,
with the same fixed coordinate count and the same lower mass bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open scoped Classical

noncomputable section
@[expose] public section

variable {I C : Type*}

/-- Restrict a full table to its free coordinates. -/
def freeTable (F : Finset I) (x : I → C) : F → C := fun i => x i.val

/-- Pull a projected support back into the available full tables. -/
def liftTableSupport (F : Finset I) (S : Finset (I → C)) (U : Finset (F → C)) :
    Finset (I → C) := S.filter (fun x => freeTable F x ∈ U)

/-- The unnormalized weight of a free table under a uniform law of
full tables is its preimage count. -/
def freeTableWeight (F : Finset I) (S : Finset (I → C)) (y : F → C) : ℝ :=
  ((S.filter (fun x => freeTable F x = y)).card : ℝ)

/-- Counting the lifted support agrees with summing the projected
weights, including when several full tables have the same projection. -/
theorem projected_supportMass_eq_card (F : Finset I) (S : Finset (I → C)) (U : Finset (F → C)) :
    supportMass (freeTableWeight F S) U = ((liftTableSupport F S U).card : ℝ) := by
  have hm : (liftTableSupport F S U : Set (I → C)).MapsTo (freeTable F) U :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  rw [Finset.card_eq_sum_card_fiberwise hm, Nat.cast_sum, supportMass]
  refine Finset.sum_congr rfl fun y hy => ?_
  have he : S.filter (fun x => freeTable F x = y) =
      (liftTableSupport F S U).filter (fun x => freeTable F x = y) := by
    ext x
    simp only [liftTableSupport, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.symm ▸ hy⟩, h.2⟩
    · intro h
      exact ⟨h.1.1, h.2⟩
  unfold freeTableWeight
  rw [he]

/-- Extend the fixed values off the free set using an arbitrary full
table. The filler values are never examined by the selected fiber. -/
def fillFreeTable (F : Finset I) (y : F → C) (filler : I → C) (i : I) : C :=
  if h : i ∈ F then y ⟨i, h⟩ else filler i

/-- The lift of a projected fiber is the full-table fiber of the
lifted support at the corresponding indices. -/
theorem lift_densityFiber (F : Finset I) (S : Finset (I → C)) (U : Finset (F → C))
    (J : Finset F) (y : F → C) (filler : I → C) :
    liftTableSupport F S (densityFiber U J y) =
      densityFiber (liftTableSupport F S U) (J.image Subtype.val) (fillFreeTable F y filler) := by
  ext x
  simp only [liftTableSupport, Finset.mem_filter, mem_densityFiber]
  constructor
  · rintro ⟨hS, hU, hJ⟩
    refine ⟨⟨hS, hU⟩, fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    simpa [freeTable, fillFreeTable, j.property] using hJ j hj
  · rintro ⟨⟨hS, hU⟩, hJ⟩
    refine ⟨hS, hU, fun i hi => ?_⟩
    have hm : i.val ∈ J.image Subtype.val := Finset.mem_image.mpr ⟨i, hi, rfl⟩
    simpa [freeTable, fillFreeTable, i.property] using hJ i.val hm

/-- The maximal-heavy-fiber certificate on the projected suffix gives
the full-table mass bound used in the query-deficiency proof. The
fixed indices belong to the current free set. -/
theorem lifted_restored_cell_mass (F : Finset I) (S : Finset (I → C)) (U : Finset (F → C))
    (rate : ℝ) (part : RestoredDensityPart (freeTableWeight F S) rate U) (filler : I → C) :
    let J := part.fixed.image Subtype.val
    J ⊆ F ∧ rate ^ J.card * ((liftTableSupport F S U).card : ℝ) ≤
      ((densityFiber (liftTableSupport F S U) J (fillFreeTable F part.value filler)).card : ℝ) := by
  intro J
  constructor
  · intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property
  · have hcard : J.card = part.fixed.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    rw [hcard, ← lift_densityFiber, ← projected_supportMass_eq_card F S U,
      ← projected_supportMass_eq_card F S (densityFiber U part.fixed part.value)]
    exact part.mass_lower

end
end
end QuantumMachineLearning.Papers.MassiveData26
