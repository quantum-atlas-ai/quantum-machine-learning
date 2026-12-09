module

public import Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
import Mathlib.Analysis.Matrix.Order

/-!

# Finite partitions of a measurable POVM

A finite measurable partition gives the corresponding finite one-copy POVM,
with the original event effects and Born probabilities. As a special case,
retain a finite collection of singleton outcomes and give all other outcomes
one complement label.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Foundations.PureStateMath (IsDensityOperator Operator)
open scoped ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- The exact finite POVM obtained by reading a finite measurable partition. -/
def finitePOVMOfPartition {D : ℕ} {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    (P : CountablePOVM D Ω) (event : J → Set Ω) (hevent : ∀ j, MeasurableSet (event j))
    (hdisj : Pairwise fun i j => Disjoint (event i) (event j)) (htotal : ⋃ j, event j = Set.univ) :
    FinitePOVM J D where
  effect j := P.measure (event j)
  effect_sum := by
    have h := P.measure.of_biUnion_finset (s := (Finset.univ : Finset J)) (f := event)
      (fun i _ j _ hij => hdisj hij) (fun j _ => hevent j)
    rw [show (⋃ j ∈ (Finset.univ : Finset J), event j) = Set.univ by simpa using htotal,
      P.total] at h
    exact h.symm
  weight _ := 1
  weight_nonneg _ := zero_le_one
  factor j := CFC.sqrt (P.measure (event j))
  effect_eq_factor j := by
    have hp := (P.positive (event j) (hevent j)).nonneg
    have hs := CFC.sqrt_nonneg (P.measure (event j))
    rw [Complex.ofReal_one, one_smul, ← Matrix.star_eq_conjTranspose,
      (IsSelfAdjoint.of_nonneg hs).star_eq]
    exact (CFC.sqrt_mul_sqrt_self _ hp).symm

/-- Measuring the finite partition returns the original Born probability of
the corresponding measurable event. -/
theorem finitePOVMOfPartition_born {D : ℕ} {Ω J : Type} [MeasurableSpace Ω] [Fintype J]
    (P : CountablePOVM D Ω) (event : J → Set Ω) (hevent : ∀ j, MeasurableSet (event j))
    (hdisj : Pairwise fun i j => Disjoint (event i) (event j)) (htotal : ⋃ j, event j = Set.univ)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (j : J) :
    (povmRecordLaw (finitePOVMOfPartition P event hevent hdisj htotal) ρ hρ).prob j =
      P.toEvent.born ρ (event j) := rfl

/-- Retained singleton outcomes and the complement form the readout events. -/
def retainedPauliEvent {Ω : Type} (S : Finset Ω) : Option {ω // ω ∈ S} → Set Ω
  | none => (↑S : Set Ω)ᶜ
  | some ω => {ω.val}

/-- Keep the finitely many chosen labels and group their complement into one
outcome. The construction allows any outcome space with measurable singletons. -/
def retainedPauliPOVM {D : ℕ} {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (P : CountablePOVM D Ω) (S : Finset Ω) : FinitePOVM (Option {ω // ω ∈ S}) D :=
  finitePOVMOfPartition P (retainedPauliEvent S) (by
    intro j
    cases j with
    | none => exact S.measurableSet.compl
    | some j => exact measurableSet_singleton j.val) (by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact Set.disjoint_singleton_right.mpr fun h => h j.property
    | some i =>
      cases j with
      | none => exact Set.disjoint_singleton_left.mpr fun h => h i.property
      | some j =>
        exact Set.disjoint_singleton.mpr fun h => hij (congrArg some (Subtype.ext h))) (by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    classical
    by_cases h : ω ∈ S
    · exact ⟨some ⟨ω, h⟩, rfl⟩
    · exact ⟨none, h⟩)

/-- Each retained readout has exactly its original singleton Born probability,
and the extra outcome has the Born probability of the complement. -/
theorem retainedPauliPOVM_born {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : CountablePOVM D Ω) (S : Finset Ω)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (j : Option {ω // ω ∈ S}) :
    (povmRecordLaw (retainedPauliPOVM P S) ρ hρ).prob j =
      P.toEvent.born ρ (retainedPauliEvent S j) := rfl

end
end
end QuantumMachineLearning.Papers.InformationBounds21
