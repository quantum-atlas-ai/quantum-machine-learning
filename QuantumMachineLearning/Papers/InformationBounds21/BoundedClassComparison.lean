module

public import QuantumMachineLearning.Papers.InformationBounds21.AverageCaseSimulation
public import QuantumMachineLearning.Papers.InformationBounds21.BoundedPredictionClass

/-!
# Average-case comparison for an arbitrary finite-input model class

Theorem 1 of arXiv:2101.02464v2 compares coherent queries and classical
training samples. This version allows infinitely many possible targets
while keeping the classical input and output alphabets finite and
using squared prediction risk. The learner uses a packing of the
whole class selected independently of the actual target.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators Classical ComplexOrder MatrixOrder

noncomputable section
@[expose] public section

/-- A coherent predictor that handles every member of the bounded class
gives one classical learner for the whole class with the indicated number
of noisy training samples. The candidate packing is internal to the proof. -/
theorem bounded_class_average_case_comparison {C X Y O R : Type} [Nonempty C]
    [Fintype X] [Fintype Y] [Fintype O] [Fintype R] [DecidableEq X] [DecidableEq Y] [DecidableEq R]
    {n : ℕ} (T : ℕ) (input : FinDist X) (target : C → X → ℝ) (hbounded : ∀ c x, |target c x| ≤ 1)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (initial : QueryMemoryMatrix n R) (hinit : initial.PosSemidef) (htrace : initial.trace = 1)
    (query : ℕ → C → QueryMemoryMatrix n R →ₗ[ℂ] QueryMemoryMatrix n R)
    (hpos : ∀ i c A, A.PosSemidef → (query i c A).PosSemidef)
    (htr : ∀ i c A, (query i c A).trace = A.trace)
    (hmemory : ∀ i c d A r s,
      (returnedRegisterBlock (query i c A) r s).trace =
        (returnedRegisterBlock (query i d A) r s).trace)
    (E : O → QueryMemoryMatrix n R) (hE : ∀ o, (E o).PosSemidef) (hcomplete : ∑ o, E o = 1)
    (prediction : O → X → ℝ)
    (hquantum : ∀ c, (2 : ℝ) / 3 ≤ ∑ o, if predictionRisk input (target c) (prediction o) ≤ ε
      then (trace (E o * Nat.rec (motive := fun _ => QueryMemoryMatrix n R)
        initial (fun i A => query i c A) T)).re else 0)
    (readout : Y → ℝ) (hread : ∀ y, |readout y| ≤ 1)
    (outcome : C → X → FinDist Y) (hmean : ∀ c x, (outcome c x).expect readout = target c x) :
    let M := ⌈128 * ((n * T : ℕ) * Real.log 4 + Real.log (3 / δ)) / ε⌉₊
    ∃ learner : (Fin M → X × Y) → X → ℝ, ∀ c,
      (trainingPairLaw input (outcome c)).probEvent (fun record =>
        12 * ε ≤ predictionRisk input (learner record) (target c)) ≤ δ := by
  obtain ⟨S, hS, hsep, hcover⟩ := exists_bounded_prediction_pack_cover input (Set.range target)
    (fun f hf x => by obtain ⟨c, rfl⟩ := hf; exact hbounded c x) (by positivity : 0 < 4 * ε)
  have hcover' (c : C) := hcover (target c) ⟨c, rfl⟩
  have hk : 0 < S.card := by
    obtain ⟨x, hx, _⟩ := hcover' (Classical.choice (inferInstance : Nonempty C))
    exact Finset.card_pos.mpr ⟨x, hx⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let candidate (i : Fin S.card) : X → ℝ := (e i).val
  have hinj : Function.Injective candidate := fun _ _ h => e.injective (Subtype.ext h)
  have hpack (i j : Fin S.card) (hij : i ≠ j) :
      4 * ε < predictionRisk input (candidate i) (candidate j) :=
    hsep _ (e i).property _ (e j).property (fun h => hij (hinj h))
  have hrepresented (i : Fin S.card) : ∃ c, target c = candidate i := hS _ (e i).property
  choose rep hrep using hrepresented
  have hf (i x) : |candidate i x| ≤ 1 := by rw [← hrep i]; exact hbounded (rep i) x
  obtain ⟨learner, hlearner⟩ := finite_average_case_classical_comparison hk T input candidate ε δ
    hε hδ hpack initial hinit htrace (fun i j => query i (rep j))
    (fun i j => hpos i (rep j)) (fun i j => htr i (rep j)) (fun i j l => hmemory i (rep j) (rep l))
    E hE hcomplete prediction (fun j => by simpa only [hrep j] using hquantum (rep j)) readout hread hf
  refine ⟨learner, fun c => hlearner (target c) (hbounded c) ?_ (outcome c) (hmean c)⟩
  obtain ⟨f, hfS, hdist⟩ := hcover' c
  exact ⟨e.symm ⟨f, hfS⟩, by simpa only [candidate, Equiv.apply_symm_apply] using hdist⟩

end
end
end QuantumMachineLearning.Papers.InformationBounds21
