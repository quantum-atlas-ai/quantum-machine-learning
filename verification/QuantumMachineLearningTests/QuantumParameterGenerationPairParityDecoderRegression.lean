import QuantumMachineLearning.QuantumParameterGeneration.PairParityDecoder

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

-- Literal arbitrary-record and arbitrary-spin inverse consumers.
example (ι : Type*) (x : (ι → ((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) ×
    (Bool × Bool)) :
    (pairParityRecordEquiv ι).symm (pairParityRecordEquiv ι x) = x :=
  (pairParityRecordEquiv ι).symm_apply_apply x

example (ι : Type*) (s : ι → Bool × Bool)
    (y : (ι → (Bool × Bool) × (Bool × Bool)) × (Bool × Bool)) :
    pairParityRecordEquiv ι ((pairParityRecordEquiv ι).symm (s, y)) = (s, y) :=
  (pairParityRecordEquiv ι).apply_symm_apply (s, y)

-- All physical bits remain in the actual alphabet; nuisance is not dropped.
example : Fintype.card (PairParityRecord (Fin 0)) = 4 := by
  norm_num [pairParityRecord_card]
example : Fintype.card (PairParityRecord (Fin 1)) = 256 := by
  norm_num [pairParityRecord_card]
example : Fintype.card (PairParityNuisance (Fin 1)) = 64 := by
  norm_num [pairParityNuisance_card]
example : Fintype.card (PairParityRecord (Fin 10)) = 2^62 := by
  norm_num [pairParityRecord_card]
example : Fintype.card (PairParityNuisance (Fin 10)) = 2^42 := by
  norm_num [pairParityNuisance_card]
example : pairRecordScale (Fin 10) (PairParityNuisance (Fin 10)) = (2:ℝ)^62 := by
  rw [pairParityRecordScale (Fin 10)]
  norm_num

-- A global bit changes both parities; a local free bit changes just its cell.
example :
    (pairParityRecordEquiv (Fin 1)
      ((fun _ => (((false,false),false),((false,false),false))), (true,false))).1 0 =
      (true,true) := rfl
example :
    (pairParityRecordEquiv (Fin 1)
      ((fun _ => (((true,false),false),((false,false),false))), (false,false))).1 0 =
      (true,false) := rfl
example :
    (pairParityRecordEquiv (Fin 1)).symm
      ((fun _ => (true,false)), ((fun _ => ((false,true),(true,true))), (true,false))) =
      ((fun _ => (((false,true),true),((true,true),true))), (true,false)) := rfl

-- A nonzero correlated law has the density 7/4 at an all-positive record.
example :
    pairParityProbability (fun _ : Fin 1 => (1/4:ℝ))
      (fun _ => (1/4:ℝ)) (fun _ => (1/4:ℝ))
      ((fun _ => (((false,false),false),((false,false),false))), (false,false)) =
      (7/1024:ℝ) := by
  norm_num [pairParityProbability_formula, pairProductWeight,
    Fin.prod_univ_one, pairSpinWeight, kernelSpin, pairParityDecodeTriple]

-- The physical zero-mass boundary is retained in the original 256-slot law.
example :
    pairParityProbability (fun _ : Fin 1 => (1/2:ℝ))
      (fun _ => (1/2:ℝ)) (fun _ => (0:ℝ))
      ((fun _ => (((false,false),true),((false,false),true))), (false,false)) = 0 := by
  norm_num [pairParityProbability_formula, pairProductWeight,
    Fin.prod_univ_one, pairSpinWeight, kernelSpin, pairParityDecodeTriple]

example :
    (∀ x : PairParityRecord (Fin 1),
      0 ≤ pairParityProbability (fun _ => (1/2:ℝ)) (fun _ => (1/2:ℝ)) (fun _ => 0) x) ∧
    (∑ x : PairParityRecord (Fin 1),
      pairParityProbability (fun _ => (1/2:ℝ)) (fun _ => (1/2:ℝ)) (fun _ => 0) x) = 1 := by
  apply pairParityProbability_is_law
  intro i
  norm_num [pairSpinAdmissible]

-- Literal full-record squared error, not a sum only over the four pair outcomes.
example (a b c u v w : Fin 1 → ℝ) :
    (∑ x : ((Fin 1 → ((Bool × Bool) × Bool) × ((Bool × Bool) × Bool)) × (Bool × Bool)),
      (pairRecordProb (pairParityRecordEquiv (Fin 1)) a b c x -
        pairRecordProb (pairParityRecordEquiv (Fin 1)) u v w x)^2) =
      pairKernelContrast a b c u v w / 256 := by
  simpa only [pairParityProbability, Fintype.card_fin,
    show (2:ℝ)^(6*1+2) = 256 by norm_num] using
    pairParityProbability_sq_dist a b c u v w

#print axioms pairParityRecordEquiv
#print axioms pairParityRecord_card
#print axioms pairParityProbability_is_law
#print axioms pairParityProbability_sq_dist

end Qatlib.QuantumParameterGeneration
