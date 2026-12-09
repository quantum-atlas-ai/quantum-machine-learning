module

public import Qatlib.Concepts.QsvtCore.QsVtMain.CPPPhaseCompiler

/-!

# Chronological records for the CPP compiler

The pinned compiler puts the head instruction on the left of the matrix
product, so the tail acts first on the input. In a sampled word, the head
query uses the record numbered by the number of queries in the tail.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.QsvtCore.QsVtMain

noncomputable section
@[expose] public section

/-- The chronological list of query directions, with true denoting an adjoint
call and false denoting a forward call. -/
def sampledCPPQueryDirections {J : Type} : List (CPPStep J) → List Bool
  | [] => []
  | .forward :: ss => sampledCPPQueryDirections ss ++ [false]
  | .backward :: ss => sampledCPPQueryDirections ss ++ [true]
  | _ :: ss => sampledCPPQueryDirections ss

/-- The list includes one record position for each oracle instruction in the
pinned compiler. -/
theorem sampledCPPQueryDirections_length {J : Type} (ss : List (CPPStep J)) :
    (sampledCPPQueryDirections ss).length = (cppCounts ss).1 := by
  induction ss with
  | nil => rfl
  | cons s ss ih => cases s <;> simp [sampledCPPQueryDirections, cppCounts, ih]

/-- The raw list of factors, in pinned matrix-product order. The two record
families already act on the whole compiler workspace. -/
def sampledCPPFactors {J H : Type} [DecidableEq J] [DecidableEq H]
    (P Q : Matrix H H ℂ)
    (forward backward : ℕ → Matrix (J × (Bool × H)) (J × (Bool × H)) ℂ) :
    List (CPPStep J) → List (Matrix (J × (Bool × H)) (J × (Bool × H)) ℂ)
  | [] => []
  | .projectorP :: ss =>
    cppInstruction 1 P Q .projectorP :: sampledCPPFactors P Q forward backward ss
  | .projectorQ :: ss =>
    cppInstruction 1 P Q .projectorQ :: sampledCPPFactors P Q forward backward ss
  | .phase φ :: ss =>
    cppInstruction 1 P Q (.phase φ) :: sampledCPPFactors P Q forward backward ss
  | .forward :: ss => forward (cppCounts ss).1 :: sampledCPPFactors P Q forward backward ss
  | .backward :: ss => backward (cppCounts ss).1 :: sampledCPPFactors P Q forward backward ss

/-- Indexed phase-sketch records are only read at the compiler's chronological
query positions, including adjoint calls. -/
theorem sampledCPPFactors_congr {J H : Type} [DecidableEq J] [DecidableEq H]
    (P Q : Matrix H H ℂ)
    (f g f' g' : ℕ → Matrix (J × (Bool × H)) (J × (Bool × H)) ℂ)
    (ss : List (CPPStep J))
    (hf : ∀ j < (cppCounts ss).1, f j = f' j)
    (hg : ∀ j < (cppCounts ss).1, g j = g' j) :
    sampledCPPFactors P Q f g ss = sampledCPPFactors P Q f' g' ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have htail : (cppCounts ss).1 ≤ (cppCounts (s :: ss)).1 := by
      cases s <;> simp [cppCounts]
    have ht := ih (fun j hj => hf j (hj.trans_le htail)) (fun j hj => hg j (hj.trans_le htail))
    cases s with
    | forward => rw [sampledCPPFactors, sampledCPPFactors, ht, hf _ (by simp [cppCounts])]
    | backward => rw [sampledCPPFactors, sampledCPPFactors, ht, hg _ (by simp [cppCounts])]
    | projectorP => simp only [sampledCPPFactors, ht]
    | projectorQ => simp only [sampledCPPFactors, ht]
    | phase φ => simp only [sampledCPPFactors, ht]

/-- Replacing the sampled primitives by their exact bases recovers the original
pinned CPP matrix product with the same fixed instructions. -/
theorem sampledCPPFactors_ideal_product {J H : Type} [Fintype J] [Fintype H]
    [DecidableEq J] [DecidableEq H] (U P Q : Matrix H H ℂ) (ss : List (CPPStep J)) :
    (sampledCPPFactors P Q
      (fun _ => cppInstruction U P Q (.forward : CPPStep J))
      (fun _ => cppInstruction U P Q (.backward : CPPStep J)) ss).prod = cppEvaluate U P Q ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp only [sampledCPPFactors, List.prod_cons, cppEvaluate, ih] <;> rfl

end
end
end QuantumMachineLearning.Papers.MassiveData26
