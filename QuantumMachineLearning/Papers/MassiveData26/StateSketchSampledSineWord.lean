module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSampledCompiler
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSineEncoding
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!

# Expand sampled sine queries into chronological phase calls

Each forward or adjoint sine SELECT is implemented by two distinct
controlled phase queries. The expanded matrix product uses the original fixed
CPP instructions. Its chronological record indices are exactly the initial
interval of length twice the CPP oracle count.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)
open scoped Kronecker

noncomputable section
@[expose] public section

/-- A fixed compiler instruction or a single controlled phase query. The
second flag is true for the later call of the underlying two-call SELECT. -/
inductive SampledSineCPPInstruction (J : Type)
  | fixed : CPPStep J → SampledSineCPPInstruction J
  | query : (adjoint second : Bool) → (record : ℕ) → SampledSineCPPInstruction J

/-- The matrix-product order puts later calls on the left. Each pair uses
consecutive records and its first call has the smaller index. -/
def sampledSineCPPInstructions {J : Type} :
    List (CPPStep J) → List (SampledSineCPPInstruction J)
  | [] => []
  | .forward :: ss =>
    .query false true (2 * (cppCounts ss).1 + 1) ::
      .query false false (2 * (cppCounts ss).1) :: sampledSineCPPInstructions ss
  | .backward :: ss =>
    .query true true (2 * (cppCounts ss).1 + 1) ::
      .query true false (2 * (cppCounts ss).1) :: sampledSineCPPInstructions ss
  | s :: ss => .fixed s :: sampledSineCPPInstructions ss

/-- Fixed gates do not consume sample records. -/
def SampledSineCPPInstruction.recordIndex {J : Type} :
    SampledSineCPPInstruction J → Option ℕ
  | .fixed _ => none
  | .query _ _ j => some j

/-- The phase records in actual execution order are exactly the allotted
segment, with no reuse or gaps, including for adjoint calls. -/
theorem sampledSineCPPInstructions_recordOrder {J : Type} (ss : List (CPPStep J)) :
    ((sampledSineCPPInstructions ss).filterMap SampledSineCPPInstruction.recordIndex).reverse =
      List.range (2 * (cppCounts ss).1) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp only [sampledSineCPPInstructions, List.filterMap_cons,
      SampledSineCPPInstruction.recordIndex, List.reverse_cons, ih, cppCounts]
    all_goals
      rw [Nat.mul_add, Nat.mul_one, show 2 * (cppCounts ss).1 + 2 =
        (2 * (cppCounts ss).1 + 1) + 1 by omega, List.range_succ, List.range_succ]

/-- Selection of a constant matrix agrees with tensoring it by the identity
on the family register. -/
theorem sampledSine_select_const_kronecker {J H : Type} [DecidableEq J] (V : Matrix H H ℂ) :
    select (fun _ : J => V) = (1 : Matrix J J ℂ) ⊗ₖ V := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> simp [select, hij]

/-- Lift a phase query through both ancillary registers of the CPP compiler. -/
def sampledSineCPPLift {J α : Type} [DecidableEq J] (V : Matrix (Bool × α) (Bool × α) ℂ) :
    Matrix (J × (Bool × (Bool × α))) (J × (Bool × (Bool × α))) ℂ :=
  select fun _ : J => (1 : Matrix Bool Bool ℂ) ⊗ₖ V

private theorem sampledSineCPPLift_mul {J α : Type} [Fintype J] [DecidableEq J] [Fintype α]
    (A B : Matrix (Bool × α) (Bool × α) ℂ) :
    sampledSineCPPLift (J := J) (A * B) =
      sampledSineCPPLift (J := J) A * sampledSineCPPLift (J := J) B := by
  simp only [sampledSineCPPLift, sampledSine_select_const_kronecker]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- In time order the forward SELECT uses the false-controlled negative
phase first. The adjoint uses the same pair in reverse order with adjoints. -/
def sampledSineIdealPrimitive {J α : Type} [DecidableEq J] [DecidableEq α]
    (a : α → ℝ) (adjoint second : Bool) :
    Matrix (J × (Bool × (Bool × α))) (J × (Bool × (Bool × α))) ℂ :=
  let F := diagonal (fun p : Bool × α => phase (if p.1 then a p.2 else 0))
  let B := diagonal (fun p : Bool × α => phase (if p.1 then 0 else -a p.2))
  sampledSineCPPLift (if adjoint then (if second then Bᴴ else Fᴴ)
    else (if second then F else B))

private theorem sampledSineIdealPrimitive_pair {J α : Type}
    [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α] (a : α → ℝ)
    (P Q : Matrix (Bool × α) (Bool × α) ℂ) (adjoint : Bool) :
    sampledSineIdealPrimitive (J := J) a adjoint true *
      sampledSineIdealPrimitive (J := J) a adjoint false =
        cppInstruction (select (stateSketchSineSelection a)) P Q
          (if adjoint then (.backward : CPPStep J) else .forward) := by
  cases adjoint
  · simp only [sampledSineIdealPrimitive, Bool.false_eq_true, ite_false, ite_true, cppInstruction]
    rw [← sampledSineCPPLift_mul, ← stateSketchSine_select_eq_controlled_phases]
    rfl
  · simp only [sampledSineIdealPrimitive, ite_true, Bool.false_eq_true, ite_false, cppInstruction]
    rw [← sampledSineCPPLift_mul, ← Matrix.conjTranspose_mul,
      ← stateSketchSine_select_eq_controlled_phases]
    rfl

/-- The fixed instructions and the independently supplied numbered phases
in matrix-product order. -/
def sampledSineCPPFactors {J α : Type} [DecidableEq J] [DecidableEq α]
    (P Q : Matrix (Bool × α) (Bool × α) ℂ)
    (primitive : Bool → Bool → ℕ →
      Matrix (J × (Bool × (Bool × α))) (J × (Bool × (Bool × α))) ℂ)
    (ss : List (CPPStep J)) :
    List (Matrix (J × (Bool × (Bool × α))) (J × (Bool × (Bool × α))) ℂ) :=
  (sampledSineCPPInstructions ss).map fun
    | .fixed step => cppInstruction 1 P Q step
    | .query adjoint second j => primitive adjoint second j

/-- Evaluate the two-call expansion with one independently supplied matrix
argument at each chronological query position. -/
def sampledSineCPPEvaluate {J α : Type}
    [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
    (P Q : Matrix (Bool × α) (Bool × α) ℂ)
    (primitive : Bool → Bool → ℕ →
      Matrix (J × (Bool × (Bool × α))) (J × (Bool × (Bool × α))) ℂ)
    (ss : List (CPPStep J)) :
    Matrix (J × (Bool × (Bool × α))) (J × (Bool × (Bool × α))) ℂ :=
  (sampledSineCPPFactors P Q primitive ss).prod

/-- Using the ideal controlled phases at the allocated positions gives the
same actual sine CPP unitary, including all adjoint occurrences. -/
theorem sampledSineCPPEvaluate_ideal {J α : Type}
    [Fintype J] [DecidableEq J] [Fintype α] [DecidableEq α]
    (a : α → ℝ) (P Q : Matrix (Bool × α) (Bool × α) ℂ) (ss : List (CPPStep J)) :
    sampledSineCPPEvaluate P Q
      (fun adjoint second _ => sampledSineIdealPrimitive (J := J) a adjoint second) ss =
        cppEvaluate (select (stateSketchSineSelection a)) P Q ss := by
  unfold sampledSineCPPEvaluate sampledSineCPPFactors
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp only [sampledSineCPPInstructions, List.map_cons, List.prod_cons,
      cppEvaluate, ih]
    · rfl
    · rfl
    · rw [← Matrix.mul_assoc, sampledSineIdealPrimitive_pair]
      rfl
    · rw [← Matrix.mul_assoc, sampledSineIdealPrimitive_pair]
      rfl
    · rfl

end
end
end QuantumMachineLearning.Papers.MassiveData26
