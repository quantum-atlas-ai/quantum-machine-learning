module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedRecordOrder
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedSampledWord
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSampledSineControl

/-!

# Matrix semantics of numbered nested phase instructions

Every phase instruction reads its own chronological record. The two fixed
instruction forms act on their own compiler layers. When the supplied
phase matrices are ideal, the numbered list evaluates to the source word.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)

noncomputable section
@[expose] public section

variable {J α : Type} [DecidableEq J] [DecidableEq α]

local notation "Inner" => J × (Bool × (Bool × α))
local notation "Outer" => J × (Bool × Inner)

/-- Evaluate a numbered instruction using the phase matrix at the supplied
global record, with its inner direction and outer adjoint flag. -/
def SampledSineNestedCPPInstruction.matrix (P Q : Matrix (Bool × α) (Bool × α) ℂ)
    (Pouter Qouter : Matrix Inner Inner ℂ)
    (primitive : Bool → Bool → Bool → ℕ → Matrix Inner Inner ℂ) :
    SampledSineNestedCPPInstruction J → Matrix Outer Outer ℂ
  | .outerFixed s => cppInstruction 1 Pouter Qouter s
  | .innerFixed adjoint s =>
      let A : Matrix Inner Inner ℂ := cppInstruction 1 P Q s
      nestedSampledSineLift (if adjoint then Aᴴ else A)
  | .query outerAdjoint innerAdjoint second q =>
      nestedSampledSineLift (primitive outerAdjoint innerAdjoint second q)

/-- A phase supplied to the numbered interpreter retains the exact inner
phase orientation, and an outer adjoint adjoints this entire factor. -/
def sampledSineNestedIdealPrimitive (a : α → ℝ)
    (outerAdjoint innerAdjoint second : Bool) (_ : ℕ) : Matrix Inner Inner ℂ :=
  let A := sampledSineIdealPrimitive (J := J) a innerAdjoint second
  if outerAdjoint then Aᴴ else A

/-- The outer adjoint switches the sign of the input angle to the inner
primitive. It leaves its control-coordinate relabelling intact. -/
theorem sampledSineNestedIdealPrimitive_eq_signed (a : α → ℝ)
    (outerAdjoint innerAdjoint second : Bool) (q : ℕ) :
    sampledSineNestedIdealPrimitive (J := J) a outerAdjoint innerAdjoint second q =
      sampledSineIdealPrimitive (J := J) (fun u => if outerAdjoint then -a u else a u)
        innerAdjoint second := by
  cases outerAdjoint
  · rfl
  · exact sampledSineIdealPrimitive_conjTranspose a innerAdjoint second

variable [Fintype J] [Fintype α]

/-- The phase in each numbered query is unitary for any window angles.
Both adjoint directions keep the same space and only select the signed phase. -/
theorem sampledSineNestedIdealPrimitive_unitary (a : α → ℝ)
    (out inn second : Bool) (q : ℕ) :
    sampledSineNestedIdealPrimitive (J := J) a out inn second q ∈ unitaryGroup Inner ℂ := by
  rw [sampledSineNestedIdealPrimitive_eq_signed, sampledSineIdealPrimitive_eq_singleControl]
  change nestedSampledSineLift (J := J) (sampledSineSingleControlPhase _ inn second) ∈
    unitaryGroup Inner ℂ
  exact nestedSampledSineLift_unitary (state_sketch_phase_unitary _)

private theorem cppInstruction_unitary_of_projectors {J H : Type}
    [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    {P Q : Matrix H H ℂ} (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (s : CPPStep J) :
    cppInstruction 1 P Q s ∈ unitaryGroup (J × (Bool × H)) ℂ := by
  simpa only [cppEvaluate, mul_one] using
    (cppEvaluate_unitary (unitaryGroup H ℂ).one_mem hP hQ [s])

/-- Each instruction is unitary when it acts with the actual CPP projectors
and the supplied phases are unitary on the inner workspace. -/
theorem SampledSineNestedCPPInstruction.matrix_unitary
    {P Q : Matrix (Bool × α) (Bool × α) ℂ} {Pouter Qouter : Matrix Inner Inner ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    {primitive : Bool → Bool → Bool → ℕ → Matrix Inner Inner ℂ}
    (hPrimitive : ∀ out inn second q, primitive out inn second q ∈ unitaryGroup Inner ℂ)
    (i : SampledSineNestedCPPInstruction J) :
    i.matrix P Q Pouter Qouter primitive ∈ unitaryGroup Outer ℂ := by
  cases i with
  | outerFixed step =>
      exact cppInstruction_unitary_of_projectors hPo hQo step
  | innerFixed out step =>
      apply nestedSampledSineLift_unitary
      have hA := cppInstruction_unitary_of_projectors hP hQ step
      cases out
      · exact hA
      · simpa only [Matrix.star_eq_conjTranspose, ite_true] using Unitary.star_mem hA
  | query out inn second q =>
      exact nestedSampledSineLift_unitary (hPrimitive out inn second q)

/-- The actual numbered nested word, with one matrix provided for each
chronological call. -/
def sampledSineNestedEvaluate (P Q : Matrix (Bool × α) (Bool × α) ℂ)
    (Pouter Qouter : Matrix Inner Inner ℂ)
    (primitive : Bool → Bool → Bool → ℕ → Matrix Inner Inner ℂ)
    (inner outer : List (CPPStep J)) : Matrix Outer Outer ℂ :=
  ((sampledSineNestedCPPInstructions inner outer).map
    (SampledSineNestedCPPInstruction.matrix P Q Pouter Qouter primitive)).prod

/-- Numbering the already constructed phase factors preserves their matrix
product, in both outer directions. -/
theorem sampledSineNestedEvaluate_ideal (a : α → ℝ) (P Q : Matrix (Bool × α) (Bool × α) ℂ)
    (Pouter Qouter : Matrix Inner Inner ℂ) (inner outer : List (CPPStep J)) :
    sampledSineNestedEvaluate P Q Pouter Qouter (sampledSineNestedIdealPrimitive a) inner outer =
      cppEvaluate (cppEvaluate (select (stateSketchSineSelection a)) P Q inner)
        Pouter Qouter outer := by
  let innerFactors := sampledSineCPPFactors P Q
    (fun adjoint second _ => sampledSineIdealPrimitive (J := J) a adjoint second) inner
  let interpret := SampledSineNestedCPPInstruction.matrix P Q Pouter Qouter
    (sampledSineNestedIdealPrimitive (J := J) a)
  have hforward (q : ℕ) :
      ((sampledSineCPPInstructions inner).map (sampledSineNestedForwardInstruction q)).map interpret =
        nestedSampledSineForwardSlot (J := J) innerFactors := by
    simp only [List.map_map, nestedSampledSineForwardSlot, innerFactors, sampledSineCPPFactors]
    apply List.map_congr_left
    intro i _
    cases i <;> rfl
  have hbackward (q : ℕ) :
      ((sampledSineCPPInstructions inner).reverse.map
        (sampledSineNestedBackwardInstruction q (sampledSineNestedRecordWidth inner))).map interpret =
        nestedSampledSineBackwardSlot (J := J) innerFactors := by
    simp only [List.map_map, nestedSampledSineBackwardSlot, innerFactors, sampledSineCPPFactors,
      ← List.map_reverse]
    apply List.map_congr_left
    intro i _
    cases i <;> rfl
  have hlist :
      (sampledSineNestedCPPInstructions inner outer).map interpret =
        nestedSampledSineCPPFactors Pouter Qouter innerFactors outer := by
    induction outer with
    | nil => rfl
    | cons i is ih =>
      cases i <;>
        simp only [sampledSineNestedCPPInstructions, nestedSampledSineCPPFactors,
          List.map_cons, List.map_append, hforward, hbackward, ih] <;> rfl
  change ((sampledSineNestedCPPInstructions inner outer).map interpret).prod = _
  rw [hlist, nestedSampledSineCPPFactors_prod]
  have hinner : innerFactors.prod = cppEvaluate (select (stateSketchSineSelection a)) P Q inner :=
    sampledSineCPPEvaluate_ideal a P Q inner
  rw [hinner]

/-- The source compiler swaps the projectors and data instructions for even
phase lists. The pair records which instructions and projector order to use. -/
def sampledSineSourceSchedule (φ : List ℝ) : Bool × List (CPPStep Bool) :=
  let steps := cppCompile (sourceRealFamily φ)
  if φ.length % 2 = 1 then (false, steps) else (true, steps.map cppSwapData)

/-- The chronological form of the actual two-layer source compilation. -/
def sampledSineNestedSourceEvaluate {α : Type} [Fintype α] [DecidableEq α]
    (P Q : Matrix (Bool × α) (Bool × α) ℂ)
    (Pouter Qouter : Matrix (Bool × (Bool × (Bool × α))) (Bool × (Bool × (Bool × α))) ℂ)
    (primitive : Bool → Bool → Bool → ℕ →
      Matrix (Bool × (Bool × (Bool × α))) (Bool × (Bool × (Bool × α))) ℂ)
    (φ ψ : List ℝ) :
    Matrix (Bool × (Bool × (Bool × (Bool × (Bool × α)))))
      (Bool × (Bool × (Bool × (Bool × (Bool × α))))) ℂ :=
  let inner := sampledSineSourceSchedule φ
  let outer := sampledSineSourceSchedule ψ
  sampledSineNestedEvaluate
    (if inner.1 then Q else P) (if inner.1 then P else Q)
    (if outer.1 then Qouter else Pouter) (if outer.1 then Pouter else Qouter)
    primitive inner.2 outer.2

/-- The numbered source word has the same ideal action as the two actual
source compilations, at both odd and even degrees in each layer. -/
theorem sampledSineNestedSourceEvaluate_ideal {α : Type} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (P Q : Matrix (Bool × α) (Bool × α) ℂ)
    (Pouter Qouter : Matrix (Bool × (Bool × (Bool × α))) (Bool × (Bool × (Bool × α))) ℂ)
    (φ ψ : List ℝ) :
    sampledSineNestedSourceEvaluate P Q Pouter Qouter (sampledSineNestedIdealPrimitive a) φ ψ =
      sourceRealWord (sourceRealWord (select (stateSketchSineSelection a)) P Q φ)
        Pouter Qouter ψ := by
  by_cases hφ : φ.length % 2 = 1 <;> by_cases hψ : ψ.length % 2 = 1 <;>
    simp [sampledSineNestedSourceEvaluate, sampledSineSourceSchedule, sourceRealWord, hφ, hψ] <;>
    exact sampledSineNestedEvaluate_ideal a _ _ _ _ _ _

end
end
end QuantumMachineLearning.Papers.MassiveData26
