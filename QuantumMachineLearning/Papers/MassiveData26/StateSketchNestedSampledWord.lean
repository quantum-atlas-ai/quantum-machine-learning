module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSampledSineWord
public import Qatlib.Concepts.QsvtCore.QsVtMain.LengthQSVT

/-!

# Nest sampled sine SELECT slots into complete inner sampled words

Every forward or backward SELECT slot of an outer actual CPP word is expanded
into the complete factor list of an inner sampled sine word. A forward slot
keeps the inner matrix-product order. A backward slot reverses the whole inner
factor word and takes the conjugate transpose of every factor. The lift acts
as the identity on the two outer CPP registers.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.QsvtCore.QsVtMain
open scoped Kronecker

noncomputable section
@[expose] public section

/-- Lift one inner factor through the outer CPP family and control registers. -/
def nestedSampledSineLift {J H : Type} [DecidableEq J]
    (V : Matrix H H ℂ) :
    Matrix (J × (Bool × H)) (J × (Bool × H)) ℂ :=
  select fun _ : J => (1 : Matrix Bool Bool ℂ) ⊗ₖ V

@[nolint unusedArguments]
private theorem nestedSampledSineLift_mul {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] (A B : Matrix H H ℂ) :
    nestedSampledSineLift (J := J) (A * B) =
      nestedSampledSineLift (J := J) A * nestedSampledSineLift (J := J) B := by
  simp only [nestedSampledSineLift, sampledSine_select_const_kronecker]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

private theorem nestedSampledSineLift_one {J H : Type} [DecidableEq J] [DecidableEq H] :
    nestedSampledSineLift (J := J) (1 : Matrix H H ℂ) = 1 := by
  simp only [nestedSampledSineLift, sampledSine_select_const_kronecker, Matrix.one_kronecker_one]

/-- Inert outer CPP registers preserve unitarity of each inner factor. -/
theorem nestedSampledSineLift_unitary {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {A : Matrix H H ℂ} (hA : A ∈ unitaryGroup H ℂ) :
    nestedSampledSineLift (J := J) A ∈ unitaryGroup (J × (Bool × H)) ℂ := by
  have hstar : (nestedSampledSineLift (J := J) A)ᴴ = nestedSampledSineLift (J := J) Aᴴ := by
    simp only [nestedSampledSineLift, sampledSine_select_const_kronecker,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose] at hA ⊢
  rw [hstar, ← nestedSampledSineLift_mul, hA, nestedSampledSineLift_one]

/-- The product of a lifted list is the lift of its product. -/
private theorem nestedSampledSineLift_list_prod {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H]
    (fs : List (Matrix H H ℂ)) :
    (fs.map (nestedSampledSineLift (J := J))).prod =
      nestedSampledSineLift (J := J) fs.prod := by
  induction fs with
  | nil => simp [nestedSampledSineLift_one]
  | cons f fs ih =>
    simp only [List.map_cons, List.prod_cons, ih, ← nestedSampledSineLift_mul]

/-- The adjoint of a list product is the product of its reversed, termwise
conjugate-transposed factors. -/
private theorem matrix_list_prod_conjTranspose {H : Type} [Fintype H] [DecidableEq H]
    (fs : List (Matrix H H ℂ)) :
    fs.prodᴴ = (fs.reverse.map Matrix.conjTranspose).prod := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    simp only [List.prod_cons, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_nil, Matrix.conjTranspose_mul, ih, mul_one]

/-- A forward slot keeps every inner factor in its original matrix-product
order. -/
@[nolint unusedArguments]
def nestedSampledSineForwardSlot {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H]
    (fs : List (Matrix H H ℂ)) :
    List (Matrix (J × (Bool × H)) (J × (Bool × H)) ℂ) :=
  fs.map (nestedSampledSineLift (J := J))

/-- A backward slot reverses the complete inner factor word and then takes
the conjugate transpose of each factor. -/
@[nolint unusedArguments]
def nestedSampledSineBackwardSlot {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H]
    (fs : List (Matrix H H ℂ)) :
    List (Matrix (J × (Bool × H)) (J × (Bool × H)) ℂ) :=
  (fs.reverse.map Matrix.conjTranspose).map (nestedSampledSineLift (J := J))

/-- A complete forward expansion evaluates to the forward outer SELECT with
the inner factor product as its oracle. -/
theorem nestedSampledSineForwardSlot_prod {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] (fs : List (Matrix H H ℂ)) :
    (nestedSampledSineForwardSlot (J := J) fs).prod =
      cppInstruction fs.prod (1 : Matrix H H ℂ) 1 (.forward : CPPStep J) := by
  exact nestedSampledSineLift_list_prod fs

/-- The backward instruction uses the adjoint of the complete inner word. -/
theorem nestedSampledSineBackwardSlot_prod {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] (fs : List (Matrix H H ℂ)) :
    (nestedSampledSineBackwardSlot (J := J) fs).prod =
      cppInstruction fs.prod (1 : Matrix H H ℂ) 1 (.backward : CPPStep J) := by
  simp only [nestedSampledSineBackwardSlot, nestedSampledSineLift_list_prod,
    ← matrix_list_prod_conjTranspose]
  rfl

/-- The outer actual CPP sequence expands every oracle slot to one complete
inner factor list. Fixed outer instructions remain fixed outer instructions. -/
def nestedSampledSineCPPFactors {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (inner : List (Matrix H H ℂ)) :
    List (CPPStep J) → List (Matrix (J × (Bool × H)) (J × (Bool × H)) ℂ)
  | [] => []
  | .forward :: ss =>
    nestedSampledSineForwardSlot (J := J) inner ++ nestedSampledSineCPPFactors P Q inner ss
  | .backward :: ss =>
    nestedSampledSineBackwardSlot (J := J) inner ++ nestedSampledSineCPPFactors P Q inner ss
  | .projectorP :: ss =>
    cppInstruction 1 P Q .projectorP :: nestedSampledSineCPPFactors P Q inner ss
  | .projectorQ :: ss =>
    cppInstruction 1 P Q .projectorQ :: nestedSampledSineCPPFactors P Q inner ss
  | .phase φ :: ss =>
    cppInstruction 1 P Q (.phase φ) :: nestedSampledSineCPPFactors P Q inner ss

/-- Replacing every outer SELECT slot by its complete inner factor word
recovers the outer CPP evaluation whose oracle is the inner factor product. -/
theorem nestedSampledSineCPPFactors_prod {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] (P Q : Matrix H H ℂ)
    (inner : List (Matrix H H ℂ)) (outer : List (CPPStep J)) :
    (nestedSampledSineCPPFactors P Q inner outer).prod =
      cppEvaluate inner.prod P Q outer := by
  induction outer with
  | nil => rfl
  | cons step ss ih =>
    cases step <;>
      simp only [nestedSampledSineCPPFactors, List.prod_cons, List.prod_append,
        nestedSampledSineForwardSlot_prod, nestedSampledSineBackwardSlot_prod,
        cppEvaluate, ih] <;> rfl

/-- The sampled factor list for the inner source word keeps its parity
convention, including the swapped instructions in the even case. -/
def sampledSineSourceFactors {α : Type} [DecidableEq α]
    (a : α → ℝ) (P Q : Matrix (Bool × α) (Bool × α) ℂ) (φ : List ℝ) :
    List (Matrix (Bool × (Bool × (Bool × α))) (Bool × (Bool × (Bool × α))) ℂ) :=
  let primitive adjoint second (_ : ℕ) :=
    sampledSineIdealPrimitive (J := Bool) a adjoint second
  if φ.length % 2 = 1 then
    sampledSineCPPFactors P Q primitive (cppCompile (sourceRealFamily φ))
  else
    sampledSineCPPFactors Q P primitive ((cppCompile (sourceRealFamily φ)).map cppSwapData)

/-- The sampled sine instructions with their ideal phase matrices evaluate
to the actual source inner unitary in both parity cases. -/
theorem sampledSineSourceFactors_prod {α : Type} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (P Q : Matrix (Bool × α) (Bool × α) ℂ) (φ : List ℝ) :
    (sampledSineSourceFactors a P Q φ).prod =
      sourceRealWord (select (stateSketchSineSelection a)) P Q φ := by
  by_cases h : φ.length % 2 = 1
  · simp only [sampledSineSourceFactors, sourceRealWord, ite_eq_left h]
    exact sampledSineCPPEvaluate_ideal a P Q _
  · simp only [sampledSineSourceFactors, sourceRealWord, ite_eq_right h]
    exact sampledSineCPPEvaluate_ideal a Q P _

/-- Expand both layers of the deterministic source word into individual
phase matrices and fixed CPP factors. -/
def nestedSampledSineSourceFactors {H : Type} [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (inner : List (Matrix H H ℂ)) (ψ : List ℝ) :
    List (Matrix (Bool × (Bool × H)) (Bool × (Bool × H)) ℂ) :=
  if ψ.length % 2 = 1 then
    nestedSampledSineCPPFactors P Q inner (cppCompile (sourceRealFamily ψ))
  else
    nestedSampledSineCPPFactors Q P inner ((cppCompile (sourceRealFamily ψ)).map cppSwapData)

/-- The outer source parity convention survives complete substitution of
the actual inner sine factors, including whole-word adjoints. -/
theorem nestedSampledSineSourceFactors_prod {H : Type} [Fintype H] [DecidableEq H]
    (P Q : Matrix H H ℂ) (inner : List (Matrix H H ℂ)) (ψ : List ℝ) :
    (nestedSampledSineSourceFactors P Q inner ψ).prod =
      sourceRealWord inner.prod P Q ψ := by
  by_cases h : ψ.length % 2 = 1
  · simp only [nestedSampledSineSourceFactors, sourceRealWord, ite_eq_left h]
    exact nestedSampledSineCPPFactors_prod _ _ _ _
  · simp only [nestedSampledSineSourceFactors, sourceRealWord, ite_eq_right h]
    exact nestedSampledSineCPPFactors_prod _ _ _ _

/-- With the actual inner phase family, the fully expanded two-layer list
implements the deterministic nested CPP source unitary. -/
theorem nestedSampledSine_source_words_prod {α : Type} [Fintype α] [DecidableEq α]
    (a : α → ℝ) (Pinner Qinner : Matrix (Bool × α) (Bool × α) ℂ)
    (Pouter Qouter :
      Matrix (Bool × (Bool × (Bool × α))) (Bool × (Bool × (Bool × α))) ℂ)
    (φ ψ : List ℝ) :
    (nestedSampledSineSourceFactors Pouter Qouter
      (sampledSineSourceFactors a Pinner Qinner φ) ψ).prod =
      sourceRealWord (sourceRealWord (select (stateSketchSineSelection a)) Pinner Qinner φ)
        Pouter Qouter ψ := by
  rw [nestedSampledSineSourceFactors_prod, sampledSineSourceFactors_prod]

end
end
end QuantumMachineLearning.Papers.MassiveData26
