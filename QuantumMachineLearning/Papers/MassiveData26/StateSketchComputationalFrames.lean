module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedPreparationChannel
public import Qatlib.Foundations.PureStateMath.Tensor

/-!

# Fixed computational frames for nested state preparation

Both averaged signal registers keep their actual complex phase. Two other
ancillas remain clean, and the right sine register has the prescribed signed
imaginary amplitudes. The transitions use single-qubit gates and the data
Hadamard word.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.EncodingCore (relabelGate_mem_unitary)
open Qatlib.Concepts.BlockEncoding.LCU (prepareLift select)
open Qatlib.Concepts.Execution.WorkspaceCP (rangeProjector)
open Qatlib.Concepts.QspSimulation.Achievability (averageFrame realPartAmplitude)
open Qatlib.Concepts.QsvtCore.QsVtMain (sourceAverageClean cppCleanFrame cppNot cppInstruction)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState applyGate_relabelGate)
open scoped Classical BigOperators Kronecker

noncomputable section
@[expose] public section

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Workspace(" n ")" => (Bool × (Bool × (Bool × (Bool × (Bool × Data(n))))))

private theorem prepareLift_mulVec_eq_tensor {B I : Type} [Fintype I] [DecidableEq I]
    (a : QState B) (v : QState I) :
    prepareLift a *ᵥ v = TensorState a v := by
  funext p
  rcases p with ⟨b, i⟩
  simp [prepareLift, Matrix.mulVec, dotProduct, TensorState, ite_mul]

private theorem sourceAverageClean_mulVec_eq_tensor {H I : Type} [Fintype H] [Fintype I]
    (F : Matrix H I ℂ) (v : QState I) :
    sourceAverageClean F *ᵥ v =
      TensorState realPartAmplitude (TensorState (Ket false) (F *ᵥ v)) := by
  rw [sourceAverageClean, averageFrame, ← Matrix.mulVec_mulVec, prepareLift_mulVec_eq_tensor]
  congr 1
  funext p
  rcases p with ⟨b, i⟩
  cases b <;> simp [cppCleanFrame, TensorState, Matrix.mulVec, dotProduct,
    Qatlib.Foundations.PureStateMath.Ket]

private theorem stateSketchNestedPreparationInput_tensor (n : ℕ) :
    stateSketchNestedPreparationInput n =
      TensorState realPartAmplitude (TensorState (Ket false)
        (TensorState realPartAmplitude (TensorState (Ket false)
          (TensorState stateSketchSineRightAmplitude (Uniform (Data(n))))))) := by
  rw [stateSketchNestedPreparationInput, sourceAverageClean_mulVec_eq_tensor,
    ← Matrix.mulVec_mulVec, sourceAverageClean_mulVec_eq_tensor, stateSketchSineRightFrame]
  have hcol : stateSketchUniformColumn n *ᵥ Ket () = Uniform (Data(n)) := by
    funext i
    simp [stateSketchUniformColumn, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  rw [hcol, prepareLift_mulVec_eq_tensor]

private theorem stateSketchNestedPreparationTarget_tensor (n : ℕ) (b : Data(n) → ℝ) :
    stateSketchNestedPreparationTarget n b =
      TensorState realPartAmplitude (TensorState (Ket false)
        (TensorState realPartAmplitude (TensorState (Ket false)
          (TensorState stateSketchSineLeftAmplitude
            (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ)))))) := by
  rw [stateSketchNestedPreparationTarget, sourceAverageClean_mulVec_eq_tensor,
    sourceAverageClean_mulVec_eq_tensor, stateSketchSineLeftFrame, prepareLift_mulVec_eq_tensor]

/-- The fixed one-qubit gate that prepares the averaged signal from zero. -/
def stateSketchAverageSignalGate : Matrix Bool Bool ℂ :=
  Matrix.of fun b c => if b && c then -realPartAmplitude false else realPartAmplitude false

private theorem stateSketchAverageSignalGate_unitary :
    stateSketchAverageSignalGate ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp only [stateSketchAverageSignalGate, Matrix.mul_apply, Fintype.sum_bool,
      Matrix.conjTranspose_apply, Matrix.of_apply, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ite_false, ite_true, Matrix.one_apply] <;>
    apply Complex.ext <;> norm_num [realPartAmplitude, Complex.mul_re, Complex.mul_im]

private theorem stateSketchAverageSignalGate_ket :
    ApplyGate stateSketchAverageSignalGate (Ket false) = realPartAmplitude := by
  funext b
  rw [applyGate_eq_mulVec_ket]
  cases b <;> simp [stateSketchAverageSignalGate, realPartAmplitude]

/-- The fixed one-qubit gate realizing the signed imaginary sine input. -/
def stateSketchSineInputGate : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b : Bool => if b then -Complex.I else Complex.I) * Hadamard

private theorem stateSketchSineInputGate_unitary :
    stateSketchSineInputGate ∈ Matrix.unitaryGroup Bool ℂ := by
  unfold stateSketchSineInputGate
  apply (Matrix.unitaryGroup Bool ℂ).mul_mem _ hadamard_unitary
  apply diagonal_mem_unitaryGroup
  intro b
  cases b <;> simp

private theorem stateSketchSineInputGate_ket :
    ApplyGate stateSketchSineInputGate (Ket false) = stateSketchSineRightAmplitude := by
  rw [stateSketchSineInputGate, applyGate_mul, applyGate_hadamard_ket_false]
  funext b
  cases b <;> simp [ApplyGate, Matrix.mulVec_diagonal, Plus, Hadamard,
    stateSketchSineRightAmplitude, stateSketchSinePreparationScale]

private theorem stateSketchSineLeftAmplitude_eq_hadamard :
    ApplyGate Hadamard (Ket false) = stateSketchSineLeftAmplitude := by
  rw [applyGate_hadamard_ket_false]
  funext b
  cases b <;> simp [Plus, Hadamard, stateSketchSineLeftAmplitude, stateSketchSinePreparationScale]

/-- The fixed five-ancilla frame with a specified final sine gate and data gate. -/
def stateSketchComputationalFrameGate (n : ℕ) (S : Matrix Bool Bool ℂ)
    (D : Matrix (Data(n)) (Data(n)) ℂ) : Matrix (Workspace(n)) (Workspace(n)) ℂ :=
  TensorGate stateSketchAverageSignalGate (TensorGate 1
    (TensorGate stateSketchAverageSignalGate (TensorGate 1 (TensorGate S D))))

private theorem stateSketchComputationalFrameGate_unitary (n : ℕ)
    {S : Matrix Bool Bool ℂ} {D : Matrix (Data(n)) (Data(n)) ℂ}
    (hS : S ∈ Matrix.unitaryGroup Bool ℂ) (hD : D ∈ Matrix.unitaryGroup (Data(n)) ℂ) :
    stateSketchComputationalFrameGate n S D ∈ Matrix.unitaryGroup (Workspace(n)) ℂ :=
  tensorGate_unitary stateSketchAverageSignalGate_unitary (tensorGate_unitary (unitaryGroup _ _).one_mem
    (tensorGate_unitary stateSketchAverageSignalGate_unitary (tensorGate_unitary (unitaryGroup _ _).one_mem
      (tensorGate_unitary hS hD))))

/-- The data Hadamard followed by the right sine frame prepares the nested input. -/
def stateSketchComputationalInputGate (n : ℕ) : Matrix (Workspace(n)) (Workspace(n)) ℂ :=
  stateSketchComputationalFrameGate n stateSketchSineInputGate
    (relabelGate (forrelationAddressEquiv n).symm (HadamardN n))

/-- The left sine frame preserves the data vector. Its adjoint removes the fixed frame. -/
def stateSketchComputationalTargetGate (n : ℕ) : Matrix (Workspace(n)) (Workspace(n)) ℂ :=
  stateSketchComputationalFrameGate n Hadamard 1

theorem stateSketchComputationalInputGate_unitary (n : ℕ) :
    stateSketchComputationalInputGate n ∈ Matrix.unitaryGroup (Workspace(n)) ℂ :=
  stateSketchComputationalFrameGate_unitary n stateSketchSineInputGate_unitary
    (relabelGate_mem_unitary (hadamardN_unitary n) (forrelationAddressEquiv n).symm)

theorem stateSketchComputationalTargetGate_unitary (n : ℕ) :
    stateSketchComputationalTargetGate n ∈ Matrix.unitaryGroup (Workspace(n)) ℂ :=
  stateSketchComputationalFrameGate_unitary n hadamard_unitary (unitaryGroup _ _).one_mem

/-- Append five zero ancillas to an address-register vector. -/
def stateSketchComputationalWorkspaceState (n : ℕ) (v : QState (Data(n))) : QState (Workspace(n)) :=
  TensorState (Ket false) (TensorState (Ket false)
    (TensorState (Ket false) (TensorState (Ket false) (TensorState (Ket false) v))))

theorem stateSketchComputationalInputGate_prepares (n : ℕ) :
    ApplyGate (stateSketchComputationalInputGate n)
      (stateSketchComputationalWorkspaceState n
        (relabelState (forrelationAddressEquiv n).symm (Ket (ZeroStr n)))) =
      stateSketchNestedPreparationInput n := by
  have hUniform : relabelState (forrelationAddressEquiv n).symm (Uniform (Reg n)) =
      Uniform (Data(n)) := by
    funext i
    simp [relabelState, Uniform]
  simp only [stateSketchComputationalInputGate, stateSketchComputationalFrameGate,
    stateSketchComputationalWorkspaceState, applyGate_tensorGate, applyGate_one,
    stateSketchAverageSignalGate_ket, stateSketchSineInputGate_ket, applyGate_relabelGate,
    applyGate_hadamardN_ket_zero, hUniform, stateSketchNestedPreparationInput_tensor]

theorem stateSketchComputationalTargetGate_prepares (n : ℕ) (b : Data(n) → ℝ) :
    ApplyGate (stateSketchComputationalTargetGate n)
      (stateSketchComputationalWorkspaceState n
        (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))) =
      stateSketchNestedPreparationTarget n b := by
  simp only [stateSketchComputationalTargetGate, stateSketchComputationalFrameGate,
    stateSketchComputationalWorkspaceState, applyGate_tensorGate, applyGate_one,
    stateSketchAverageSignalGate_ket, stateSketchSineLeftAmplitude_eq_hadamard,
    stateSketchNestedPreparationTarget_tensor]

local notation "Inner(" n ")" => (Bool × (Bool × (Bool × Data(n))))

/-- The basis change for either outer source projector. The right branch
also rotates the data zero address to the uniform column. -/
def stateSketchOuterFrameGate (n : ℕ) (right : Bool) : Matrix (Inner(n)) (Inner(n)) ℂ :=
  TensorGate stateSketchAverageSignalGate (TensorGate 1
    (TensorGate (if right then stateSketchSineInputGate else Hadamard)
      (if right then relabelGate (forrelationAddressEquiv n).symm (HadamardN n) else 1)))

/-- The outer frame change is unitary on both source branches. -/
theorem stateSketchOuterFrameGate_unitary (n : ℕ) (right : Bool) :
    stateSketchOuterFrameGate n right ∈ Matrix.unitaryGroup (Inner(n)) ℂ := by
  have hS : (if right then stateSketchSineInputGate else Hadamard) ∈
      Matrix.unitaryGroup Bool ℂ := by
    cases right
    · exact hadamard_unitary
    · exact stateSketchSineInputGate_unitary
  have hD : (if right then relabelGate (forrelationAddressEquiv n).symm (HadamardN n) else 1) ∈
      Matrix.unitaryGroup (Data(n)) ℂ := by
    cases right
    · exact (unitaryGroup _ _).one_mem
    · exact relabelGate_mem_unitary (hadamardN_unitary n) (forrelationAddressEquiv n).symm
  exact tensorGate_unitary stateSketchAverageSignalGate_unitary
    (tensorGate_unitary (unitaryGroup _ _).one_mem (tensorGate_unitary hS hD))

private def stateSketchOuterLeftBasis (n : ℕ) : Data(n) ↪ Inner(n) where
  toFun i := (false, false, false, i)
  inj' := fun _ _ h => congrArg (fun x : Inner(n) => x.2.2.2) h

private def stateSketchOuterRightBasis (n : ℕ) : Unit ↪ Inner(n) where
  toFun _ := (false, false, false, (forrelationAddressEquiv n).symm (ZeroStr n))
  inj' := fun _ _ _ => Subsingleton.elim _ _

/-- The all-zero test for the three inner flags. The input projector also
tests the data zero address. -/
def stateSketchOuterBasisProjector (n : ℕ) (right : Bool) : Matrix (Inner(n)) (Inner(n)) ℂ :=
  diagonal (fun x => if x.1 = false ∧ x.2.1 = false ∧ x.2.2.1 = false ∧
      (right = true → x.2.2.2 = (forrelationAddressEquiv n).symm (ZeroStr n)) then 1 else 0)

private theorem mulVec_ket_column {I J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I J ℂ) (i : I) (j : J) : (A *ᵥ Ket j) i = A i j := by
  classical
  simp [Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket, mul_ite]

private theorem stateSketch_frame_range_conjugate {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℂ) (F : Matrix I J ℂ) (e : J ↪ I)
    (hF : ∀ j, F *ᵥ Ket j = ApplyGate A (Ket (e j))) :
    rangeProjector F = A * diagonal (fun x => if x ∈ Set.range e then (1 : ℂ) else 0) * Aᴴ := by
  classical
  let E : Matrix I J ℂ := Matrix.of fun i j => if i = e j then 1 else 0
  have hE (j : J) : E *ᵥ Ket j = Ket (e j) := by
    funext i
    rw [mulVec_ket_column]
    rfl
  have hFA : F = A * E := by
    ext i j
    rw [← mulVec_ket_column F i j, ← mulVec_ket_column (A * E) i j,
      hF, ← Matrix.mulVec_mulVec, hE]
    rfl
  have hdiag : rangeProjector E = diagonal (fun x => if x ∈ Set.range e then (1 : ℂ) else 0) := by
    ext x y
    rw [rangeProjector, Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hp : y = x
    · subst y
      by_cases hx : x ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hx
        rw [Finset.sum_eq_single j]
        · simp [E]
        · intro j' _ hj'
          have hne : e j ≠ e j' := fun h => hj' (e.injective h).symm
          simp [E, hne]
        · simp
      · have hne (j : J) : x ≠ e j := fun h => hx ⟨j, h.symm⟩
        simp [E, hne, hx]
    · have hxy : x ≠ y := Ne.symm hp
      rw [ite_eq_right hxy]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hx : x = e j
      · have hy : y ≠ e j := fun h => hxy (hx.trans h.symm)
        simp [E, hy]
      · simp [E, hx]
  rw [hFA, rangeProjector, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc A E,
    ← rangeProjector, hdiag]

private theorem stateSketch_outerLeft_column (n : ℕ) (i : Data(n)) :
    sourceAverageClean (stateSketchSineLeftFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ) *ᵥ Ket i =
      ApplyGate (stateSketchOuterFrameGate n false) (Ket (stateSketchOuterLeftBasis n i)) := by
  rw [sourceAverageClean_mulVec_eq_tensor, stateSketchSineLeftFrame, prepareLift_mulVec_eq_tensor]
  change _ = ApplyGate (stateSketchOuterFrameGate n false) (Ket (false, false, false, i))
  simp only [stateSketchOuterFrameGate, Bool.false_eq_true, ite_false, ← tensorState_ket_ket,
    applyGate_tensorGate, applyGate_one, stateSketchAverageSignalGate_ket,
    stateSketchSineLeftAmplitude_eq_hadamard]

private theorem stateSketch_outerRight_column (n : ℕ) (i : Unit) :
    (sourceAverageClean (stateSketchSineRightFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ) *
      stateSketchUniformColumn n) *ᵥ Ket i =
      ApplyGate (stateSketchOuterFrameGate n true) (Ket (stateSketchOuterRightBasis n i)) := by
  cases i
  rw [← Matrix.mulVec_mulVec, sourceAverageClean_mulVec_eq_tensor, stateSketchSineRightFrame,
    prepareLift_mulVec_eq_tensor]
  have hcol : stateSketchUniformColumn n *ᵥ Ket () = Uniform (Data(n)) := by
    funext j
    rw [mulVec_ket_column]
    rfl
  have hUniform : relabelState (forrelationAddressEquiv n).symm (Uniform (Reg n)) =
      Uniform (Data(n)) := by
    funext j
    simp [relabelState, Uniform]
  have hzero : relabelState (forrelationAddressEquiv n).symm (Ket (ZeroStr n)) =
      Ket ((forrelationAddressEquiv n).symm (ZeroStr n)) := by
    funext j
    have he : (forrelationAddressEquiv n) j = ZeroStr n ↔
        j = (forrelationAddressEquiv n).symm (ZeroStr n) := (forrelationAddressEquiv n).eq_symm_apply.symm
    simp only [relabelState, Equiv.symm_symm, Function.comp_apply,
      Qatlib.Foundations.PureStateMath.Ket, he]
  change _ = ApplyGate (stateSketchOuterFrameGate n true)
    (Ket (false, false, false, (forrelationAddressEquiv n).symm (ZeroStr n)))
  simp only [stateSketchOuterFrameGate, ite_true, ← tensorState_ket_ket, applyGate_tensorGate,
    applyGate_one, stateSketchAverageSignalGate_ket, stateSketchSineInputGate_ket, hcol,
    ← hzero, applyGate_relabelGate, applyGate_hadamardN_ket_zero, hUniform]

/-- The source outer range projectors are the computational basis tests
conjugated by the corresponding frame change. -/
theorem stateSketch_outer_rangeProjector_basis (n : ℕ) (right : Bool) :
    (if right then
      rangeProjector (sourceAverageClean
        (stateSketchSineRightFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ) * stateSketchUniformColumn n)
    else
      rangeProjector (sourceAverageClean
        (stateSketchSineLeftFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ))) =
      stateSketchOuterFrameGate n right * stateSketchOuterBasisProjector n right *
        (stateSketchOuterFrameGate n right)ᴴ := by
  cases right
  · change rangeProjector _ = _
    rw [stateSketch_frame_range_conjugate _ _ (stateSketchOuterLeftBasis n)
      (stateSketch_outerLeft_column n)]
    have hpred (x : Inner(n)) : x ∈ Set.range (stateSketchOuterLeftBasis n) ↔
        x.1 = false ∧ x.2.1 = false ∧ x.2.2.1 = false := by
      rcases x with ⟨a, b, c, i⟩
      constructor
      · rintro ⟨j, h⟩
        cases h
        exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨ha, hb, hc⟩
        change a = false at ha
        change b = false at hb
        change c = false at hc
        subst a
        subst b
        subst c
        exact ⟨i, rfl⟩
    simp only [stateSketchOuterBasisProjector, hpred, Bool.false_eq_true, false_implies, and_true]
  · change rangeProjector _ = _
    rw [stateSketch_frame_range_conjugate _ _ (stateSketchOuterRightBasis n)
      (stateSketch_outerRight_column n)]
    have hpred (x : Inner(n)) : x ∈ Set.range (stateSketchOuterRightBasis n) ↔
        x.1 = false ∧ x.2.1 = false ∧ x.2.2.1 = false ∧
          x.2.2.2 = (forrelationAddressEquiv n).symm (ZeroStr n) := by
      rcases x with ⟨a, b, c, i⟩
      constructor
      · rintro ⟨j, h⟩
        cases j
        cases h
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨ha, hb, hc, hd⟩
        change a = false at ha
        change b = false at hb
        change c = false at hc
        change i = (forrelationAddressEquiv n).symm (ZeroStr n) at hd
        subst a
        subst b
        subst c
        subst i
        exact ⟨(), rfl⟩
    simp only [stateSketchOuterBasisProjector, hpred, true_implies]

private theorem stateSketch_outer_cppNot_terms {H : Type} [DecidableEq H]
    (P : Matrix H H ℂ) :
    cppNot P = (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - P) + PauliX ⊗ₖ P := by
  ext ⟨s, c⟩ ⟨t, d⟩
  cases s <;> cases t <;> simp [cppNot, Matrix.one_apply, PauliX, permMatrix]

private theorem stateSketch_outer_cppNot_rotate {H : Type} [Fintype H] [DecidableEq H]
    (A P : Matrix H H ℂ) (hA : A ∈ unitaryGroup H ℂ) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ A) * cppNot P *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ Aᴴ) = cppNot (A * P * Aᴴ) := by
  have hu : A * Aᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hA)
  have hcomp : A * (1 - P) * Aᴴ = 1 - A * P * Aᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hu]
  rw [stateSketch_outer_cppNot_terms, stateSketch_outer_cppNot_terms]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hcomp]

/-- With the outer family and output flag untouched, the frame change
conjugates the basis-controlled flip to the actual outer CPP instruction. -/
theorem stateSketch_outer_cpp_projector_basis (n : ℕ) (right : Bool)
    (other : Matrix (Inner(n)) (Inner(n)) ℂ) :
    let A : Matrix (Workspace(n)) (Workspace(n)) ℂ :=
      TensorGate 1 (TensorGate 1 (stateSketchOuterFrameGate n right))
    (if right then cppInstruction 1
      (rangeProjector (sourceAverageClean
        (stateSketchSineRightFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ) * stateSketchUniformColumn n))
      other .projectorP
    else cppInstruction 1 other
      (rangeProjector (sourceAverageClean
        (stateSketchSineLeftFrame : Matrix (Bool × Data(n)) (Data(n)) ℂ))) .projectorQ) =
    A * select (fun _ : Bool => cppNot (stateSketchOuterBasisProjector n right)) * Aᴴ := by
  let A := stateSketchOuterFrameGate n right
  let P := stateSketchOuterBasisProjector n right
  have hP := stateSketch_outer_rangeProjector_basis n right
  have hA := stateSketchOuterFrameGate_unitary n right
  have h (H : Matrix (Inner(n)) (Inner(n)) ℂ) (hH : H = A * P * Aᴴ) :
      select (fun _ : Bool => cppNot H) =
        TensorGate 1 (TensorGate 1 A) *
          select (fun _ : Bool => cppNot P) * (TensorGate 1 (TensorGate 1 A))ᴴ := by
    rw [hH, ← stateSketch_outer_cppNot_rotate A P hA]
    simp only [TensorGate, sampledSine_select_const_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  cases right <;> exact h _ hP

end
end
end QuantumMachineLearning.Papers.MassiveData26
