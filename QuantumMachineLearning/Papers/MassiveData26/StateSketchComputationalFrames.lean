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
open Qatlib.Concepts.BlockEncoding.LCU (prepareLift)
open Qatlib.Concepts.QspSimulation.Achievability (averageFrame realPartAmplitude)
open Qatlib.Concepts.QsvtCore.QsVtMain (sourceAverageClean cppCleanFrame)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState applyGate_relabelGate)
open scoped Classical BigOperators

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

end
end
end QuantumMachineLearning.Papers.MassiveData26
