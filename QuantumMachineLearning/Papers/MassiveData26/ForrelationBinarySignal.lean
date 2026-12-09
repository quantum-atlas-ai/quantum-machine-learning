module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryCompilation
import Mathlib.Tactic.NormNum

/-!
# Preparing and unpreparing the Forrelation signal qubit

The real-part frame is exactly the image of a computational basis
column under a single-qubit preparation. Its inverse converts the
terminal readout projector to a coordinate test.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (prepareLift)
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- A single-qubit unitary whose first column is the exact real-part signal. -/
def forrelationSignalPrep : Matrix Bool Bool ℂ :=
  Matrix.of (fun b c => if b && c then -realPartAmplitude b else realPartAmplitude b)

/-- The signal preparation includes the phase convention of the real-part frame. -/
theorem forrelationSignalPrep_unitary : forrelationSignalPrep ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext b c
  cases b <;> cases c <;>
    simp [forrelationSignalPrep, Matrix.mul_apply, realPartAmplitude] <;>
    apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im]

/-- Lift a unitary on the signal qubit, leaving the original oracle data fixed. -/
def forrelationSignalGate {I : Type} [DecidableEq I] (U : Matrix Bool Bool ℂ) :
    Matrix (Bool × I) (Bool × I) ℂ :=
  TensorGate U (1 : Matrix I I ℂ)

/-- The real-part frame is the preparation of the signal on a basis input column. -/
theorem forrelationAverageFrame_prepare {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    averageFrame (eventInputColumn i) =
      forrelationSignalGate forrelationSignalPrep * eventInputColumn (false, i) := by
  ext ⟨b, x⟩ j
  have h : averageFrame (eventInputColumn i) (b, x) j =
      if x = i then realPartAmplitude b else 0 := by
    rw [averageFrame, Matrix.mul_apply, Finset.sum_eq_single x]
    · simp [prepareLift, eventInputColumn, mul_ite]
    · intro y _ hy
      simp [prepareLift, Ne.symm hy]
    · simp
  rw [h]
  change _ = ∑ y : Bool × I, forrelationSignalGate forrelationSignalPrep (b, x) y *
    eventInputColumn (false, i) y j
  rw [Finset.sum_eq_single (false, i)]
  · simp [eventInputColumn, forrelationSignalGate, forrelationSignalPrep, tensorGate_apply, Matrix.one_apply, mul_ite]
  · intro y _ hy
    simp [eventInputColumn, hy]
  · simp

/-- Basis input with the signal and reusable work bits both false. -/
def forrelationCompiledZero (n k : ℕ) : QState (ForrelationCompiledWorkspace n k) :=
  forrelationWorkState (Ket (false, forrelationBinaryInput n k))

/-- The only preparation on the initialized registers is one signal gate. -/
def forrelationInitialRotation (n k : ℕ) :
    Matrix (ForrelationCompiledWorkspace n k) (ForrelationCompiledWorkspace n k) ℂ :=
  forrelationWorkLift (forrelationSignalGate forrelationSignalPrep)

/-- The physical initial rotation is one unitary on the signal wire. -/
theorem forrelationInitialRotation_unitary (n k : ℕ) :
    forrelationInitialRotation n k ∈ Matrix.unitaryGroup _ ℂ :=
  tensorGate_unitary (tensorGate_unitary forrelationSignalPrep_unitary (one_mem _)) (one_mem _)

/-- The initial rotation prepares exactly the signal state used in the proof of amplification. -/
theorem forrelation_initial_rotation_action (n k : ℕ) :
    ApplyGate (forrelationInitialRotation n k) (forrelationCompiledZero n k) = forrelationCompiledInput n k := by
  rw [forrelationInitialRotation, forrelationCompiledZero, forrelation_work_lift_action,
    forrelationCompiledInput, forrelationAverageFrame_prepare]
  have h : eventInputColumn (false, forrelationBinaryInput n k) *ᵥ Ket (0 : Fin 1) =
      Ket (false, forrelationBinaryInput n k) := by
    funext x
    simp [eventInputColumn, Matrix.mulVec, dotProduct, Qatlib.Foundations.PureStateMath.Ket]
  have hh := Matrix.mulVec_mulVec (Ket (0 : Fin 1))
    (forrelationSignalGate (I := ForrelationBinaryWorkspace n k) forrelationSignalPrep)
    (eventInputColumn (false, forrelationBinaryInput n k))
  rw [h] at hh
  exact congrArg forrelationWorkState hh

/-- The terminal basis test for a zero signal and initial oracle data. -/
def forrelationOutputBasisProjector (n k : ℕ) :
    Matrix (Bool × ForrelationBinaryWorkspace n k) (Bool × ForrelationBinaryWorkspace n k) ℂ :=
  rangeProjector (eventInputColumn (false, forrelationBinaryInput n k))

/-- The final signal rotation is the inverse of one single-qubit preparation. -/
def forrelationTerminalRotation (n k : ℕ) :
    Matrix (ForrelationCompiledWorkspace n k) (ForrelationCompiledWorkspace n k) ℂ :=
  forrelationWorkLift (forrelationSignalGate forrelationSignalPrepᴴ)

/-- The lifted inverse preparation is unitary. -/
theorem forrelationTerminalRotation_unitary (n k : ℕ) :
    forrelationTerminalRotation n k ∈ Matrix.unitaryGroup _ ℂ :=
  tensorGate_unitary (tensorGate_unitary (adjoint_unitary forrelationSignalPrep_unitary) (one_mem _)) (one_mem _)

/-- After the inverse signal preparation the accepting projector is the
computational-basis test, tensored with identity on the work bit. -/
theorem forrelation_terminal_rotation_intertwines (n k : ℕ) :
    forrelationTerminalRotation n k * forrelationCompiledAccept n k =
      forrelationWorkLift (forrelationOutputBasisProjector n k) * forrelationTerminalRotation n k := by
  let i := forrelationBinaryInput n k
  let S := forrelationSignalGate (I := ForrelationBinaryWorkspace n k) forrelationSignalPrep
  let D := forrelationOutputBasisProjector n k
  have hP : rangeProjector (averageFrame (eventInputColumn i)) = S * D * Sᴴ := by
    rw [forrelationAverageFrame_prepare]
    let F := eventInputColumn (false, i)
    change (S * F) * (S * F)ᴴ = S * (F * Fᴴ) * Sᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hunit : S ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary forrelationSignalPrep_unitary (one_mem _)
  have hS : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hunit
  have he : forrelationSignalGate (I := ForrelationBinaryWorkspace n k) forrelationSignalPrepᴴ = Sᴴ := by
    simp [S, forrelationSignalGate, tensorGate_conjTranspose]
  have hsx : Sᴴ * (S * D * Sᴴ) = D * Sᴴ := by
    calc
      _ = (Sᴴ * S) * (D * Sᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS, Matrix.one_mul]
  simp only [forrelationTerminalRotation, forrelationCompiledAccept, he, show
    forrelationBinaryInput n k = i from rfl, hP, forrelationWorkLift, tensorGate_mul, Matrix.one_mul, hsx]
  rfl

/-- The inverse signal rotation preserves the terminal projective probability. -/
theorem forrelation_terminal_rotated_probability (n k : ℕ) (ψ : QState (ForrelationCompiledWorkspace n k)) :
    ProjectiveBranchMass (forrelationWorkLift (forrelationOutputBasisProjector n k)) true
      (ApplyGate (forrelationTerminalRotation n k) ψ) =
      ProjectiveBranchMass (forrelationCompiledAccept n k) true ψ := by
  let V := forrelationTerminalRotation n k
  have hV : IsIsometry V :=
    (Matrix.mem_unitaryGroup_iff'.mp (forrelationTerminalRotation_unitary n k))
  simp only [ProjectiveBranchMass, ProjectiveBranch, ite_true]
  rw [← applyGate_mul, ← forrelation_terminal_rotation_intertwines n k, applyGate_mul]
  exact IsIsometry.measureProb_mulVec hV _

end
end
end QuantumMachineLearning.Papers.MassiveData26
