module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchArcsinOrder
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm

/-!

# Stability of the compiled fixed-point word under oracle replacement

The two signal unitaries act on the same data space and share the two
projectors. The error of the full compiled word is at most the query count
times the operator norm of the signal replacement.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.Execution.WorkspaceCP (adjoint_unitary)
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_one_le l2_norm_unitary_le_one)
open scoped Matrix.Norms.L2Operator Kronecker

noncomputable section
@[expose] public section

private theorem cpp_select_constant_kronecker {J I : Type} [DecidableEq J]
    (A : Matrix I I ℂ) : select (fun _ : J => A) = (1 : Matrix J J ℂ) ⊗ₖ A := by
  ext ⟨j, a⟩ ⟨k, b⟩
  change (if j = k then A a b else 0) = (1 : Matrix J J ℂ) j k * A a b
  rw [Matrix.one_apply]
  split <;> simp

private theorem cpp_query_lift_sub_le {J H : Type} [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
    (A B : Matrix H H ℂ) :
    ‖select (fun _ : J => (1 : Matrix Bool Bool ℂ) ⊗ₖ A) -
      select (fun _ : J => (1 : Matrix Bool Bool ℂ) ⊗ₖ B)‖ ≤ ‖A - B‖ := by
  rw [cpp_select_constant_kronecker, cpp_select_constant_kronecker,
    kronecker_sub_right, kronecker_sub_right, l2_norm_kronecker, l2_norm_kronecker]
  calc
    _ ≤ 1 * (‖(1 : Matrix Bool Bool ℂ)‖ * ‖A - B‖) :=
      mul_le_mul_of_nonneg_right l2_norm_one_le (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) l2_norm_one_le

/-- Running a fixed CPP instruction list with two unitary oracles changes
its evaluation by at most the number of forward and adjoint calls times the
distance of the two oracles. The projector and phase gates remain exact. -/
theorem stateSketch_cpp_oracle_replacement_le {J H : Type} [Fintype J] [DecidableEq J]
    [Fintype H] [DecidableEq H] {A B P Q : Matrix H H ℂ}
    (hA : A ∈ unitaryGroup H ℂ) (hB : B ∈ unitaryGroup H ℂ)
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (ss : List (CPPStep J)) :
    ‖cppEvaluate A P Q ss - cppEvaluate B P Q ss‖ ≤ (cppCounts ss).1 * ‖A - B‖ := by
  induction ss with
  | nil => simp [cppEvaluate, cppCounts]
  | cons s ss ih =>
    let V := cppInstruction A P Q s
    let W := cppInstruction B P Q s
    let X := cppEvaluate A P Q ss
    let Y := cppEvaluate B P Q ss
    have hX : ‖X‖ ≤ 1 := l2_norm_unitary_le_one (cppEvaluate_unitary hA hP hQ ss)
    have hW : ‖W‖ ≤ 1 := by
      apply l2_norm_unitary_le_one
      simpa only [W, cppEvaluate, mul_one] using cppEvaluate_unitary hB hP hQ [s]
    have hdiff : V * X - W * Y = (V - W) * X + W * (X - Y) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    have hstep : ‖V * X - W * Y‖ ≤ ‖V - W‖ + ‖X - Y‖ := by
      rw [hdiff]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hX)
      · exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hW)
    change ‖V * X - W * Y‖ ≤ _
    refine hstep.trans ?_
    have hsum := add_le_add (le_refl ‖V - W‖) ih
    refine hsum.trans ?_
    cases s with
    | projectorP => simp [V, W, cppInstruction, cppCounts]
    | projectorQ => simp [V, W, cppInstruction, cppCounts]
    | phase f => simp [V, W, cppInstruction, cppCounts]
    | forward =>
      have hu := cpp_query_lift_sub_le (J := J) A B
      simp only [V, W, cppInstruction, cppCounts, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
    | backward =>
      have hu := cpp_query_lift_sub_le (J := J) Aᴴ Bᴴ
      rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at hu
      simp only [V, W, cppInstruction, cppCounts, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith

/-- The real phase family inherits the same bound for either choice of the
compiler's parity convention. -/
theorem stateSketch_sourceRealWord_oracle_replacement_le {H : Type} [Fintype H] [DecidableEq H]
    {A B P Q : Matrix H H ℂ} (hA : A ∈ unitaryGroup H ℂ) (hB : B ∈ unitaryGroup H ℂ)
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q) (Φ : List ℝ) :
    ‖sourceRealWord A P Q Φ - sourceRealWord B P Q Φ‖ ≤ (Φ.length : ℝ) * ‖A - B‖ := by
  unfold sourceRealWord
  by_cases hpar : Φ.length % 2 = 1
  · simp only [hpar, ite_true]
    have h := stateSketch_cpp_oracle_replacement_le hA hB hP hQ (cppCompile (sourceRealFamily Φ))
    simpa only [cppCompile_counts, sourceRealFamily, List.length_map] using h
  · simp only [hpar, ite_false, cppEvaluate_swapData]
    have h := stateSketch_cpp_oracle_replacement_le
      (show Aᴴ ∈ unitaryGroup H ℂ from adjoint_unitary hA)
      (show Bᴴ ∈ unitaryGroup H ℂ from adjoint_unitary hB) hQ hP (cppCompile (sourceRealFamily Φ))
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose] at h
    simpa only [cppCompile_counts, sourceRealFamily, List.length_map] using h

end
end
end QuantumMachineLearning.Papers.MassiveData26
