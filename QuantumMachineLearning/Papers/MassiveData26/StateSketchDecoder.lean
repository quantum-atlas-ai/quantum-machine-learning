module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPreparationBlock

/-!

# Phase-sensitive decoding of the signed Walsh state

The data unitary of Zhao et al., arXiv:2604.07639v2, equation (378),
applies the inverse Walsh transform and removes the recorded sign mask.
Its extension through an isometry frame decodes the data in the same workspace.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube boolSign)
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- The data-register unitary after the amplification word. -/
def stateSketchDecoder (n : ℕ) (x : SignCube (Fin (2 ^ n))) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diagonal (fun i => (boolSign (x i) : ℂ)) * ((forrelationHadamard n)ᵀ).map Complex.ofReal

/-- Applying the decoder to the signed Walsh state recovers the prescribed normalized amplitudes. -/
theorem stateSketchDecoder_mulVec (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) :
    stateSketchDecoder n x *ᵥ stateSketchNormalizedWalsh n b x =
      fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ) := by
  rw [stateSketchDecoder, ← Matrix.mulVec_mulVec]
  exact state_sketch_decode_normalized_walsh n b x

/-- The decoder is unitary for every retained sign record. -/
theorem stateSketchDecoder_unitary (n : ℕ) (x : SignCube (Fin (2 ^ n))) :
    stateSketchDecoder n x ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  let H := forrelationHadamard n
  let S := diagonal fun i => (boolSign (x i) : ℂ)
  have hS : S ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    dsimp only [S]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    cases h : x i <;> simp [boolSign, h]
  have hstar : (Hᵀ.map Complex.ofReal)ᴴ = H.map Complex.ofReal := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.transpose_apply,
      Complex.star_def, Complex.conj_ofReal]
  have hF : Hᵀ.map Complex.ofReal ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hstar]
    change Hᵀ.map Complex.ofRealHom * H.map Complex.ofRealHom = 1
    rw [← Matrix.map_mul, show Hᵀ * H = 1 from forrelationHadamard_orthogonal n,
      Matrix.map_one] <;> simp
  exact (Matrix.unitaryGroup (Fin (2 ^ n)) ℂ).mul_mem hS hF

/-- Extend a data-register unitary on an isometry frame, with identity on the
orthogonal complement of the frame. -/
@[nolint unusedArguments]
def stateSketchFrameDecode {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I]
    (F : Matrix H I ℂ) (U : Matrix I I ℂ) : Matrix H H ℂ :=
  F * U * Fᴴ + (1 - F * Fᴴ)

set_option maxHeartbeats 600000 in
/-- The extension is unitary and acts on the frame as the given data unitary. -/
theorem stateSketchFrameDecode_spec {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {F : Matrix H I ℂ} (hF : IsIsometry F) {U : Matrix I I ℂ}
    (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    stateSketchFrameDecode F U ∈ Matrix.unitaryGroup H ℂ ∧
      stateSketchFrameDecode F U * F = F * U := by
  let Q := (1 : Matrix H H ℂ) - F * Fᴴ
  let A := F * U * Fᴴ
  have hF' : Fᴴ * F = 1 := hF
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hQF : Q * F = 0 := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hF', Matrix.mul_one, sub_self]
  have hFQ : Fᴴ * Q = 0 := by
    dsimp only [Q]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hF', Matrix.one_mul, sub_self]
  have hQadj : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hQsq : Q * Q = Q := by
    calc
      Q * Q = Q * (1 - F * Fᴴ) := rfl
      _ = Q := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQF, Matrix.zero_mul, sub_zero]
  have hAadj : Aᴴ = F * Uᴴ * Fᴴ := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hAself : Aᴴ * A = F * Fᴴ := by
    calc
      _ = (F * Uᴴ) * (Fᴴ * F) * U * Fᴴ := by
        rw [hAadj]
        dsimp only [A]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hF', Matrix.mul_one, Matrix.mul_assoc F Uᴴ U, hU', Matrix.mul_one]
  have hAadjQ : Aᴴ * Q = 0 := by
    rw [hAadj, Matrix.mul_assoc, hFQ, Matrix.mul_zero]
  have hQA : Q * A = 0 := by
    dsimp only [A]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQF, Matrix.zero_mul, Matrix.zero_mul]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    change (A + Q)ᴴ * (A + Q) = 1
    rw [Matrix.conjTranspose_add, hQadj, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hAself, hAadjQ, hQA, hQsq, add_zero, zero_add]
    dsimp only [Q]
    abel
  · change (A + Q) * F = F * U
    dsimp only [A]
    rw [Matrix.add_mul, hQF, add_zero, Matrix.mul_assoc, hF', Matrix.mul_one]

/-- The embedded output is the original data, with the phase convention fixed
by the signed Walsh transform. -/
theorem stateSketchFrameDecode_mulVec {H : Type} [Fintype H] [DecidableEq H]
    (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n)))
    {F : Matrix H (Fin (2 ^ n)) ℂ} (hF : IsIsometry F) :
    stateSketchFrameDecode F (stateSketchDecoder n x) *ᵥ
      (F *ᵥ stateSketchNormalizedWalsh n b x) =
      F *ᵥ (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ)) := by
  rw [Matrix.mulVec_mulVec, (stateSketchFrameDecode_spec hF (stateSketchDecoder_unitary n x)).2,
    ← Matrix.mulVec_mulVec, stateSketchDecoder_mulVec]

end
end
end QuantumMachineLearning.Papers.MassiveData26
