module

public import QuantumMachineLearning.Papers.MassiveData26.StrictDefectSquareRoot
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Qatlib.Foundations.OperatorErrors.OperatorError

/-!
# Replacing the encoded block of isometric columns

In D.24 of arXiv:2604.07639v2 the original encoded block and its target are
strict contractions. Their input defects have invertible positive square
roots. Rescaling the original orthogonal columns by the new defect root gives
new isometric columns with exactly the desired block.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]

noncomputable local instance exactEncodedColumnsMatrixCStar : CStarAlgebra (Matrix I I ℂ) where

noncomputable section
@[expose] public section

omit [DecidableEq H] in
private theorem exactEncodedColumns_isometry_norm_le (L : Matrix H I ℂ)
    (hL : Lᴴ * L = 1) : ‖L‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg L) zero_le_one).mp
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hL, one_pow]
  exact Qatlib.Foundations.OperatorErrors.OperatorError.l2_norm_one_le

omit [DecidableEq H] in
/-- For strict contractions, replace the block encoded by two ambient isometries.
The new columns remain isometric and are within a linear distance of the originals. -/
theorem exactEncodedColumns_reconstruct (L V : Matrix H I ℂ) (A : Matrix I I ℂ)
    (hL : Lᴴ * L = 1) (hV : Vᴴ * V = 1) (hA : ‖A‖ ≤ 3 / 4)
    (hB : ‖Lᴴ * V‖ ≤ 3 / 4) :
    ∃ W : Matrix H I ℂ, Wᴴ * W = 1 ∧ Lᴴ * W = A ∧
      ‖W - V‖ ≤ 5 / 2 * ‖A - Lᴴ * V‖ := by
  let B := Lᴴ * V
  let K := V - L * B
  let S := CFC.sqrt (1 - Bᴴ * B)
  let T := CFC.sqrt (1 - Aᴴ * A)
  let F := K * S⁻¹
  have hKorth : Lᴴ * K = 0 := by
    dsimp only [K, B]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hL, Matrix.one_mul, sub_self]
  have hKorth' : Kᴴ * L = 0 := by
    have he := congrArg Matrix.conjTranspose hKorth
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using he
  have hdecomp : V = L * B + K := by
    dsimp only [K]
    abel
  have hKGram : Kᴴ * K = 1 - Bᴴ * B := by
    calc
      Kᴴ * K = Kᴴ * V := by
        conv_rhs => rw [hdecomp]
        rw [Matrix.mul_add, ← Matrix.mul_assoc, hKorth', Matrix.zero_mul, zero_add]
      _ = 1 - Bᴴ * B := by
        dsimp only [K]
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, hV,
          Matrix.mul_assoc]
  obtain ⟨hBlo, _⟩ := strictDefect_gram_bounds B hB
  obtain ⟨hAlo, _⟩ := strictDefect_gram_bounds A hA
  have hfloor : IsStrictlyPositive ((1 / 4 : ℝ) • (1 : Matrix I I ℂ)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact isStrictlyPositive_algebraMap (by norm_num)
  have hBpos : IsStrictlyPositive (1 - Bᴴ * B) := hfloor.of_le hBlo
  have hApos : 0 ≤ 1 - Aᴴ * A := hfloor.nonneg.trans hAlo
  have hdet : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (hBpos.isUnit_cfcSqrt _)
  have hSH : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Bᴴ * B))).1.eq
  have hTH : Tᴴ = T :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Aᴴ * A))).1.eq
  have hSS : S * S = 1 - Bᴴ * B := CFC.sqrt_mul_sqrt_self _ hBpos.nonneg
  have hTT : T * T = 1 - Aᴴ * A := CFC.sqrt_mul_sqrt_self _ hApos
  have hFS : F * S = K := Matrix.nonsing_inv_mul_cancel_right S K hdet
  have hLF : Lᴴ * F = 0 := by
    dsimp only [F]
    rw [← Matrix.mul_assoc, hKorth, Matrix.zero_mul]
  have hFF' : Fᴴ * L = 0 := by
    have he := congrArg Matrix.conjTranspose hLF
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using he
  have hFF : Fᴴ * F = 1 := by
    calc
      Fᴴ * F = S⁻¹ * (Kᴴ * K) * S⁻¹ := by
        dsimp only [F]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hSH]
        simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hKGram, hSS]
      _ = 1 := by
        rw [← Matrix.mul_assoc S⁻¹, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul,
          Matrix.mul_nonsing_inv _ hdet]
  have hAA : (L * A)ᴴ * (L * A) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul]
    calc
      Aᴴ * Lᴴ * (L * A) = Aᴴ * (Lᴴ * L) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_one]
  have hAT : (L * A)ᴴ * (F * T) = 0 := by
    rw [Matrix.conjTranspose_mul]
    calc
      Aᴴ * Lᴴ * (F * T) = Aᴴ * (Lᴴ * F) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hLF, Matrix.mul_zero, Matrix.zero_mul]
  have hTA : (F * T)ᴴ * (L * A) = 0 := by
    have he := congrArg Matrix.conjTranspose hAT
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using he
  have hTT' : (F * T)ᴴ * (F * T) = 1 - Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, hTH]
    calc
      T * Fᴴ * (F * T) = T * (Fᴴ * F) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hFF, Matrix.mul_one, hTT]
  refine ⟨L * A + F * T, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      hAA, hAT, hTA, hTT']
    abel
  · rw [Matrix.mul_add, ← Matrix.mul_assoc Lᴴ L, ← Matrix.mul_assoc Lᴴ F, hL, hLF,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  have he : L * A + F * T - V = L * (A - B) + F * (T - S) := by
    conv_lhs => rw [hdecomp]
    rw [Matrix.mul_sub, Matrix.mul_sub, hFS]
    abel
  rw [he]
  calc
    ‖L * (A - B) + F * (T - S)‖ ≤ ‖L * (A - B)‖ + ‖F * (T - S)‖ :=
      norm_add_le _ _
    _ ≤ ‖A - B‖ + ‖T - S‖ := by
      exact add_le_add
        ((Matrix.l2_opNorm_mul L _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (exactEncodedColumns_isometry_norm_le L hL)))
        ((Matrix.l2_opNorm_mul F _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (exactEncodedColumns_isometry_norm_le F hFF)))
    _ ≤ 5 / 2 * ‖A - B‖ := by
      have hr := strictDefect_gram_sqrt_distance A B hA hB
      change ‖T - S‖ ≤ _ at hr
      linarith

end
end
end QuantumMachineLearning.Papers.MassiveData26
