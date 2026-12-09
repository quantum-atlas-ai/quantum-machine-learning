module

public import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
public import Mathlib.Analysis.Matrix.Order
import Qatlib.Foundations.OperatorErrors.OperatorError
import Mathlib.Tactic.Abel

/-!
# Near-identity comparison of isometric columns

The operator on the two ambient ranges extends across their complements
before taking a polar factor. Its distance from the identity is controlled
by the difference of the two sets of columns.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_one_le)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section
@[expose] public section

/-- Rectangular matrices with orthonormal columns. -/
@[nolint unusedArguments]
abbrev IsometryMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (V : Matrix n k ℂ) : Prop := IsIsometry V

/-- The outgoing isometry on the old range and the projected transport on the complement. -/
def transportMatrix {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n]
    (V W : Matrix n k ℂ) : Matrix n n ℂ :=
  W * Vᴴ + (1 - rangeProjector W) * (1 - rangeProjector V)

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

omit [DecidableEq n] in
private theorem rangeProjector_mul_isometry {V : Matrix n k ℂ} (hV : IsometryMatrix V) :
    rangeProjector V * V = V := by
  rw [rangeProjector, Matrix.mul_assoc, show Vᴴ * V = 1 from hV, Matrix.mul_one]

omit [Fintype n] [DecidableEq n] [DecidableEq k] in
private theorem rangeProjector_adjoint (V : Matrix n k ℂ) :
    (rangeProjector V)ᴴ = rangeProjector V := by
  simp only [rangeProjector, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- This comparison sends the original frame to the replacement. -/
theorem transportMatrix_mulVec {V W : Matrix n k ℂ} (hV : IsometryMatrix V) :
    transportMatrix V W * V = W := by
  have hzero : (1 - rangeProjector V) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, rangeProjector_mul_isometry hV, sub_self]
  rw [transportMatrix, Matrix.add_mul, Matrix.mul_assoc W,
    show Vᴴ * V = 1 from hV, Matrix.mul_one, Matrix.mul_assoc (1 - rangeProjector W),
    hzero, Matrix.mul_zero, add_zero]

/-- The comparison adjoint sends the replacement frame to the original. -/
theorem transportMatrix_conjTranspose_mulVec {V W : Matrix n k ℂ} (hW : IsometryMatrix W) :
    (transportMatrix V W)ᴴ * W = V := by
  have he : (transportMatrix V W)ᴴ = transportMatrix W V := by
    simp only [transportMatrix, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      rangeProjector_adjoint]
  rw [he, transportMatrix_mulVec hW]

omit [DecidableEq n] in
private theorem isometry_norm_le_one {V : Matrix n k ℂ} (hV : IsometryMatrix V) : ‖V‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, show Vᴴ * V = 1 from hV, one_pow]
  exact l2_norm_one_le

private theorem complement_norm_le_one {V : Matrix n k ℂ} (hV : IsometryMatrix V) :
    ‖(1 : Matrix n n ℂ) - rangeProjector V‖ ≤ 1 := by
  have hmul : rangeProjector V * rangeProjector V = rangeProjector V := by
    unfold rangeProjector
    calc
      (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [show Vᴴ * V = 1 from hV, Matrix.mul_one]
  have hstar : IsStarProjection (rangeProjector V) :=
    isStarProjection_iff'.2 ⟨hmul, rangeProjector_adjoint V⟩
  exact hstar.one_sub.norm_le

/-- The comparison has deviation at most twice the difference between the two frames. -/
theorem transportMatrix_norm_sub_one_le {V W : Matrix n k ℂ}
    (hV : IsometryMatrix V) (hW : IsometryMatrix W) :
    ‖transportMatrix V W - 1‖ ≤ 2 * ‖W - V‖ := by
  have hVV : Vᴴ * (1 - rangeProjector V) = 0 := by
    rw [rangeProjector, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      show Vᴴ * V = 1 from hV, Matrix.one_mul, sub_self]
  have hcross : rangeProjector W * (1 - rangeProjector V) =
      W * (W - V)ᴴ * (1 - rangeProjector V) := by
    unfold rangeProjector at hVV ⊢
    rw [Matrix.conjTranspose_sub]
    simp only [Matrix.mul_assoc, Matrix.sub_mul, hVV, sub_zero]
  have he : transportMatrix V W - 1 =
      (W - V) * Vᴴ - rangeProjector W * (1 - rangeProjector V) := by
    rw [transportMatrix, Matrix.sub_mul (1 : Matrix n n ℂ) (rangeProjector W),
      Matrix.one_mul, Matrix.sub_mul (W : Matrix n k ℂ) V, rangeProjector]
    abel
  rw [he, hcross]
  have ha : ‖(W - V) * Vᴴ‖ ≤ ‖W - V‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) (isometry_norm_le_one hV)
  have hb : ‖W * (W - V)ᴴ * (1 - rangeProjector V)‖ ≤ ‖W - V‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (complement_norm_le_one hV)).trans ?_)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_left (norm_nonneg _) (isometry_norm_le_one hW)
  linarith [norm_sub_le ((W - V) * Vᴴ) (W * (W - V)ᴴ * (1 - rangeProjector V))]

/-- The Gram matrix of the comparison fixes the old isometric columns. -/
theorem transportMatrix_conjTranspose_mul_self_mulVec {V W : Matrix n k ℂ}
    (hV : IsometryMatrix V) (hW : IsometryMatrix W) :
    (transportMatrix V W)ᴴ * transportMatrix V W * V = V := by
  rw [Matrix.mul_assoc, transportMatrix_mulVec hV,
    transportMatrix_conjTranspose_mulVec hW]

/-- The exact facts required from a matrix polar decomposition of `M`.

This structure deliberately does not assert existence.  A consumer must supply a positive square
root of `Mᴴ * M`, its polar factor, and the spectral square-root estimate. -/
structure PolarFactor {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (M : Matrix n n ℂ) where
  /-- The positive square root of `Mᴴ * M`. -/
  abs : Matrix n n ℂ
  /-- The polar factor of `M`. -/
  polar : Matrix n n ℂ
  /-- The positive square root is nonnegative. -/
  abs_nonneg : 0 ≤ abs
  /-- The positive square root is self-adjoint. -/
  abs_isSelfAdjoint : IsSelfAdjoint abs
  /-- The positive square root squares to `Mᴴ * M`. -/
  abs_mul_abs : abs * abs = Mᴴ * M
  /-- A vector fixed by the square of the positive square root is fixed by the square root. -/
  abs_mul_of_abs_mul_abs_mul_eq :
    ∀ X : Matrix n k ℂ, abs * abs * X = X → abs * X = X
  /-- The polar factor multiplies the positive square root to `M`. -/
  polar_mul_abs : polar * abs = M
  /-- The polar factor satisfies both unitary identities. -/
  polar_unitary : polarᴴ * polar = 1 ∧ polar * polarᴴ = 1
  /-- The positive square root stays within the deviation of `M` from the identity. -/
  abs_norm_sub_one_le : ‖abs - 1‖ ≤ ‖M - 1‖

/-- The polar factor transports `V` to `W` and stays within four times the column distance. -/
theorem polarFactor_transport {n k : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {V W : Matrix n k ℂ}
    (hV : IsometryMatrix V) (hW : IsometryMatrix W)
    (hpolar : PolarFactor (k := k) (transportMatrix V W)) :
    hpolar.polar * V = W ∧
      ‖hpolar.polar - 1‖ ≤ 4 * ‖W - V‖ := by
  have hsquare :
      hpolar.abs * hpolar.abs * V = V := by
    rw [hpolar.abs_mul_abs, transportMatrix_conjTranspose_mul_self_mulVec hV hW]
  have hfix : hpolar.abs * V = V := hpolar.abs_mul_of_abs_mul_abs_mul_eq V hsquare
  have htransport : hpolar.polar * V = W := by
    calc
      hpolar.polar * V = hpolar.polar * (hpolar.abs * V) := congrArg _ hfix.symm
      _ = (hpolar.polar * hpolar.abs) * V := (Matrix.mul_assoc _ _ _).symm
      _ = transportMatrix V W * V := by rw [hpolar.polar_mul_abs]
      _ = W := transportMatrix_mulVec hV
  have hunitary : hpolar.polar ∈ Matrix.unitaryGroup n ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr hpolar.polar_unitary.1
  have hpolar_norm : ‖hpolar.polar‖ = 1 := CStarRing.norm_of_mem_unitary hunitary
  have hpolar_sub_transport :
      ‖hpolar.polar - transportMatrix V W‖ ≤ ‖transportMatrix V W - 1‖ := by
    calc
      ‖hpolar.polar - transportMatrix V W‖
          = ‖hpolar.polar * (1 - hpolar.abs)‖ := by
        rw [mul_sub, mul_one, hpolar.polar_mul_abs]
      _ ≤ ‖hpolar.polar‖ * ‖1 - hpolar.abs‖ := norm_mul_le _ _
      _ = ‖1 - hpolar.abs‖ := by rw [hpolar_norm, one_mul]
      _ = ‖hpolar.abs - 1‖ := norm_sub_rev _ _
      _ ≤ ‖transportMatrix V W - 1‖ := hpolar.abs_norm_sub_one_le
  have hdecomp :
      hpolar.polar - 1 =
        (hpolar.polar - transportMatrix V W) + (transportMatrix V W - 1) := by abel
  refine ⟨htransport, ?_⟩
  calc
    ‖hpolar.polar - 1‖
        = ‖(hpolar.polar - transportMatrix V W) + (transportMatrix V W - 1)‖ := by rw [hdecomp]
    _ ≤ ‖hpolar.polar - transportMatrix V W‖ + ‖transportMatrix V W - 1‖ := norm_add_le _ _
    _ ≤ ‖transportMatrix V W - 1‖ + ‖transportMatrix V W - 1‖ :=
      add_le_add hpolar_sub_transport le_rfl
    _ ≤ 2 * ‖W - V‖ + 2 * ‖W - V‖ := by
      have hM := transportMatrix_norm_sub_one_le hV hW
      linarith
    _ = 4 * ‖W - V‖ := by ring

/-- Conditional near-identity unitary transport, given the explicit polar-factor interface. -/
theorem closeIsometry_transport_of_polar {n k : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {V W : Matrix n k ℂ} {e : ℝ}
    (hV : IsometryMatrix V) (hW : IsometryMatrix W)
    (he : ‖W - V‖ ≤ e)
    (hpolar : PolarFactor (k := k) (transportMatrix V W)) :
    ∃ U : Matrix n n ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * V = W ∧ ‖U - 1‖ ≤ 4 * e := by
  refine ⟨hpolar.polar, hpolar.polar_unitary.1, hpolar.polar_unitary.2, ?_, ?_⟩
  · exact (polarFactor_transport hV hW hpolar).1
  · have hbound := (polarFactor_transport hV hW hpolar).2
    linarith

end
end
end QuantumMachineLearning.Papers.MassiveData26
