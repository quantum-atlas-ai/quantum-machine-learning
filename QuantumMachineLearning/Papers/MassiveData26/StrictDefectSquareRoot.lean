module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

@[expose] public section

/-!
# Strict contraction for bounded positive square roots

This module proves the linear square-root estimate used in D.24, equations (299)--(302), of
Zhao et al., arXiv:2604.07639v2. If two positive matrices have spectra in `[1/4, 1]`, their
continuous-functional-calculus square roots differ in L2 operator norm by at most the operator
norm of the original difference.

The proof uses the exact mixed identity

`S * (S - T) + (S - T) * T = P - Q`

and rewrites it as

`2 • (S - T) = (P - Q) + (1 - S) * (S - T) + (S - T) * (1 - T)`.

The two defect factors have norm at most `1/2`, so submultiplicativity absorbs one copy of
`‖S - T‖`. No one-sided Sylvester linearization is used.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open scoped Classical Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable local instance strictDefectMatrixCStar :
    CStarAlgebra (Matrix I I ℂ) where

omit [Fintype I] in
/-- A nonnegative real scalar multiple of the identity is nonnegative. -/
private theorem strictDefect_scalar_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ a • (1 : Matrix I I ℂ) :=
  (Matrix.PosSemidef.one.smul ha).nonneg

/-- The functional-calculus square root of a nonnegative scalar identity matrix is the scalar
square root times the identity. -/
private theorem strictDefect_sqrt_scalar (a : ℝ) (ha : 0 ≤ a) :
    CFC.sqrt (a • (1 : Matrix I I ℂ)) = Real.sqrt a • (1 : Matrix I I ℂ) := by
  apply CFC.sqrt_unique
  · rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.one_mul, Real.mul_self_sqrt ha]
  · exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg a)).nonneg

/-- A matrix in the scalar interval `[1/4, 1]` has square root in `[1/2, 1]`. -/
private theorem strictDefect_sqrt_order_bounds (P : Matrix I I ℂ)
    (hlo : (1 / 4 : ℝ) • (1 : Matrix I I ℂ) ≤ P) (hhi : P ≤ 1) :
    (1 / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ CFC.sqrt P ∧ CFC.sqrt P ≤ 1 := by
  have hlo' : (1 / 2 : ℝ) • (1 : Matrix I I ℂ) ≤ CFC.sqrt P := by
    calc
      (1 / 2 : ℝ) • (1 : Matrix I I ℂ) =
          CFC.sqrt ((1 / 4 : ℝ) • (1 : Matrix I I ℂ)) := by
        rw [strictDefect_sqrt_scalar (1 / 4) (by norm_num),
          (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num : 0 ≤ (1 / 2 : ℝ))).2
            (by norm_num)]
      _ ≤ CFC.sqrt P := CFC.sqrt_le_sqrt _ _ hlo
  have hhi' : CFC.sqrt P ≤ 1 := by
    calc
      CFC.sqrt P ≤ CFC.sqrt (1 : Matrix I I ℂ) := CFC.sqrt_le_sqrt _ _ hhi
      _ = 1 := CFC.sqrt_one
  exact ⟨hlo', hhi'⟩

/-- The distance from the identity to the square root of a matrix in `[1/4, 1]` has norm at
most `1/2`. -/
private theorem strictDefect_one_sub_sqrt_norm_le_half (P : Matrix I I ℂ)
    (hlo : (1 / 4 : ℝ) • (1 : Matrix I I ℂ) ≤ P) (hhi : P ≤ 1) :
    ‖(1 : Matrix I I ℂ) - CFC.sqrt P‖ ≤ 1 / 2 := by
  obtain ⟨hsqrt_lo, hsqrt_hi⟩ := strictDefect_sqrt_order_bounds P hlo hhi
  have hdefect₀ : 0 ≤ (1 : Matrix I I ℂ) - CFC.sqrt P := sub_nonneg.mpr hsqrt_hi
  have hdefect_hi :
      (1 : Matrix I I ℂ) - CFC.sqrt P ≤ (1 / 2 : ℝ) • (1 : Matrix I I ℂ) := by
    calc
      (1 : Matrix I I ℂ) - CFC.sqrt P ≤
          (1 : Matrix I I ℂ) - (1 / 2 : ℝ) • (1 : Matrix I I ℂ) :=
        sub_le_sub_left hsqrt_lo 1
      _ = (1 / 2 : ℝ) • (1 : Matrix I I ℂ) := by
        symm
        calc
          (1 / 2 : ℝ) • (1 : Matrix I I ℂ) = (1 - 1 / 2 : ℝ) • (1 : Matrix I I ℂ) := by
            norm_num
          _ = _ := by rw [sub_smul, one_smul]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num) hdefect₀).mpr
  simpa only [Algebra.algebraMap_eq_smul_one] using hdefect_hi

/-- Exact mixed square-root identity. For `S = √P`, `T = √Q`, and `X = S - T`, this is
`S * X + X * T = P - Q`. -/
theorem strictDefect_sqrt_mixed_identity (P Q : Matrix I I ℂ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    CFC.sqrt P * (CFC.sqrt P - CFC.sqrt Q) +
        (CFC.sqrt P - CFC.sqrt Q) * CFC.sqrt Q = P - Q := by
  rw [Matrix.mul_sub, Matrix.sub_mul, CFC.sqrt_mul_sqrt_self P hP,
    CFC.sqrt_mul_sqrt_self Q hQ]
  abel

/-- The mixed identity rewritten with both square-root defects on the left of `X`. -/
theorem strictDefect_sqrt_mixed_linearization (P Q : Matrix I I ℂ)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    let S := CFC.sqrt P
    let T := CFC.sqrt Q
    let X := S - T
    (2 : ℝ) • X = (P - Q) + (1 - S) * X + X * (1 - T) := by
  intro S T X
  have hmixed : S * X + X * T = P - Q := strictDefect_sqrt_mixed_identity P Q hP hQ
  rw [two_smul ℝ X, ← hmixed]
  noncomm_ring

/-- For finite complex matrices `P` and `Q` in the scalar interval `[1/4, 1]`, the positive
matrix square root is nonexpansive in L2 operator norm. This is the strict contraction estimate
used in D.24, equations (299)--(302), of arXiv:2604.07639v2. -/
theorem strictDefect_sqrt_nonexpansive (P Q : Matrix I I ℂ)
    (hPlo : (1 / 4 : ℝ) • (1 : Matrix I I ℂ) ≤ P) (hPhi : P ≤ 1)
    (hQlo : (1 / 4 : ℝ) • (1 : Matrix I I ℂ) ≤ Q) (hQhi : Q ≤ 1) :
    ‖CFC.sqrt P - CFC.sqrt Q‖ ≤ ‖P - Q‖ := by
  let S := CFC.sqrt P
  let T := CFC.sqrt Q
  let X := S - T
  have hP₀ : 0 ≤ P :=
    (strictDefect_scalar_nonneg (I := I) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans hPlo
  have hQ₀ : 0 ≤ Q :=
    (strictDefect_scalar_nonneg (I := I) (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans hQlo
  have hS : ‖(1 : Matrix I I ℂ) - S‖ ≤ 1 / 2 :=
    strictDefect_one_sub_sqrt_norm_le_half P hPlo hPhi
  have hT : ‖(1 : Matrix I I ℂ) - T‖ ≤ 1 / 2 :=
    strictDefect_one_sub_sqrt_norm_le_half Q hQlo hQhi
  have hlinear :
      (2 : ℝ) • X = (P - Q) + (1 - S) * X + X * (1 - T) :=
    strictDefect_sqrt_mixed_linearization P Q hP₀ hQ₀
  have hnorm :
      2 * ‖X‖ ≤ ‖P - Q‖ + (1 / 2 : ℝ) * ‖X‖ + (1 / 2 : ℝ) * ‖X‖ := by
    calc
      2 * ‖X‖ = ‖(2 : ℝ) • X‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ‖(P - Q) + (1 - S) * X + X * (1 - T)‖ := by rw [hlinear]
      _ ≤ ‖P - Q‖ + ‖(1 - S) * X‖ + ‖X * (1 - T)‖ := by
        have ha := norm_add_le ((P - Q) + (1 - S) * X) (X * (1 - T))
        have hb := norm_add_le (P - Q) ((1 - S) * X)
        linarith
      _ ≤ ‖P - Q‖ + ‖(1 : Matrix I I ℂ) - S‖ * ‖X‖ +
            ‖X‖ * ‖(1 : Matrix I I ℂ) - T‖ := by
        linarith [norm_mul_le ((1 : Matrix I I ℂ) - S) X,
          norm_mul_le X ((1 : Matrix I I ℂ) - T)]
      _ ≤ ‖P - Q‖ + (1 / 2 : ℝ) * ‖X‖ + (1 / 2 : ℝ) * ‖X‖ := by
        linarith [mul_le_mul_of_nonneg_right hS (norm_nonneg X),
          mul_le_mul_of_nonneg_left hT (norm_nonneg X)]
  linarith

/-- A strict contraction has input Gram defect between `1/4` and `1`. -/
theorem strictDefect_gram_bounds (X : Matrix I I ℂ) (hX : ‖X‖ ≤ 3 / 4) :
    (1 / 4 : ℝ) • (1 : Matrix I I ℂ) ≤ 1 - Xᴴ * X ∧ 1 - Xᴴ * X ≤ 1 := by
  have hxnonnegative : 0 ≤ Xᴴ * X := (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
  have hb : ‖Xᴴ * X‖ ≤ (3 / 4 : ℝ) := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self]
    nlinarith [mul_le_mul_of_nonneg_left hX (norm_nonneg X)]
  have horder : Xᴴ * X ≤ (3 / 4 : ℝ) • (1 : Matrix I I ℂ) := by
    have h := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num) hxnonnegative).mp hb
    simpa only [Algebra.algebraMap_eq_smul_one] using h
  have h := sub_le_sub_left horder (1 : Matrix I I ℂ)
  have he : (1 : Matrix I I ℂ) - (3 / 4 : ℝ) • 1 = (1 / 4 : ℝ) • 1 := by
    symm
    calc
      (1 / 4 : ℝ) • (1 : Matrix I I ℂ) = (1 - 3 / 4 : ℝ) • (1 : Matrix I I ℂ) := by
        norm_num
      _ = _ := by rw [sub_smul, one_smul]
  rw [he] at h
  exact ⟨h, sub_le_self _ hxnonnegative⟩

/-- The input defect factors of two strict contractions are linearly close. -/
theorem strictDefect_gram_sqrt_distance (X Y : Matrix I I ℂ)
    (hX : ‖X‖ ≤ 3 / 4) (hY : ‖Y‖ ≤ 3 / 4) :
    ‖CFC.sqrt (1 - Xᴴ * X) - CFC.sqrt (1 - Yᴴ * Y)‖ ≤ 3 / 2 * ‖X - Y‖ := by
  obtain ⟨hXlo, hXhi⟩ := strictDefect_gram_bounds X hX
  obtain ⟨hYlo, hYhi⟩ := strictDefect_gram_bounds Y hY
  refine (strictDefect_sqrt_nonexpansive _ _ hXlo hXhi hYlo hYhi).trans ?_
  have he : 1 - Xᴴ * X - (1 - Yᴴ * Y) = -(Xᴴ * (X - Y) + (X - Y)ᴴ * Y) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  rw [he, norm_neg]
  calc
    ‖Xᴴ * (X - Y) + (X - Y)ᴴ * Y‖ ≤ ‖Xᴴ * (X - Y)‖ + ‖(X - Y)ᴴ * Y‖ := norm_add_le _ _
    _ ≤ ‖X‖ * ‖X - Y‖ + ‖X - Y‖ * ‖Y‖ := by
      have ha := add_le_add (norm_mul_le Xᴴ (X - Y)) (norm_mul_le (X - Y)ᴴ Y)
      simpa only [Matrix.l2_opNorm_conjTranspose] using ha
    _ ≤ 3 / 2 * ‖X - Y‖ := by
      linarith [mul_le_mul_of_nonneg_right hX (norm_nonneg (X - Y)),
        mul_le_mul_of_nonneg_left hY (norm_nonneg (X - Y))]

end QuantumMachineLearning.Papers.MassiveData26
