module

public import Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!

# The inner-product noisy encoding from arXiv:2604.07639v2

This module proves Lemma E.41 of Zhao et al., *Exponential quantum
advantage in processing massive classical data*.  The rectangle discrepancy
is normalized by the two independent uniform bit-string laws.  The proof uses
Walsh orthogonality and finite Cauchy--Schwarz; it does not assume any part of
the NOPE simulation theorem.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
open scoped BigOperators Matrix

noncomputable section
@[expose] public section

/-- A length-`b` classical bit string. -/
abbrev BitString (b : ℕ) := Fin b → Bool

/-- The inner-product noisy encoding of Definition E.40. -/
def innerProductNoise {b : ℕ} (u v : BitString b) : Bool :=
  decide (Odd (Finset.univ.filter (fun i => u i && v i)).card)

/-- The sign of the noisy encoding is precisely the Walsh character. -/
theorem sign_innerProductNoise {b : ℕ} (u v : BitString b) :
    (if innerProductNoise u v then (-1 : ℝ) else 1) = walshKernel u v := by
  rw [walshKernel, sign_prod_eq]
  simp only [innerProductNoise, decide_eq_true_eq]

/-- The signed sum over a rectangle, before uniform normalization. -/
def rectangleSum {b : ℕ} (S T : Finset (BitString b)) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ T, walshKernel u v

/-- The discrepancy of the inner-product encoding on one rectangle. -/
def innerProductRectangleDiscrepancy {b : ℕ} (S T : Finset (BitString b)) : ℝ :=
  |(∑ u ∈ S, ∑ v ∈ T, if innerProductNoise u v then (-1 : ℝ) else 1)| /
    (((2 : ℝ) ^ b) ^ 2)

/-- A uniform-discrepancy bound for an arbitrary Boolean encoding. -/
def RectangleDiscrepancyAtMost {b : ℕ} (g : BitString b → BitString b → Bool)
    (bound : ℝ) : Prop :=
  ∀ S T : Finset (BitString b),
    |(∑ u ∈ S, ∑ v ∈ T, if g u v then (-1 : ℝ) else 1)| /
      (((2 : ℝ) ^ b) ^ 2) ≤ bound

/-- The normalized Walsh--Hadamard matrix used in Lemma E.41. -/
def innerProductMatrix (b : ℕ) : Matrix (BitString b) (BitString b) ℝ :=
  fun u v => walshKernel u v / Real.sqrt ((2 : ℝ) ^ b)

/-- The normalized Walsh matrix is orthogonal. -/
theorem innerProductMatrix_transpose_mul_self (b : ℕ) :
    (innerProductMatrix b)ᵀ * innerProductMatrix b = 1 := by
  classical
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, innerProductMatrix,
    Matrix.one_apply, div_mul_div_comm, ← Finset.sum_div, walshKernel_comm]
  rw [walsh_orthogonality]
  by_cases h : u = v
  · subst v
    simp only [↓reduceIte]
    rw [← sq, Real.sq_sqrt (by positivity)]
    exact div_self (by positivity)
  · simp [h]

/-- Multiplication by the normalized Walsh matrix preserves squared Euclidean mass. -/
theorem innerProductMatrix_mulVec_sq {b : ℕ} (v : BitString b → ℝ) :
    (∑ u, ((innerProductMatrix b).mulVec v u) ^ 2) = ∑ w, v w ^ 2 := by
  classical
  let H := innerProductMatrix b
  have hgram : Hᵀ * H = 1 := innerProductMatrix_transpose_mul_self b
  simp only [pow_two]
  change (H.mulVec v) ⬝ᵥ (H.mulVec v) = v ⬝ᵥ v
  calc
    (H.mulVec v) ⬝ᵥ (H.mulVec v) = (v ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ v) := by
      rw [Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = v ⬝ᵥ v := by
      rw [Matrix.mulVec_mulVec, hgram, Matrix.one_mulVec]

/-- The unnormalized rectangle sum is the scaled matrix form with indicator vectors. -/
theorem rectangleSum_eq_scaled_matrix {b : ℕ} (S T : Finset (BitString b)) :
    rectangleSum S T = Real.sqrt ((2 : ℝ) ^ b) *
      ∑ u, (if u ∈ S then (1 : ℝ) else 0) *
        (innerProductMatrix b).mulVec (fun v => if v ∈ T then (1 : ℝ) else 0) u := by
  classical
  have hroot : Real.sqrt ((2 : ℝ) ^ b) ≠ 0 := by positivity
  have hS (f : BitString b → ℝ) :
      (∑ u ∈ S, f u) = ∑ u, if u ∈ S then f u else 0 := by
    rw [← Finset.sum_filter]
    simp
  have hT (f : BitString b → ℝ) :
      (∑ v ∈ T, f v) = ∑ v, if v ∈ T then f v else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp only [rectangleSum, innerProductMatrix, Matrix.mulVec, dotProduct]
  rw [hS, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hSu : u ∈ S
  · simp only [hSu, ↓reduceIte, one_mul]
    rw [hT, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hTv : v ∈ T
    · simp only [hTv, ↓reduceIte, mul_one]
      field_simp [hroot]
    · simp [hTv]
  · simp [hSu]

/-- Cauchy--Schwarz bounds the squared signed rectangle sum. -/
theorem rectangleSum_sq_le {b : ℕ} (S T : Finset (BitString b)) :
    (rectangleSum S T) ^ 2 ≤ ((2 : ℝ) ^ b) * ((S.card : ℝ) * (T.card : ℝ)) := by
  classical
  let s : BitString b → ℝ := fun u => if u ∈ S then 1 else 0
  let t : BitString b → ℝ := fun v => if v ∈ T then 1 else 0
  let Ht : BitString b → ℝ := (innerProductMatrix b).mulVec t
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ s Ht
  have hs : (∑ u, s u ^ 2) = (S.card : ℝ) := by
    simp [s]
  have ht : (∑ u, Ht u ^ 2) = (T.card : ℝ) := by
    rw [innerProductMatrix_mulVec_sq]
    simp [t]
  rw [hs, ht] at hc
  have hrect := rectangleSum_eq_scaled_matrix S T
  change rectangleSum S T = Real.sqrt ((2 : ℝ) ^ b) * ∑ u, s u * Ht u at hrect
  rw [hrect, mul_pow, Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- **Lemma E.41**, squared form: a rectangle has discrepancy at most `2^(-b/2)`. -/
theorem innerProductRectangleDiscrepancy_sq_le {b : ℕ} (S T : Finset (BitString b)) :
    (innerProductRectangleDiscrepancy S T) ^ 2 ≤
      (1 / Real.sqrt ((2 : ℝ) ^ b)) ^ 2 := by
  have hN : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hrect := rectangleSum_sq_le S T
  have hSc : (S.card : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast (show S.card ≤ 2 ^ b by
      simpa [BitString] using Finset.card_le_univ S)
  have hTc : (T.card : ℝ) ≤ (2 : ℝ) ^ b := by
    exact_mod_cast (show T.card ≤ 2 ^ b by
      simpa [BitString] using Finset.card_le_univ T)
  have hcard : (S.card : ℝ) * (T.card : ℝ) ≤ ((2 : ℝ) ^ b) * (2 : ℝ) ^ b := by
    exact mul_le_mul hSc hTc (Nat.cast_nonneg _) hN.le
  have hsigned :
      (∑ u ∈ S, ∑ v ∈ T, if innerProductNoise u v then (-1 : ℝ) else 1) =
        rectangleSum S T := by
    unfold rectangleSum
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    exact sign_innerProductNoise u v
  unfold innerProductRectangleDiscrepancy
  rw [div_pow, div_pow, sq_abs, hsigned, Real.sq_sqrt hN.le]
  norm_num only [one_pow]
  calc
    (rectangleSum S T) ^ 2 / (((2 : ℝ) ^ b) ^ 2) ^ 2 ≤
        (((2 : ℝ) ^ b) * ((S.card : ℝ) * (T.card : ℝ))) /
          (((2 : ℝ) ^ b) ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right hrect (by positivity)
    _ ≤ (((2 : ℝ) ^ b) * (((2 : ℝ) ^ b) * (2 : ℝ) ^ b)) /
          (((2 : ℝ) ^ b) ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard hN.le) (by positivity)
    _ = 1 / (2 : ℝ) ^ b := by
      field_simp

/-- **Lemma E.41** (arXiv:2604.07639v2): the inner-product encoding has
rectangle discrepancy at most `2^(-b/2)`, written using a real square root. -/
theorem innerProductRectangleDiscrepancy_le {b : ℕ} (S T : Finset (BitString b)) :
    innerProductRectangleDiscrepancy S T ≤ 1 / Real.sqrt ((2 : ℝ) ^ b) := by
  have hsq := innerProductRectangleDiscrepancy_sq_le S T
  have hleft : 0 ≤ innerProductRectangleDiscrepancy S T := by
    unfold innerProductRectangleDiscrepancy
    positivity
  have hright : 0 ≤ 1 / Real.sqrt ((2 : ℝ) ^ b) := by positivity
  nlinarith

/-- The same bound in the general encoding-bound interface. -/
theorem innerProduct_discrepancyAtMost (b : ℕ) :
    RectangleDiscrepancyAtMost (b := b) innerProductNoise (1 / Real.sqrt ((2 : ℝ) ^ b)) := by
  intro S T
  exact innerProductRectangleDiscrepancy_le (b := b) S T

end
end
end QuantumMachineLearning.Papers.MassiveData26
