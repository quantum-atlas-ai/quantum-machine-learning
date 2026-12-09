module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianDensityIBP
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianScaleInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interpolation of a smoothed character of Gaussian projections

The first derivative of the Gaussian expectation can be expanded by
deleting one coordinate of a multilinear character. The weighted
integration-by-parts identity in Claim 4.2 then deletes the second
coordinate. The resulting ordered-pair sum can be specialized to
the orthogonal Forrelation blocks in Lemma 4.1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- The multilinear character, evaluated on the smoothed projections. -/
def forrelationSmoothedCharacter {I J : Type} [Fintype I] (u : J → Row I) (S : Finset J)
    (x : Row I) : ℝ :=
  ∏ i ∈ S, forrelationGaussianPhi (inner ℝ (u i) x)

private def smoothedCharacterDerivative {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (x : Row I) : Row I →L[ℝ] ℝ :=
  ∑ i ∈ S, (gaussDensity (inner ℝ (u i) x) * forrelationSmoothedCharacter u (S.erase i) x) •
    innerSL ℝ (u i)

private theorem character_derivative_apply {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (x v : Row I) :
    smoothedCharacterDerivative u S x v =
      ∑ i ∈ S, inner ℝ (u i) v *
        (gaussDensity (inner ℝ (u i) x) * forrelationSmoothedCharacter u (S.erase i) x) := by
  simp only [smoothedCharacterDerivative, sum_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, mul_comm]

private theorem character_hasFDerivAt {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (x : Row I) :
    HasFDerivAt (forrelationSmoothedCharacter u S) (smoothedCharacterDerivative u S x) x := by
  have h := HasFDerivAt.finsetProd (u := S) (fun i _ =>
    (forrelationGaussianPhi_hasDerivAt (inner ℝ (u i) x)).comp_hasFDerivAt x (innerSL ℝ (u i)).hasFDerivAt)
  unfold smoothedCharacterDerivative forrelationSmoothedCharacter
  simpa only [Function.comp_def, smul_smul, mul_comm] using h

/-- Each smoothed character is continuous. -/
theorem forrelation_smoothedCharacter_continuous {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) : Continuous (forrelationSmoothedCharacter u S) :=
  continuous_iff_continuousAt.mpr fun x => (character_hasFDerivAt u S x).continuousAt

private theorem character_derivative_continuous {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) : Continuous (smoothedCharacterDerivative u S) := by
  unfold smoothedCharacterDerivative
  apply continuous_finsetSum
  intro i _
  exact ((forrelation_gaussDensity_continuous.comp (innerSL ℝ (u i)).continuous).mul
    (forrelation_smoothedCharacter_continuous u (S.erase i))).smul continuous_const

/-- A smoothed character takes values between minus one and one. -/
theorem forrelation_smoothedCharacter_abs_le_one {I J : Type} [Fintype I] (u : J → Row I)
    (S : Finset J) (x : Row I) : |forrelationSmoothedCharacter u S x| ≤ 1 := by
  rw [forrelationSmoothedCharacter, Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ =>
    (forrelationGaussianPhi_abs_le _).trans (by norm_num))).trans_eq Finset.prod_const_one

private theorem density_abs_le_one {x : ℝ} : |gaussDensity x| ≤ 1 := by
  simpa only [iteratedDeriv_zero, Nat.cast_zero, zero_div, Real.rpow_zero] using
    forrelation_gaussDensity_iteratedDeriv_abs_le 0 x

private theorem character_derivative_norm_le {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (hu : ∀ i, ‖u i‖ = 1) (S : Finset J) (x : Row I) :
    ‖smoothedCharacterDerivative u S x‖ ≤ S.card := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs, character_derivative_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ S, ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_mul]
      have ht : |gaussDensity (inner ℝ (u i) x)| * |forrelationSmoothedCharacter u (S.erase i) x| ≤ 1 :=
        (mul_le_mul density_abs_le_one (forrelation_smoothedCharacter_abs_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have hv : |inner ℝ (u i) v| ≤ ‖v‖ := by
        simpa only [hu i, one_mul] using abs_real_inner_le_norm (u i) v
      exact (mul_le_mul hv ht (by positivity) (norm_nonneg _)).trans_eq (mul_one _)
    _ = _ := by simp [nsmul_eq_mul]

/-- The ordered mixed-coordinate term after differentiating two
distinct factors of the smoothed character. -/
def forrelationSmoothedCharacterPair {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (i j : J) (x : Row I) : ℝ :=
  gaussDensity (inner ℝ (u i) x) * gaussDensity (inner ℝ (u j) x) *
    forrelationSmoothedCharacter u ((S.erase i).erase j) x

/-- The mixed-coordinate term is continuous. -/
theorem forrelation_smoothedCharacterPair_continuous {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (i j : J) :
    Continuous (forrelationSmoothedCharacterPair u S i j) :=
  ((forrelation_gaussDensity_continuous.comp (innerSL ℝ (u i)).continuous).mul
    (forrelation_gaussDensity_continuous.comp (innerSL ℝ (u j)).continuous)).mul
      (forrelation_smoothedCharacter_continuous u ((S.erase i).erase j))

/-- The two density factors and the undifferentiated character are bounded. -/
theorem forrelation_smoothedCharacterPair_abs_le_one {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (i j : J) (x : Row I) :
    |forrelationSmoothedCharacterPair u S i j x| ≤ 1 := by
  rw [forrelationSmoothedCharacterPair, abs_mul, abs_mul]
  have hγ := (mul_le_mul (density_abs_le_one (x := inner ℝ (u i) x)) (density_abs_le_one
    (x := inner ℝ (u j) x)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (mul_le_mul hγ (forrelation_smoothedCharacter_abs_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

theorem forrelation_smoothedCharacterPair_comm {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (i j : J) (x : Row I) :
    forrelationSmoothedCharacterPair u S i j x = forrelationSmoothedCharacterPair u S j i x := by
  have he : (S.erase i).erase j = (S.erase j).erase i := by
    ext k
    simp only [Finset.mem_erase, and_left_comm]
  rw [forrelationSmoothedCharacterPair, forrelationSmoothedCharacterPair, he,
    mul_comm (gaussDensity (inner ℝ (u i) x))]

/-- Interpolate a character on finitely many unit projections of one
standard Gaussian row. Each term uses two distinct chosen coordinates. -/
theorem forrelation_gaussian_character_interpolation {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (hu : ∀ i, ‖u i‖ = 1) (S : Finset J) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x, forrelationSmoothedCharacter u S (Real.sqrt r • x)
      ∂(stdGaussian (Row I)))
      (((2 : ℝ) * (1 + t))⁻¹ * ∑ i ∈ S, ∑ j ∈ S.erase i, inner ℝ (u i) (u j) *
        ∫ x, forrelationSmoothedCharacterPair u S i j (Real.sqrt t • x)
          ∂(stdGaussian (Row I))) t := by
  let P := stdGaussian (Row I)
  let r := Real.sqrt t
  let L := r • ContinuousLinearMap.id ℝ (Row I)
  let c (i j : J) := inner ℝ (u i) (u j)
  let q (i : J) (x : Row I) :=
    gaussDensity (inner ℝ (u i) (L x)) * forrelationSmoothedCharacter u (S.erase i) (L x)
  let a (i : J) (x : Row I) := inner ℝ (u i) x * q i x
  let b (i j : J) (x : Row I) := forrelationSmoothedCharacterPair u S i j (L x)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hr₂ : r ^ 2 = t := Real.sq_sqrt ht.le
  have hL (x : Row I) : L x = r • x := rfl
  have hq (i : J) : Continuous (q i) :=
    ((forrelation_gaussDensity_continuous.comp (innerSL ℝ (u i)).continuous).comp L.continuous).mul
      ((forrelation_smoothedCharacter_continuous u (S.erase i)).comp L.continuous)
  have ha (i : J) : Integrable (a i) P := by
    apply forrelation_gaussian_row_mul_integrable (u i) (q i) (hq i).measurable 1
    intro x
    change |gaussDensity (inner ℝ (u i) (L x)) * forrelationSmoothedCharacter u (S.erase i) (L x)| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul density_abs_le_one (forrelation_smoothedCharacter_abs_le_one _ _ _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hb (i j : J) : Integrable (b i j) P :=
    Integrable.of_bound
      ((forrelation_smoothedCharacterPair_continuous u S i j).comp L.continuous).measurable.aestronglyMeasurable
      1 (ae_of_all _ fun x => forrelation_smoothedCharacterPair_abs_le_one u S i j (L x))
  have hstep (i : J) : (∫ x, a i x ∂P) =
      (r / (1 + t)) * ∑ j ∈ S.erase i, c i j * ∫ x, b i j x ∂P := by
    let f := forrelationSmoothedCharacter u (S.erase i)
    let df := smoothedCharacterDerivative u (S.erase i)
    have hm : Measurable (fun y => df y (L (u i))) :=
      ((ContinuousLinearMap.apply ℝ ℝ (L (u i))).continuous.comp
        (character_derivative_continuous u (S.erase i))).measurable
    have hd (y : Row I) : |df y (L (u i))| ≤ ((S.erase i).card : ℝ) * ‖L (u i)‖ := by
      rw [← Real.norm_eq_abs]
      exact ((df y).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (character_derivative_norm_le u hu (S.erase i) y) (norm_nonneg _))
    have h := forrelation_gaussian_linear_density_ibp (u i) (hu i) r L f df
      (character_hasFDerivAt u (S.erase i)) hm 1 _ (forrelation_smoothedCharacter_abs_le_one u (S.erase i)) hd
    have hleft : (∫ x, (r * inner ℝ (u i) x) * gaussDensity (r * inner ℝ (u i) x) * f (L x) ∂P) =
        r * ∫ x, a i x ∂P := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [a, q, hL, real_inner_smul_right, f]
      ring
    have he (x : Row I) : gaussDensity (r * inner ℝ (u i) x) * df (L x) (r • L (u i)) =
        ∑ j ∈ S.erase i, (t * c i j) * b i j x := by
      simp only [df, character_derivative_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [b, c, forrelationSmoothedCharacterPair, hL, smul_smul, real_inner_smul_right]
      rw [← pow_two, hr₂, real_inner_comm (u i) (u j)]
      ring
    rw [hleft, integral_congr_ae (ae_of_all _ he), integral_finsetSum _
      (fun j _ => (hb i j).const_mul _), hr₂] at h
    simp only [integral_const_mul, mul_assoc, ← Finset.mul_sum] at h
    apply mul_left_cancel₀ hr.ne'
    rw [h, ← hr₂]
    ring
  have h := forrelation_gaussian_scale_hasDerivAt (forrelationSmoothedCharacter u S)
    (smoothedCharacterDerivative u S) (character_hasFDerivAt u S) (character_derivative_continuous u S)
    1 S.card (forrelation_smoothedCharacter_abs_le_one u S) (character_derivative_norm_le u hu S) ht
  have hsum : (∫ x, smoothedCharacterDerivative u S (L x) x ∂P) =
      (r / (1 + t)) * ∑ i ∈ S, ∑ j ∈ S.erase i, c i j * ∫ x, b i j x ∂P := by
    simp_rw [character_derivative_apply]
    change (∫ x, ∑ i ∈ S, a i x ∂P) = _
    rw [integral_finsetSum _ (fun i _ => ha i), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hstep i)
  change HasDerivAt _ ((1 / (2 * r)) * ∫ x, smoothedCharacterDerivative u S (L x) x ∂P) t at h
  rw [hsum, ← mul_assoc] at h
  have hcoef : (1 / (2 * r)) * (r / (1 + t)) = (2 * (1 + t))⁻¹ := by
    field_simp [hr.ne', show 1 + t ≠ 0 by positivity]
  rw [hcoef] at h
  exact h

end
end
end QuantumMachineLearning.Papers.MassiveData26
