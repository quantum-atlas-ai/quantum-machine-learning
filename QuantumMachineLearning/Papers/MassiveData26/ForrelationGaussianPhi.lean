module

public import Qatlib.Papers.KForrelation20.MainResults.GaussianTools.GaussianConcentration
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centering and lower bounding the Gaussian CDF

The centered CDF is the smoothing function of arXiv:2008.07003v3,
Section 2.1. A tangent lower bound for the exponential is useful for
the covariance estimate in Lemma 4.6.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Qatlib.Papers.KForrelation20.MainResults
  (gaussDensity gaussCdf gaussTail gaussDensity_nonneg integrable_gaussDensity
   gaussCdf_add_gaussTail integral_Ioi_zero_gaussDensity)

noncomputable section
@[expose] public section

/-- The centered standard Gaussian CDF of Section 2.1. -/
def forrelationGaussianPhi (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, gaussDensity t

/-- Mathlib's standard normal density is the density used in the source. -/
theorem forrelation_standard_pdf_eq_density (x : ℝ) :
    gaussianPDFReal 0 1 x = gaussDensity x := by simp [gaussianPDFReal_def, gaussDensity]

/-- The source smoothing function is the centered CDF of the standard Gaussian measure. -/
theorem forrelationGaussianPhi_cdf (x : ℝ) :
    forrelationGaussianPhi x = (gaussianReal 0 1).real (Iic x) - 1 / 2 := by
  have hzero : gaussCdf 0 = 1 / 2 := by
    have h := gaussCdf_add_gaussTail 0
    unfold gaussTail at h
    rw [integral_Ioi_zero_gaussDensity] at h
    linarith
  have hmass : (gaussianReal 0 1).real (Iic x) = gaussCdf x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
    simp_rw [forrelation_standard_pdf_eq_density]
    exact ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussDensity_nonneg _)
  rw [hmass, ← hzero]
  exact (intervalIntegral.integral_Iic_sub_Iic integrable_gaussDensity.restrict
    integrable_gaussDensity.restrict).symm

/-- A centered Gaussian CDF is half the mean threshold sign after adding
one independent standard Gaussian noise variable. -/
theorem forrelationGaussianPhi_eq_half_threshold_sign (x : ℝ) :
    forrelationGaussianPhi x =
      (∫ z, (if z ≤ x then (1 : ℝ) else -1) ∂gaussianReal 0 1) / 2 := by
  let μ := gaussianReal 0 1
  have hfun : (fun z : ℝ => if z ≤ x then (1 : ℝ) else -1) =
      fun z => (Iic x).indicator (fun _ => (2 : ℝ)) z - 1 := by
    funext z
    by_cases h : z ≤ x
    · norm_num [h]
    · simp [h]
  change forrelationGaussianPhi x = (∫ z, (if z ≤ x then (1 : ℝ) else -1) ∂μ) / 2
  rw [hfun, integral_sub ((integrable_const (2 : ℝ)).indicator measurableSet_Iic)
    (integrable_const (1 : ℝ)), integral_indicator measurableSet_Iic, setIntegral_const,
    integral_const, probReal_univ, smul_eq_mul, one_smul, forrelationGaussianPhi_cdf]
  change μ.real (Iic x) - 1 / 2 = (μ.real (Iic x) * 2 - 1) / 2
  ring

/-- The smoothing function is continuous. -/
theorem forrelationGaussianPhi_continuous : Continuous forrelationGaussianPhi :=
  intervalIntegral.continuous_primitive (fun _ _ => integrable_gaussDensity.intervalIntegrable) 0

/-- The smoothing function takes values in the closed interval from −1/2 to 1/2. -/
theorem forrelationGaussianPhi_abs_le (x : ℝ) : |forrelationGaussianPhi x| ≤ 1 / 2 := by
  rw [forrelationGaussianPhi_cdf, abs_le]
  constructor
  · linarith [measureReal_nonneg (μ := gaussianReal 0 1) (s := Iic x)]
  · linarith [measureReal_le_one (μ := gaussianReal 0 1) (s := Iic x)]

/-- Centering at zero makes the Gaussian smoothing function odd. -/
theorem forrelationGaussianPhi_neg (x : ℝ) :
    forrelationGaussianPhi (-x) = -forrelationGaussianPhi x := by
  unfold forrelationGaussianPhi
  rw [← intervalIntegral.integral_symm]
  have he : (fun t => gaussDensity (-t)) = gaussDensity := by
    funext t
    simp [gaussDensity]
  have h := intervalIntegral.integral_comp_neg (f := gaussDensity) (a := x) (b := 0)
  rw [he, neg_zero] at h
  exact h.symm

/-- A tangent to the exponential gives a pointwise lower bound on the
centered CDF on the nonnegative half-line. -/
theorem forrelationGaussianPhi_lower {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-x ^ 2 / 6)) ≤ forrelationGaussianPhi x := by
  let c := Real.exp (-x ^ 2 / 6)
  let poly := fun y : ℝ => 1 + x ^ 2 / 6 - y ^ 2 / 2
  have hintP : IntervalIntegrable poly volume 0 x := by
    apply Continuous.intervalIntegrable
    dsimp [poly]
    fun_prop
  have hintE : IntervalIntegrable (fun y : ℝ => Real.exp (-y ^ 2 / 2)) volume 0 x :=
    (by fun_prop : Continuous (fun y : ℝ => Real.exp (-y ^ 2 / 2))).intervalIntegrable _ _
  have hpoly : (∫ y in (0 : ℝ)..x, poly y) = x := by
    have hpow : IntervalIntegrable (fun y : ℝ => y ^ 2) volume 0 x :=
      (by fun_prop : Continuous (fun y : ℝ => y ^ 2)).intervalIntegrable _ _
    unfold poly
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hpow.div_const 2),
      intervalIntegral.integral_const, intervalIntegral.integral_div, integral_pow]
    simp
    ring
  have hpt (y : ℝ) : c * poly y ≤ Real.exp (-y ^ 2 / 2) := by
    calc
      _ ≤ c * Real.exp (x ^ 2 / 6 - y ^ 2 / 2) := by
        have h := Real.add_one_le_exp (x ^ 2 / 6 - y ^ 2 / 2)
        exact mul_le_mul_of_nonneg_left (by dsimp [poly]; linarith) (Real.exp_nonneg _)
      _ = _ := by
        dsimp [c]
        rw [← Real.exp_add]
        congr 1
        ring
  have hin := intervalIntegral.integral_mono_on hx (hintP.const_mul c) hintE (fun y _ => hpt y)
  rw [intervalIntegral.integral_const_mul, hpoly, mul_comm c x] at hin
  unfold forrelationGaussianPhi gaussDensity
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left hin (by positivity)

/-- Tilting a standard Gaussian density by the exponential of minus one
third of the squared input gives a Gaussian density of variance 3/5
times its standard deviation. -/
theorem forrelation_gaussian_tilt_second_moment :
    (∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 3) ∂(gaussianReal 0 1)) =
      (3 / 5 : ℝ) * Real.sqrt (3 / 5) := by
  let v : ℝ≥0 := 3 / 5
  have hv : v ≠ 0 := by dsimp [v]; norm_num
  have hvR : (v : ℝ) = 3 / 5 := rfl
  have hsecond : (∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v)) = (v : ℝ) := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa using h
  have hpoint (x : ℝ) : gaussianPDFReal 0 1 x * (x ^ 2 * Real.exp (-x ^ 2 / 3)) =
      Real.sqrt (3 / 5) * (gaussianPDFReal 0 v x * x ^ 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, hvR, mul_one, sub_zero]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    have harg : -x ^ 2 / 2 + -x ^ 2 / 3 = -x ^ 2 / (2 * (3 / 5 : ℝ)) := by ring
    calc
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * (3 / 5 : ℝ))) * x ^ 2 := by
        rw [← harg, Real.exp_add]
        ring
      _ = _ := by
        have hs : Real.sqrt (3 / 5 : ℝ) ≠ 0 := by positivity
        field_simp
  calc
    _ = ∫ x, Real.sqrt (3 / 5 : ℝ) * (gaussianPDFReal 0 v x * x ^ 2) := by
      rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
      exact integral_congr_ae (ae_of_all _ hpoint)
    _ = _ := by
      have h := integral_gaussianReal_eq_integral_smul (μ := 0) (f := fun x : ℝ => x ^ 2) hv
      simp only [smul_eq_mul] at h
      rw [integral_const_mul, ← h, hsecond, hvR, mul_comm]

end
end
end QuantumMachineLearning.Papers.MassiveData26
