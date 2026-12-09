module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianKernel
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianDensityDerivatives
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivatives of every order of the Gaussian integration-by-parts kernel

Differentiate (4.2) under the integral, keeping the variance parameter
fixed. The density bounds make the differentiated integrand uniformly
dominated on the whole interval of integration.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)

noncomputable section
@[expose] public section

private def kernelDerivativeIntegrand (n : ℕ) (t x y : ℝ) : ℝ :=
  y ^ n * iteratedDeriv n gaussDensity (x * y) / (1 + t * y ^ 2)

private theorem kernelDerivativeIntegrand_continuous (n : ℕ) (t x : ℝ) (ht : 0 ≤ t) :
    Continuous (kernelDerivativeIntegrand n t x) := by
  unfold kernelDerivativeIntegrand
  have h := forrelation_gaussDensity_contDiff.continuous_iteratedDeriv n (by simp)
  exact ((continuous_id.pow n).mul (h.comp (by fun_prop))).div (by fun_prop) (fun _ => by positivity)

private theorem kernelDerivativeIntegrand_abs_le (n : ℕ) {t x y : ℝ} (ht : 0 ≤ t) (hy : |y| ≤ 1) :
    |kernelDerivativeIntegrand n t x y| ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hden : 1 ≤ 1 + t * y ^ 2 := by nlinarith only [mul_nonneg ht (sq_nonneg y)]
  rw [kernelDerivativeIntegrand, abs_div, abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 + t * y ^ 2)]
  calc
    _ ≤ |y| ^ n * |iteratedDeriv n gaussDensity (x * y)| := div_le_self (by positivity) hden
    _ ≤ 1 * (n : ℝ) ^ ((n : ℝ) / 2) :=
      mul_le_mul (pow_le_one₀ (abs_nonneg _) hy) (forrelation_gaussDensity_iteratedDeriv_abs_le n _)
        (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

private theorem kernelDerivativeIntegrand_hasDerivAt (n : ℕ) (t x y : ℝ) :
    HasDerivAt (fun u => kernelDerivativeIntegrand n t u y) (kernelDerivativeIntegrand (n + 1) t x y) x := by
  have h : HasDerivAt (iteratedDeriv n gaussDensity) (iteratedDeriv (n + 1) gaussDensity (x * y)) (x * y) := by
    rw [iteratedDeriv_succ]
    exact (forrelation_gaussDensity_contDiff.differentiable_iteratedDeriv n (by simp)).differentiableAt.hasDerivAt
  have hy : HasDerivAt (fun u : ℝ => u * y) y x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const y
  have hh := ((h.comp x hy).const_mul (y ^ n)).div_const (1 + t * y ^ 2)
  have he : kernelDerivativeIntegrand (n + 1) t x y =
      y ^ n * (iteratedDeriv (n + 1) gaussDensity (x * y) * y) / (1 + t * y ^ 2) := by
    unfold kernelDerivativeIntegrand
    rw [pow_succ]
    ring
  rw [he]
  simpa only [kernelDerivativeIntegrand, Function.comp_def] using hh

private theorem kernelIntegralDerivative (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun u => ∫ y in (0 : ℝ)..1, kernelDerivativeIntegrand n t u y)
      (∫ y in (0 : ℝ)..1, kernelDerivativeIntegrand (n + 1) t x y) x := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let C : ℝ := ((n + 1 : ℕ) : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2)
  have hbound : ∀ᵐ y ∂μ, ∀ u ∈ univ, ‖kernelDerivativeIntegrand (n + 1) t u y‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with y hy
    intro u _
    rw [Real.norm_eq_abs]
    exact kernelDerivativeIntegrand_abs_le (n + 1) ht (by rw [abs_of_nonneg hy.1.le]; exact hy.2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (x₀ := x) (F := kernelDerivativeIntegrand n t) (F' := kernelDerivativeIntegrand (n + 1) t)
    (bound := fun _ => C) univ_mem
    (Eventually.of_forall fun u => (kernelDerivativeIntegrand_continuous n t u ht).aestronglyMeasurable)
    (show Integrable (kernelDerivativeIntegrand n t x) μ from
      ((kernelDerivativeIntegrand_continuous n t x ht).intervalIntegrable 0 1).1)
    ((kernelDerivativeIntegrand_continuous (n + 1) t x ht).aestronglyMeasurable)
    hbound (integrable_const _) (Eventually.of_forall fun y u _ => kernelDerivativeIntegrand_hasDerivAt n t u y)
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  exact h.2

/-- The explicit derivative formula for the kernel (4.2) at every order. -/
theorem forrelationGaussianKernel_iteratedDeriv (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv n (forrelationGaussianKernel t) = fun x =>
      ∫ y in (0 : ℝ)..1, y ^ n * iteratedDeriv n gaussDensity (x * y) / (1 + t * y ^ 2) := by
  change iteratedDeriv n (forrelationGaussianKernel t) =
    fun x => ∫ y in (0 : ℝ)..1, kernelDerivativeIntegrand n t x y
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero, kernelDerivativeIntegrand, pow_zero, one_mul]
    rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (kernelIntegralDerivative n ht x).deriv

/-- The arbitrary-order bound from Bansal–Sinha Lemma 4.3. -/
theorem forrelationGaussianKernel_iteratedDeriv_abs_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |iteratedDeriv n (forrelationGaussianKernel t) x| ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  rw [forrelationGaussianKernel_iteratedDeriv n ht]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := kernelDerivativeIntegrand n t x) (C := (n : ℝ) ^ ((n : ℝ) / 2)) (fun y hy => ?_)
  · simpa only [kernelDerivativeIntegrand, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h
  · rw [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
    rw [Real.norm_eq_abs]
    exact kernelDerivativeIntegrand_abs_le n ht (by rw [abs_of_nonneg hy.1.le]; exact hy.2)

/-- The kernel (4.2) is smooth for every nonnegative variance. -/
theorem forrelationGaussianKernel_contDiff {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (forrelationGaussianKernel t) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [forrelationGaussianKernel_iteratedDeriv n ht]
  exact fun x => (kernelIntegralDerivative n ht x).differentiableAt

end
end
end QuantumMachineLearning.Papers.MassiveData26
