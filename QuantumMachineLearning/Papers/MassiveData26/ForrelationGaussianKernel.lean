module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPhi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The kernel for centered-CDF Gaussian integration by parts

Bansal–Sinha, arXiv:2008.07003v3, Lemma 4.3. The parameter of the
kernel below is the variance (the square of the source's parameter).
A first-order identity follows directly by differentiating the defining
integral in (4.2).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory Set Filter
open scoped Topology
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)

noncomputable section
@[expose] public section

/-- The standard Gaussian density differentiated at a real point. -/
theorem forrelation_gaussDensity_hasDerivAt (x : ℝ) :
    HasDerivAt gaussDensity (-x * gaussDensity x) x := by
  unfold gaussDensity
  have hp : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 x
  have he : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-x) x := by
    convert hp.neg.div_const 2 using 1
    ring
  convert he.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
  ring

/-- The Gaussian integration-by-parts kernel in (4.2), indexed by variance. -/
def forrelationGaussianKernel (t x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, gaussDensity (x * y) / (1 + t * y ^ 2)

/-- The source standard Gaussian density is continuous. -/
theorem forrelation_gaussDensity_continuous : Continuous gaussDensity :=
  continuous_iff_continuousAt.mpr fun x => (forrelation_gaussDensity_hasDerivAt x).continuousAt

private theorem density_le (x : ℝ) :
    gaussDensity x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold gaussDensity
  have h := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num : (0 : ℝ) ≤ 2))
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_one _)

private theorem abs_mul_density_le (x : ℝ) :
    |x| * gaussDensity x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h : |x| ≤ Real.exp (x ^ 2 / 2) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith only [sq_abs x, sq_nonneg (|x| - 1)]
  unfold gaussDensity
  calc
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2) / 2)) := by ring
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)) (by positivity)
    _ = _ := by rw [← Real.exp_add, show x ^ 2 / 2 + -(x ^ 2) / 2 = 0 by ring, Real.exp_zero, mul_one]

private def kernelIntegrand (t x y : ℝ) : ℝ :=
  gaussDensity (x * y) / (1 + t * y ^ 2)

private def kernelIntegrandDeriv (t x y : ℝ) : ℝ :=
  -(x * y) * (gaussDensity (x * y) / (1 + t * y ^ 2)) * y

private theorem kernelIntegrand_continuous (t x : ℝ) (ht : 0 ≤ t) :
    Continuous (kernelIntegrand t x) := by
  unfold kernelIntegrand
  exact (forrelation_gaussDensity_continuous.comp (by fun_prop)).div (by fun_prop) (fun _ => by positivity)

private theorem kernelIntegrandDeriv_continuous (t x : ℝ) (ht : 0 ≤ t) :
    Continuous (kernelIntegrandDeriv t x) :=
  ((show Continuous (fun y : ℝ => -(x * y)) by fun_prop).mul (kernelIntegrand_continuous t x ht)).mul continuous_id

private theorem norm_kernelIntegrandDeriv_le (t x y : ℝ) (ht : 0 ≤ t) (hy : |y| ≤ 1) :
    ‖kernelIntegrandDeriv t x y‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hden : 1 ≤ 1 + t * y ^ 2 := by nlinarith only [mul_nonneg ht (sq_nonneg y)]
  have hdensity : 0 ≤ gaussDensity (x * y) := by unfold gaussDensity; positivity
  have hdiv : gaussDensity (x * y) / (1 + t * y ^ 2) ≤ gaussDensity (x * y) :=
    div_le_self hdensity hden
  rw [Real.norm_eq_abs, kernelIntegrandDeriv, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (div_nonneg hdensity (by linarith : 0 ≤ 1 + t * y ^ 2))]
  calc
    _ ≤ |x * y| * gaussDensity (x * y) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdiv (abs_nonneg _)) hy (abs_nonneg _) (by positivity)
    _ ≤ _ := by simpa only [mul_one] using abs_mul_density_le (x * y)

/-- The kernel is nonnegative and bounded by the density at zero. -/
theorem forrelationGaussianKernel_bounds {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ forrelationGaussianKernel t x ∧
      forrelationGaussianKernel t x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  constructor
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro y _
    unfold gaussDensity
    positivity
  · have hw := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := kernelIntegrand t x) (C := (Real.sqrt (2 * Real.pi))⁻¹) (fun y _ => ?_)
    · simpa only [forrelationGaussianKernel, kernelIntegrand, Real.norm_eq_abs, sub_zero, abs_one, mul_one]
        using (le_abs_self _).trans hw
    · have hden : 1 ≤ 1 + t * y ^ 2 := by nlinarith only [mul_nonneg ht (sq_nonneg y)]
      have h : 0 ≤ gaussDensity (x * y) := by unfold gaussDensity; positivity
      unfold kernelIntegrand
      rw [Real.norm_of_nonneg (div_nonneg h (by linarith : 0 ≤ 1 + t * y ^ 2))]
      exact (div_le_self h hden).trans (density_le _)

/-- The derivative of the kernel obtained by differentiating (4.2) under the integral. -/
theorem forrelationGaussianKernel_hasDerivAt {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (forrelationGaussianKernel t)
      (∫ y in (0 : ℝ)..1, -(x * y) * (gaussDensity (x * y) / (1 + t * y ^ 2)) * y) x := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hdiff (u y : ℝ) : HasDerivAt (fun a => kernelIntegrand t a y) (kernelIntegrandDeriv t u y) u := by
    have hlinear : HasDerivAt (fun a : ℝ => a * y) y u := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id u).mul_const y
    have h : HasDerivAt (fun a => gaussDensity (a * y) / (1 + t * y ^ 2))
        (-(u * y) * gaussDensity (u * y) * y / (1 + t * y ^ 2)) u := by
      simpa only [Function.comp_def] using
        ((forrelation_gaussDensity_hasDerivAt (u * y)).comp u hlinear).div_const (1 + t * y ^ 2)
    have he : kernelIntegrandDeriv t u y = -(u * y) * gaussDensity (u * y) * y / (1 + t * y ^ 2) := by
      unfold kernelIntegrandDeriv
      ring
    rw [he]
    exact h
  have hbound : ∀ᵐ y ∂μ, ∀ u ∈ univ, ‖kernelIntegrandDeriv t u y‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))] with y hy
    intro u _
    exact norm_kernelIntegrandDeriv_le t u y ht (by rw [abs_of_nonneg hy.1.le]; exact hy.2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (x₀ := x) (F := kernelIntegrand t) (F' := kernelIntegrandDeriv t)
    (bound := fun _ => (Real.sqrt (2 * Real.pi))⁻¹) univ_mem
    (Eventually.of_forall fun u => (kernelIntegrand_continuous t u ht).aestronglyMeasurable)
    (show Integrable (kernelIntegrand t x) μ from
      ((kernelIntegrand_continuous t x ht).intervalIntegrable 0 1).1)
    ((kernelIntegrandDeriv_continuous t x ht).aestronglyMeasurable)
    hbound (integrable_const _) (Eventually.of_forall fun y u _ => hdiff u y)
  unfold forrelationGaussianKernel
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  exact h.2

/-- The first derivative of the kernel has the same uniform bound. -/
theorem forrelationGaussianKernel_deriv_abs_le {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |deriv (forrelationGaussianKernel t) x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [(forrelationGaussianKernel_hasDerivAt ht x).deriv]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := kernelIntegrandDeriv t x) (C := (Real.sqrt (2 * Real.pi))⁻¹) (fun y hy => ?_)
  · simpa only [kernelIntegrandDeriv, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using h
  · rw [uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hy
    exact norm_kernelIntegrandDeriv_le t x y ht (by rw [abs_of_nonneg hy.1.le]; exact hy.2)

/-- The kernel solves the first-order equation for transferring a
centered CDF factor to a derivative under a Gaussian integral. -/
theorem forrelationGaussianKernel_equation {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    x * forrelationGaussianKernel t x - t * deriv (forrelationGaussianKernel t) x =
      forrelationGaussianPhi x := by
  have h₁ := (kernelIntegrand_continuous t x ht).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h₂ := (kernelIntegrandDeriv_continuous t x ht).intervalIntegrable (μ := volume) (0 : ℝ) 1
  rw [(forrelationGaussianKernel_hasDerivAt ht x).deriv]
  change x * (∫ y in (0 : ℝ)..1, kernelIntegrand t x y) -
    t * (∫ y in (0 : ℝ)..1, kernelIntegrandDeriv t x y) = _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (h₁.const_mul _) (h₂.const_mul _)]
  calc
    _ = ∫ y in (0 : ℝ)..1, x * gaussDensity (x * y) := by
      apply intervalIntegral.integral_congr
      intro y _
      simp only [kernelIntegrand, kernelIntegrandDeriv]
      have hden : 0 < 1 + t * y ^ 2 := by positivity
      field_simp [ne_of_gt hden]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      have h := intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1) gaussDensity x
      simpa only [forrelationGaussianPhi, smul_eq_mul, mul_zero, mul_one] using h

end
end
end QuantumMachineLearning.Papers.MassiveData26
