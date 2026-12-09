module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian integration by parts for a centered CDF factor

One-variable Gaussian integration by parts transfers a centered CDF
factor to the derivative of a test function with the kernel (4.2).
The scale of the Gaussian input is an explicit parameter.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Filter
open Qatlib.Papers.KForrelation20.MainResults
  (gaussDensity gaussDensity_nonneg integrable_gaussDensity)

noncomputable section
@[expose] public section

private theorem integrable_mul_density :
    Integrable (fun x : ℝ => x * gaussDensity x) := by
  have h := (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp [gaussDensity]
  have hx : -(1 / 2 : ℝ) * x ^ 2 = -(x ^ 2) / 2 := by ring
  rw [hx]
  ring

/-- One-dimensional Gaussian integration by parts for bounded differentiable
test functions with a bounded measurable derivative. -/
theorem forrelation_gaussian_stein (f df : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (df x) x)
    (hdf : Measurable df) (B D : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |df x| ≤ D) :
    (∫ x, x * f x ∂(gaussianReal 0 1)) = ∫ x, df x ∂(gaussianReal 0 1) := by
  have hfm : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hm := forrelation_gaussDensity_continuous
  let dg := fun x : ℝ => -x * gaussDensity x
  have hdg : Integrable dg := by
    convert integrable_mul_density.neg using 1
    ext x
    simp [dg, neg_mul]
  have hdfg : Integrable (fun x => df x * gaussDensity x) := by
    refine (integrable_gaussDensity.const_mul D).mono'
      ((hdf.mul hm.measurable).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hD x) (gaussDensity_nonneg _)
  have hfdg : Integrable (fun x => f x * dg x) := by
    have hdm : Continuous dg := (continuous_id.neg).mul hm
    refine (hdg.norm.const_mul B).mono' ((hfm.mul hdm).aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
  have hfg : Integrable (fun x => f x * gaussDensity x) := by
    refine (integrable_gaussDensity.const_mul B).mono'
      ((hfm.mul hm).measurable.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hB x) (gaussDensity_nonneg _)
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := gaussDensity)
    (u' := df) (v' := dg) (fun x _ => hf x) (fun x _ => forrelation_gaussDensity_hasDerivAt x)
    hfdg hdfg hfg
  have hleft : (∫ x, f x * dg x) = -(∫ x, gaussDensity x * (x * f x)) := by
    rw [← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp [dg]; ring)
  have hright : (∫ x, df x * gaussDensity x) = ∫ x, gaussDensity x * df x :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [hleft, hright, neg_inj] at h
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simpa only [smul_eq_mul, forrelation_standard_pdf_eq_density] using h

/-- The scalar integral transfers a factor of the centered CDF at the scaled
Gaussian input to a derivative, with the kernel from source equation (4.2). -/
theorem forrelation_gaussian_kernel_ibp (s : ℝ) (f df : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Measurable df)
    (B D : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |df x| ≤ D) :
    (∫ x, forrelationGaussianPhi (s * x) * f x ∂(gaussianReal 0 1)) =
      s * ∫ x, forrelationGaussianKernel (s ^ 2) (s * x) * df x ∂(gaussianReal 0 1) := by
  let μ := gaussianReal 0 1
  let ψ := forrelationGaussianKernel (s ^ 2)
  let M := (Real.sqrt (2 * Real.pi))⁻¹
  let g := (fun x => ψ (s * x)) * f
  let dg := fun x => s * deriv ψ (s * x) * f x + ψ (s * x) * df x
  have hψ (x : ℝ) : |ψ x| ≤ M := by
    obtain ⟨h₀, h₁⟩ := forrelationGaussianKernel_bounds (sq_nonneg s) x
    exact (abs_of_nonneg h₀).le.trans h₁
  have hψ' (x : ℝ) : |deriv ψ x| ≤ M := forrelationGaussianKernel_deriv_abs_le (sq_nonneg s) x
  have hderiv (x : ℝ) : HasDerivAt ψ (deriv ψ x) x := by
    have h := forrelationGaussianKernel_hasDerivAt (sq_nonneg s) x
    rwa [h.deriv]
  have hg (x : ℝ) : HasDerivAt g (dg x) x := by
    have hlinear : HasDerivAt (fun y => s * y) s x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul s
    have h := ((hderiv (s * x)).comp x hlinear).mul (hf x)
    simpa only [g, dg, Function.comp_def, mul_comm (deriv ψ (s * x)) s] using h
  have hgB (x : ℝ) : |g x| ≤ M * B := by
    rw [show g x = ψ (s * x) * f x from rfl, abs_mul]
    exact mul_le_mul (hψ _) (hB _) (abs_nonneg _) (by positivity)
  have htermB (x : ℝ) : |s * deriv ψ (s * x) * f x| ≤ |s| * M * B := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ' _) (abs_nonneg _)) (hB _)
      (abs_nonneg _) (by positivity)
  have htermD (x : ℝ) : |ψ (s * x) * df x| ≤ M * D := by
    rw [abs_mul]
    exact mul_le_mul (hψ _) (hD _) (abs_nonneg _) (by positivity)
  have hdgB (x : ℝ) : |dg x| ≤ |s| * M * B + M * D :=
    (abs_add_le _ _).trans (add_le_add (htermB x) (htermD x))
  have hmψ : Measurable ψ :=
    (continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt).measurable
  have hmψ' : Measurable (deriv ψ) := measurable_deriv ψ
  have hs : Measurable (fun x : ℝ => s * x) := by fun_prop
  have hm₁ : Measurable (fun x => s * deriv ψ (s * x) * f x) :=
    ((hmψ'.comp hs).const_mul s).mul
      (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).measurable
  have hm₂ : Measurable (fun x => ψ (s * x) * df x) := (hmψ.comp hs).mul hdf
  have hm : Measurable dg := hm₁.add hm₂
  have h₁ : Integrable (fun x => s * deriv ψ (s * x) * f x) μ :=
    Integrable.of_bound hm₁.aestronglyMeasurable (|s| * M * B)
      (ae_of_all _ fun x => htermB x)
  have h₂ : Integrable (fun x => ψ (s * x) * df x) μ :=
    Integrable.of_bound hm₂.aestronglyMeasurable (M * D) (ae_of_all _ fun x => htermD x)
  have hxm : Integrable (fun x => x * g x) μ := by
    have hxi : Integrable (fun x : ℝ => x) μ := by
      change Integrable id (gaussianReal 0 1)
      exact (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
    have hgm : Measurable g := (continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt).measurable
    refine (hxi.norm.mul_const (M * B)).mono' ((measurable_id.mul hgm).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hgB x) (abs_nonneg _)
  have heq : (∫ x, x * g x ∂μ) = ∫ x, dg x ∂μ :=
    forrelation_gaussian_stein g dg hg hm _ _ hgB hdgB
  change _ = s * ∫ x, ψ (s * x) * df x ∂μ
  calc
    _ = ∫ x, s * (x * g x) - s * (s * deriv ψ (s * x) * f x) ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have he := congrArg (fun u => u * f x) (forrelationGaussianKernel_equation (sq_nonneg s) (s * x))
      convert he.symm using 1
      dsimp [g, ψ]
      ring
    _ = s * ∫ x, (x * g x - s * deriv ψ (s * x) * f x) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    _ = _ := by
      rw [integral_sub hxm h₁, heq]
      change s * ((∫ x, (s * deriv ψ (s * x) * f x + ψ (s * x) * df x) ∂μ) -
        ∫ x, s * deriv ψ (s * x) * f x ∂μ) = _
      rw [integral_add h₁ h₂]
      ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
