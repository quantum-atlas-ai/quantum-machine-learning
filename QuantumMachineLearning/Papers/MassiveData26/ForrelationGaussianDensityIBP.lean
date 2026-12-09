module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianRowIBP
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianDensityDerivatives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian integration by parts with a density factor

Claim 4.2 of Bansal–Sinha, arXiv:2008.07003v3. The factor
`1 / (1 + s²)` comes from differentiating the Gaussian density attached
to the same coordinate as the projection of variance `s²`.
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

private theorem density_abs_le_one (x : ℝ) : |gaussDensity x| ≤ 1 := by
  simpa only [iteratedDeriv_zero, Nat.cast_zero, zero_div, Real.rpow_zero] using
    forrelation_gaussDensity_iteratedDeriv_abs_le 0 x

private theorem density_derivative_abs_le_one (x : ℝ) : |-x * gaussDensity x| ≤ 1 := by
  simpa only [iteratedDeriv_one, (forrelation_gaussDensity_hasDerivAt x).deriv,
    Nat.cast_one, Real.one_rpow] using forrelation_gaussDensity_iteratedDeriv_abs_le 1 x

/-- Claim 4.2 for a bounded differentiable test function of a standard
Gaussian row, with a bounded measurable derivative along the chosen direction. -/
theorem forrelation_gaussian_row_density_ibp {I : Type} [Fintype I] (u : Row I) (hu : ‖u‖ = 1)
    (s : ℝ) (f : Row I → ℝ) (df : Row I → Row I →L[ℝ] ℝ)
    (hf : ∀ x, HasFDerivAt f (df x) x) (hdf : Measurable (fun x => df x u))
    (B D : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |df x u| ≤ D) :
    (∫ x, (s * inner ℝ u x) * gaussDensity (s * inner ℝ u x) * f x ∂(stdGaussian (Row I))) =
      s / (1 + s ^ 2) *
        ∫ x, gaussDensity (s * inner ℝ u x) * df x u ∂(stdGaussian (Row I)) := by
  let P := stdGaussian (Row I)
  let L := s • innerSL ℝ u
  let g := (fun x : Row I => gaussDensity (L x)) * f
  let dg (x : Row I) : Row I →L[ℝ] ℝ :=
    gaussDensity (L x) • df x + f x • ((-L x * gaussDensity (L x)) • L)
  let A := fun x : Row I => inner ℝ u x * g x
  let C := fun x : Row I => gaussDensity (L x) * df x u
  have hL (x : Row I) : L x = s * inner ℝ u x := rfl
  have hLu : L u = s := by
    rw [hL, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
  have hd (x : Row I) : HasFDerivAt g (dg x) x := by
    exact ((forrelation_gaussDensity_hasDerivAt (L x)).comp_hasFDerivAt x L.hasFDerivAt).mul (hf x)
  have hgm : Measurable g :=
    (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).measurable
  have hgB (x : Row I) : |g x| ≤ B := by
    change |gaussDensity (L x) * f x| ≤ B
    rw [abs_mul]
    exact (mul_le_mul (density_abs_le_one _) (hB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hnorm (x : Row I) : dg x u = C x - s ^ 2 * A x := by
    change gaussDensity (L x) * df x u + f x * ((-L x * gaussDensity (L x)) * L u) =
      gaussDensity (L x) * df x u - s ^ 2 * (inner ℝ u x * (gaussDensity (L x) * f x))
    rw [hLu, hL]
    ring
  have hdgB (x : Row I) : |dg x u| ≤ D + B * |s| := by
    have h₁ : |gaussDensity (L x) * df x u| ≤ D := by
      rw [abs_mul]
      exact (mul_le_mul (density_abs_le_one _) (hD _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₂ : |f x * ((-L x * gaussDensity (L x)) * s)| ≤ B * |s| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (hB _) ((mul_le_mul_of_nonneg_right (density_derivative_abs_le_one _)
        (abs_nonneg s)).trans_eq (one_mul _)) (by positivity) ((abs_nonneg (f x)).trans (hB x))
    change |gaussDensity (L x) * df x u + f x * ((-L x * gaussDensity (L x)) * L u)| ≤ _
    rw [hLu]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  have hcm : Measurable C :=
    (forrelation_gaussDensity_continuous.measurable.comp L.continuous.measurable).mul hdf
  have ham : Measurable A := (innerSL ℝ u).continuous.measurable.mul hgm
  have hdgm : Measurable (fun x => dg x u) := by
    simp_rw [hnorm]
    exact hcm.sub (ham.const_mul _)
  have ha : Integrable A P := forrelation_gaussian_row_mul_integrable u g hgm B hgB
  have hc : Integrable C P := by
    refine Integrable.of_bound hcm.aestronglyMeasurable D (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    dsimp [C]
    rw [abs_mul]
    exact (mul_le_mul (density_abs_le_one _) (hD _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h := forrelation_gaussian_row_stein u hu g dg hd hdgm B _ hgB hdgB
  change (∫ x, A x ∂P) = ∫ x, dg x u ∂P at h
  simp_rw [hnorm] at h
  rw [integral_sub hc (ha.const_mul _), integral_const_mul] at h
  have he : (∫ x, A x ∂P) = (∫ x, C x ∂P) / (1 + s ^ 2) := by
    apply (eq_div_iff (by positivity : 1 + s ^ 2 ≠ 0)).2
    nlinarith only [h]
  calc
    _ = ∫ x, s * A x ∂P := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [A, g, Pi.mul_apply, hL]
      ring
    _ = _ := by
      rw [integral_const_mul, he]
      change s * ((∫ x, gaussDensity (L x) * df x u ∂P) / (1 + s ^ 2)) = _
      simp only [hL]
      ring

/-- The density-weighted formula for a test function of linear Gaussian
projections. The direction of the derivative gives the cross-covariances. -/
theorem forrelation_gaussian_linear_density_ibp {I J : Type} [Fintype I] [Fintype J]
    (u : Row I) (hu : ‖u‖ = 1) (s : ℝ) (L : Row I →L[ℝ] Row J)
    (f : Row J → ℝ) (df : Row J → Row J →L[ℝ] ℝ)
    (hf : ∀ y, HasFDerivAt f (df y) y) (hdf : Measurable (fun y => df y (L u)))
    (B D : ℝ) (hB : ∀ y, |f y| ≤ B) (hD : ∀ y, |df y (L u)| ≤ D) :
    (∫ x, (s * inner ℝ u x) * gaussDensity (s * inner ℝ u x) * f (L x) ∂(stdGaussian (Row I))) =
      (1 + s ^ 2)⁻¹ *
        ∫ x, gaussDensity (s * inner ℝ u x) * df (L x) (s • L u) ∂(stdGaussian (Row I)) := by
  have h := forrelation_gaussian_row_density_ibp u hu s (fun x => f (L x))
    (fun x => (df (L x)).comp L) (fun x => (hf (L x)).comp x L.hasFDerivAt)
    (hdf.comp L.continuous.measurable) B D (fun _ => hB _) (fun _ => hD _)
  rw [h, div_eq_mul_inv, mul_comm s, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
