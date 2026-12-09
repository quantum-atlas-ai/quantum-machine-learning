module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianIntegrationByParts
public import Qatlib.Papers.RydbergMaxCut26.Rounding.JointTransport
import Mathlib.Tactic.Ring

/-!
# Integration by parts along a direction of a Gaussian row

The finite-dimensional standard Gaussian row is decomposed into a
standard real coordinate and its independent orthogonal residual.
This gives the integration-by-parts identity of Lemma 4.3 for
observables of linear projections of the row.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
open Qatlib.Papers.RydbergMaxCut26.Rounding.GaussianMatrix
  (row_unit_projection row_projection_covariance)

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

private def rowResidual {I : Type} [Fintype I] (u : Row I) : Row I →L[ℝ] Row I :=
  ContinuousLinearMap.id ℝ (Row I) - (innerSL ℝ u).smulRight u

private theorem rowResidual_apply {I : Type} [Fintype I] (u x : Row I) :
    rowResidual u x = x - inner ℝ u x • u := rfl

private theorem row_split_preserving {I : Type} [Fintype I] (u : Row I) (hu : ‖u‖ = 1) :
    MeasurePreserving (fun x : Row I => (inner ℝ u x, rowResidual u x)) (stdGaussian (Row I))
      ((gaussianReal 0 1).prod ((stdGaussian (Row I)).map (rowResidual u))) := by
  let P := stdGaussian (Row I)
  let T := innerSL ℝ u
  let R := rowResidual u
  have hGaussian : HasGaussianLaw (fun x => (T x, R x)) P :=
    (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun (T.prod R)
  have hIndep : IndepFun (fun x => T x) (fun x => R x) P := by
    apply hGaussian.indepFun_of_covariance_inner
    intro a v
    have hRight : (fun x => inner ℝ v (R x)) = fun x => inner ℝ (v - (inner ℝ v u) • u) x := by
      funext x
      dsimp [R]
      rw [rowResidual_apply, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]
      ring
    have hLeft : (fun x => inner ℝ a (T x)) = fun x => a * inner ℝ u x := by
      funext x
      simp [T, RCLike.inner_apply, mul_comm]
    have huu : inner ℝ u u = 1 := by
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [hRight, hLeft, covariance_const_mul_left, row_projection_covariance,
      inner_sub_right, real_inner_smul_right, huu, mul_one, real_inner_comm u v, sub_self, mul_zero]
  have hT : MeasurePreserving (fun x => T x) P (gaussianReal 0 1) := row_unit_projection u hu
  refine ⟨hT.measurable.prodMk R.continuous.measurable, ?_⟩
  have h := hIndep.map_prod_eq_prod_map_map hT.measurable.aemeasurable R.continuous.measurable.aemeasurable
  rw [hT.map_eq] at h
  exact h

private theorem row_integral_split {I : Type} [Fintype I] (u : Row I) (hu : ‖u‖ = 1)
    (g : Row I → ℝ) (hm : Measurable g) (hg : Integrable g (stdGaussian (Row I))) :
    (∫ x, g x ∂(stdGaussian (Row I))) =
      ∫ y, (∫ x, g (y + x • u) ∂(gaussianReal 0 1)) ∂((stdGaussian (Row I)).map (rowResidual u)) := by
  let P := stdGaussian (Row I)
  let γ := gaussianReal 0 1
  let ν := P.map (rowResidual u)
  let split := fun x : Row I => (inner ℝ u x, rowResidual u x)
  let join := fun p : ℝ × Row I => p.2 + p.1 • u
  have hsplit : MeasurePreserving split P (γ.prod ν) := row_split_preserving u hu
  have hjoin (x : Row I) : join (split x) = x := by
    dsimp [join, split]
    rw [rowResidual_apply, sub_add_cancel]
  have hj : Measurable join := by dsimp [join]; fun_prop
  have hmj := (hm.comp hj).aestronglyMeasurable (μ := γ.prod ν)
  have hcomp : (g ∘ join) ∘ split = g := funext fun x => congrArg g (hjoin x)
  have hprod : Integrable (g ∘ join) (γ.prod ν) := by
    apply (hsplit.integrable_comp hmj).mp
    rwa [hcomp]
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (rowResidual u).continuous.measurable.aemeasurable).mpr inferInstance
  calc
    _ = ∫ p, (g ∘ join) p ∂(γ.prod ν) := by
      rw [← hsplit.map_eq, integral_map hsplit.measurable.aemeasurable
        ((hm.comp hj).aestronglyMeasurable)]
      exact congrArg (fun h => ∫ x, h x ∂P) hcomp.symm
    _ = _ := integral_prod_symm (g ∘ join) hprod

/-- The product of a Gaussian row projection and a bounded measurable
observable is integrable. -/
theorem forrelation_gaussian_row_mul_integrable {I : Type} [Fintype I] (u : Row I)
    (f : Row I → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    Integrable (fun x => inner ℝ u x * f x) (stdGaussian (Row I)) := by
  let P := stdGaussian (Row I)
  have h := IsGaussian.integrable_dual P (innerSL ℝ u)
  refine (h.norm.mul_const B).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact ((innerSL ℝ u).continuous.measurable.mul hf).aestronglyMeasurable
  · change ‖inner ℝ u x * f x‖ ≤ ‖inner ℝ u x‖ * B
    rw [norm_mul, Real.norm_eq_abs (f x)]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

/-- Gaussian integration by parts along a unit direction of a Euclidean
Gaussian row, as in Lemma 2.4. -/
theorem forrelation_gaussian_row_stein {I : Type} [Fintype I] (u : Row I) (hu : ‖u‖ = 1)
    (f : Row I → ℝ) (df : Row I → Row I →L[ℝ] ℝ)
    (hf : ∀ x, HasFDerivAt f (df x) x) (hdf : Measurable (fun x => df x u))
    (B D : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |df x u| ≤ D) :
    (∫ x, inner ℝ u x * f x ∂(stdGaussian (Row I))) =
      ∫ x, df x u ∂(stdGaussian (Row I)) := by
  let T := innerSL ℝ u
  let R := rowResidual u
  let P := stdGaussian (Row I)
  have hfM : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).measurable
  have hg := forrelation_gaussian_row_mul_integrable u f hfM B hB
  have hd : Integrable (fun x => df x u) P :=
    Integrable.of_bound hdf.aestronglyMeasurable D (ae_of_all _ hD)
  have hleft := row_integral_split u hu (fun x => inner ℝ u x * f x) (T.continuous.measurable.mul hfM) hg
  have hright := row_integral_split u hu (fun x => df x u) hdf hd
  have hres (x : Row I) : inner ℝ u (R x) = 0 := by
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    dsimp [R]
    rw [rowResidual_apply, inner_sub_right, real_inner_smul_right, huu, mul_one, sub_self]
  have horth : ∀ᵐ y ∂(P.map R), inner ℝ u y = 0 := by
    have hm : MeasurableSet {y : Row I | inner ℝ u y = 0} :=
      T.continuous.measurable (measurableSet_singleton (0 : ℝ))
    exact (ae_map_iff R.continuous.measurable.aemeasurable hm).2 (ae_of_all _ hres)
  rw [hleft, hright]
  apply integral_congr_ae
  filter_upwards [horth] with y hy
  have hty (x : ℝ) : inner ℝ u (y + x • u) = x := by
    rw [inner_add_right, real_inner_smul_right, hy, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, zero_add]
  simp_rw [hty]
  have ht (x : ℝ) : HasDerivAt (fun t : ℝ => y + t • u) u x := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id x).smul_const u).const_add y
  exact forrelation_gaussian_stein (fun x => f (y + x • u)) (fun x => df (y + x • u) u)
    (fun x => (hf (y + x • u)).comp_hasDerivAt x (ht x)) (hdf.comp (by fun_prop))
    B D (fun x => hB (y + x • u)) (fun x => hD (y + x • u))

/-- Lemma 4.3 on the actual Euclidean Gaussian row. The test function's
derivative only needs a uniform bound in the direction of the CDF factor. -/
theorem forrelation_gaussian_row_ibp {I : Type} [Fintype I] (u : Row I) (hu : ‖u‖ = 1)
    (s : ℝ) (f : Row I → ℝ) (df : Row I → Row I →L[ℝ] ℝ)
    (hf : ∀ x, HasFDerivAt f (df x) x) (hdf : Measurable (fun x => df x u))
    (B D : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, |df x u| ≤ D) :
    (∫ x, forrelationGaussianPhi (s * inner ℝ u x) * f x ∂(stdGaussian (Row I))) =
      s * ∫ x, forrelationGaussianKernel (s ^ 2) (s * inner ℝ u x) * df x u
        ∂(stdGaussian (Row I)) := by
  let γ := gaussianReal 0 1
  let P := stdGaussian (Row I)
  let R := rowResidual u
  let ν := P.map R
  let ψ := forrelationGaussianKernel (s ^ 2)
  let M := (Real.sqrt (2 * Real.pi))⁻¹
  let split := fun x : Row I => (inner ℝ u x, R x)
  let join := fun p : ℝ × Row I => p.2 + p.1 • u
  let left := fun p : ℝ × Row I => forrelationGaussianPhi (s * p.1) * f (join p)
  let right := fun p : ℝ × Row I => ψ (s * p.1) * df (join p) u
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff R.continuous.measurable.aemeasurable).mpr inferInstance
  have hsplit : MeasurePreserving split P (γ.prod ν) := row_split_preserving u hu
  have hjoin (x : Row I) : join (split x) = x := by
    dsimp [join, split, R]
    rw [rowResidual_apply, sub_add_cancel]
  have hjoinM : Measurable join := by dsimp [join]; fun_prop
  have hfirst : Measurable (fun p : ℝ × Row I => s * p.1) := by fun_prop
  have hψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x =>
    (forrelationGaussianKernel_hasDerivAt (sq_nonneg s) x).continuousAt
  have hfM : Measurable f :=
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).measurable
  have hleftM : Measurable left :=
    (forrelationGaussianPhi_continuous.measurable.comp hfirst).mul (hfM.comp hjoinM)
  have hrightM : Measurable right := (hψ.measurable.comp hfirst).mul (hdf.comp hjoinM)
  have hleft : Integrable left (γ.prod ν) := by
    refine Integrable.of_bound hleftM.aestronglyMeasurable (1 / 2 * B) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    dsimp [left]
    rw [abs_mul]
    exact mul_le_mul (forrelationGaussianPhi_abs_le _) (hB _) (abs_nonneg _) (by norm_num)
  have hright : Integrable right (γ.prod ν) := by
    refine Integrable.of_bound hrightM.aestronglyMeasurable (M * D) (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs]
    dsimp [right]
    obtain ⟨h₀, h₁⟩ := forrelationGaussianKernel_bounds (sq_nonneg s) (s * p.1)
    rw [abs_mul, abs_of_nonneg h₀]
    exact mul_le_mul h₁ (hD _) (abs_nonneg _) (by positivity)
  have hpullLeft : (∫ p, left p ∂(γ.prod ν)) =
      ∫ x, forrelationGaussianPhi (s * inner ℝ u x) * f x ∂P := by
    rw [← hsplit.map_eq, integral_map hsplit.measurable.aemeasurable hleftM.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change forrelationGaussianPhi (s * inner ℝ u x) * f (join (split x)) = _
      rw [hjoin x]
  have hpullRight : (∫ p, right p ∂(γ.prod ν)) =
      ∫ x, ψ (s * inner ℝ u x) * df x u ∂P := by
    rw [← hsplit.map_eq, integral_map hsplit.measurable.aemeasurable hrightM.aestronglyMeasurable]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ψ (s * inner ℝ u x) * df (join (split x)) u = _
      rw [hjoin x]
  change (∫ x, forrelationGaussianPhi (s * inner ℝ u x) * f x ∂P) =
    s * ∫ x, ψ (s * inner ℝ u x) * df x u ∂P
  rw [← hpullLeft, ← hpullRight, integral_prod_symm left hleft, integral_prod_symm right hright,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have ht (x : ℝ) : HasDerivAt (fun t : ℝ => y + t • u) u x := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id x).smul_const u).const_add y
  exact forrelation_gaussian_kernel_ibp s (fun x => f (y + x • u))
    (fun x => df (y + x • u) u) (fun x => (hf (y + x • u)).comp_hasDerivAt x (ht x))
    (hdf.comp (by fun_prop)) B D (fun _ => hB _) (fun _ => hD _)

/-- A scalar component of the derivative direction is the corresponding
cross-covariance in the linear Gaussian model. -/
theorem forrelation_gaussian_linear_cross_covariance {I J : Type} [Fintype I] [Fintype J]
    (u : Row I) (s : ℝ) (L : Row I →L[ℝ] Row J) (v : Row J) :
    cov[fun x => s * inner ℝ u x, fun x => inner ℝ v (L x); stdGaussian (Row I)] =
      inner ℝ v (s • L u) := by
  have h : (fun x => inner ℝ v (L x)) = fun x => inner ℝ (L.adjoint v) x := by
    funext x
    exact (L.adjoint_inner_left x v).symm
  rw [h, covariance_const_mul_left, row_projection_covariance, real_inner_smul_right,
    L.adjoint_inner_right, real_inner_comm (L u) v]

/-- Lemma 4.3 for observables of linear projections of a common Gaussian row.
The derivative direction is the vector of cross-covariances. -/
theorem forrelation_gaussian_linear_ibp {I J : Type} [Fintype I] [Fintype J]
    (u : Row I) (hu : ‖u‖ = 1) (s : ℝ) (L : Row I →L[ℝ] Row J)
    (f : Row J → ℝ) (df : Row J → Row J →L[ℝ] ℝ)
    (hf : ∀ y, HasFDerivAt f (df y) y) (hdf : Measurable (fun y => df y (L u)))
    (B D : ℝ) (hB : ∀ y, |f y| ≤ B) (hD : ∀ y, |df y (L u)| ≤ D) :
    (∫ x, forrelationGaussianPhi (s * inner ℝ u x) * f (L x) ∂(stdGaussian (Row I))) =
      ∫ x, forrelationGaussianKernel (s ^ 2) (s * inner ℝ u x) * df (L x) (s • L u)
        ∂(stdGaussian (Row I)) := by
  have h := forrelation_gaussian_row_ibp u hu s (fun x => f (L x))
    (fun x => (df (L x)).comp L) (fun x => (hf (L x)).comp x L.hasFDerivAt)
    (hdf.comp L.continuous.measurable) B D (fun _ => hB _) (fun _ => hD _)
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
