module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianRowIBP
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variance interpolation of a standard Gaussian row

For the zero-endpoint interpolation in Bansal–Sinha Lemma 2.3,
differentiate the expectation along `sqrt t` and apply Gaussian
integration by parts in each basis direction. Arbitrary linear
Gaussian observations are covered by composing the test function
with their linear map.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- The derivative obtained directly by differentiating a Gaussian
expectation along the scale `sqrt t`. -/
theorem forrelation_gaussian_scale_hasDerivAt {I : Type} [Fintype I]
    (f : Row I → ℝ) (df : Row I → Row I →L[ℝ] ℝ)
    (hf : ∀ x, HasFDerivAt f (df x) x) (hd : Continuous df)
    (B D : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, ‖df x‖ ≤ D)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r => ∫ x, f (Real.sqrt r • x) ∂(stdGaussian (Row I)))
      ((1 / (2 * Real.sqrt t)) *
        ∫ x, df (Real.sqrt t • x) x ∂(stdGaussian (Row I))) t := by
  let P := stdGaussian (Row I)
  let F (r : ℝ) (x : Row I) := f (Real.sqrt r • x)
  let F' (r : ℝ) (x : Row I) := (1 / (2 * Real.sqrt r)) * df (Real.sqrt r • x) x
  let C : ℝ := (1 / (2 * Real.sqrt (t / 2))) * D
  have hfC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hFm (r : ℝ) : Measurable (F r) := hfC.measurable.comp (by fun_prop)
  have hF'm (r : ℝ) : Measurable (F' r) :=
    ((hd.comp (by fun_prop : Continuous (fun x : Row I => Real.sqrt r • x))).clm_apply
      continuous_id).measurable.const_mul _
  have hFi : Integrable (F t) P :=
    Integrable.of_bound (hFm _).aestronglyMeasurable B (ae_of_all _ fun x => hB (Real.sqrt t • x))
  have hnorm : Integrable (fun x : Row I => ‖x‖) P := IsGaussian.integrable_id.norm
  have hcpos : 0 < (2 : ℝ) * Real.sqrt (t / 2) := by positivity
  have hbound (r : ℝ) (hr : r ∈ Ioi (t / 2)) (x : Row I) : ‖F' r x‖ ≤ C * ‖x‖ := by
    have hr' : 0 < r := (half_pos ht).trans (mem_Ioi.mp hr)
    have hcoef : 1 / (2 * Real.sqrt r) ≤ 1 / (2 * Real.sqrt (t / 2)) :=
      one_div_le_one_div_of_le hcpos
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mem_Ioi.mp hr).le) (by norm_num))
    have hdx : |df (Real.sqrt r • x) x| ≤ D * ‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact ((df (Real.sqrt r • x)).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
    change |(1 / (2 * Real.sqrt r)) * df (Real.sqrt r • x) x| ≤ C * ‖x‖
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.sqrt r))]
    exact (mul_le_mul hcoef hdx (abs_nonneg _) (le_of_lt (one_div_pos.mpr hcpos))).trans_eq
      (by dsimp [C]; ring)
  have hdiff (r : ℝ) (hr : r ∈ Ioi (t / 2)) (x : Row I) : HasDerivAt (F · x) (F' r x) r := by
    have hr' : 0 < r := (half_pos ht).trans (mem_Ioi.mp hr)
    have hs := (Real.hasDerivAt_sqrt hr'.ne').smul_const x
    simpa only [F, F', Function.comp_def, map_smul, smul_eq_mul] using
      (hf (Real.sqrt r • x)).comp_hasDerivAt r hs
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := F) (F' := F') (x₀ := t) (s := Ioi (t / 2)) (bound := fun x => C * ‖x‖)
    (Ioi_mem_nhds (half_lt_self ht))
    (Eventually.of_forall fun r => (hFm r).aestronglyMeasurable)
    hFi (hF'm t).aestronglyMeasurable
    (ae_of_all _ fun x r hr => hbound r hr x)
    (hnorm.const_mul C) (ae_of_all _ fun x r hr => hdiff r hr x)
  have he : (∫ x, F' t x ∂P) = (1 / (2 * Real.sqrt t)) * ∫ x, df (Real.sqrt t • x) x ∂P :=
    integral_const_mul _ _
  rw [he] at h
  exact h.2

/-- Lemma 2.3 for a scaled standard Gaussian row. The second-order
term is the trace in the Gaussian row coordinates. -/
theorem forrelation_gaussian_variance_hasDerivAt {I : Type} [Fintype I]
    (f : Row I → ℝ) (df : Row I → Row I →L[ℝ] ℝ)
    (ddf : Row I → Row I →L[ℝ] (Row I →L[ℝ] ℝ))
    (hf : ∀ x, HasFDerivAt f (df x) x) (hd : ∀ x, HasFDerivAt df (ddf x) x) (hdd : Continuous ddf)
    (B D H : ℝ) (hB : ∀ x, |f x| ≤ B) (hD : ∀ x, ‖df x‖ ≤ D) (hH : ∀ x, ‖ddf x‖ ≤ H)
    {t : ℝ} (ht : 0 < t) :
    let e := EuclideanSpace.basisFun I ℝ
    HasDerivAt (fun r => ∫ x, f (Real.sqrt r • x) ∂(stdGaussian (Row I)))
      (1 / 2 * ∫ x, ∑ i, ddf (Real.sqrt t • x) (e i) (e i) ∂(stdGaussian (Row I))) t := by
  let P := stdGaussian (Row I)
  let e := EuclideanSpace.basisFun I ℝ
  let r := Real.sqrt t
  let S := r • ContinuousLinearMap.id ℝ (Row I)
  let g (i : I) (x : Row I) := df (S x) (e i)
  let dg (i : I) (x : Row I) := (ContinuousLinearMap.apply ℝ ℝ (e i)).comp ((ddf (S x)).comp S)
  let K (i : I) (x : Row I) := ddf (S x) (e i) (e i)
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  have hdc : Continuous df := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hgD (i : I) (x : Row I) : |g i x| ≤ D := by
    rw [← Real.norm_eq_abs]
    change ‖df (S x) (e i)‖ ≤ D
    exact ((df (S x)).le_opNorm _).trans (by rw [e.norm_eq_one i, mul_one]; exact hD _)
  have hK (i : I) (x : Row I) : |K i x| ≤ H := by
    rw [← Real.norm_eq_abs]
    change ‖ddf (S x) (e i) (e i)‖ ≤ H
    refine ((ddf (S x) (e i)).le_opNorm _).trans ?_
    rw [e.norm_eq_one i, mul_one]
    exact ((ddf (S x)).le_opNorm _).trans (by rw [e.norm_eq_one i, mul_one]; exact hH _)
  have hgm (i : I) : Measurable (g i) :=
    ((ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp (hdc.comp S.continuous)).measurable
  have hKm (i : I) : Measurable (K i) :=
    (((hdd.comp S.continuous).clm_apply continuous_const).clm_apply continuous_const).measurable
  have hKint (i : I) : Integrable (K i) P :=
    Integrable.of_bound (hKm i).aestronglyMeasurable H (ae_of_all _ (hK i))
  have hgi (i : I) (x : Row I) : HasFDerivAt (g i) (dg i x) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp x ((hd (S x)).comp x S.hasFDerivAt)
  have hdi (i : I) (x : Row I) : dg i x (e i) = r * K i x := by
    simp only [dg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, K]
    have hS (z : Row I) : S z = r • z := rfl
    rw [hS (e i), map_smul, smul_apply, smul_eq_mul]
  have helem (i : I) : (∫ x, inner ℝ (e i) x * g i x ∂P) = r * ∫ x, K i x ∂P := by
    have hM : Measurable (fun x => dg i x (e i)) := by
      simp_rw [hdi]
      exact (hKm i).const_mul _
    have hDb (x : Row I) : |dg i x (e i)| ≤ r * H := by
      rw [hdi, abs_mul, abs_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (hK i x) hr.le
    have he := forrelation_gaussian_row_stein (e i) (e.norm_eq_one i) (g i) (dg i)
      (hgi i) hM D (r * H) (hgD i) hDb
    simp_rw [hdi] at he
    rwa [integral_const_mul] at he
  have hproj (i : I) : Integrable (fun x => inner ℝ (e i) x * g i x) P :=
    forrelation_gaussian_row_mul_integrable (e i) (g i) (hgm i) D (hgD i)
  have hpoint (x : Row I) : df (S x) x = ∑ i, inner ℝ (e i) x * g i x := by
    calc
      _ = df (S x) (∑ i, inner ℝ (e i) x • e i) := congrArg (df (S x)) (e.sum_repr' x).symm
      _ = _ := by simp only [map_sum, map_smul, g, smul_eq_mul]
  have hscale : (∫ x, df (S x) x ∂P) = r * ∫ x, ∑ i, K i x ∂P := by
    rw [integral_congr_ae (ae_of_all _ hpoint), integral_finsetSum _ (fun i _ => hproj i),
      integral_finsetSum _ (fun i _ => hKint i), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => helem i)
  have h := forrelation_gaussian_scale_hasDerivAt f df hf hdc B D hB hD ht
  change HasDerivAt (fun u => ∫ x, f (Real.sqrt u • x) ∂P)
    ((1 / (2 * r)) * ∫ x, df (S x) x ∂P) t at h
  rw [hscale, ← mul_assoc, show 1 / (2 * r) * r = (1 / 2 : ℝ) by field_simp [hr.ne']] at h
  exact h

end
end
end QuantumMachineLearning.Papers.MassiveData26
