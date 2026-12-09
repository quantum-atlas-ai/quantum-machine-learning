module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianKernelDerivatives
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianRowIBP
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Integration by parts for coordinate products in one Gaussian row

In Bansal–Sinha's configuration expansion, each coordinate contributes
one centered CDF, a density derivative, or a kernel derivative.
Integration by parts takes a CDF at the selected coordinate to a kernel
and differentiates one of the other coordinate factors.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)
open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- A scalar factor appearing in the Forrelation configuration expansion. -/
inductive ForrelationGaussianFactor where
  | cdf
  | density (order : ℕ)
  | kernel (order : ℕ)
  deriving DecidableEq

/-- Interpret a configuration factor at row variance `t`. -/
def ForrelationGaussianFactor.value (t : ℝ) : ForrelationGaussianFactor → ℝ → ℝ
  | .cdf => forrelationGaussianPhi
  | .density n => iteratedDeriv n gaussDensity
  | .kernel n => iteratedDeriv n (forrelationGaussianKernel t)

/-- Differentiation changes a CDF to the density and raises the derivative order of the other factors. -/
def ForrelationGaussianFactor.derivative : ForrelationGaussianFactor → ForrelationGaussianFactor
  | .cdf => .density 0
  | .density n => .density (n + 1)
  | .kernel n => .kernel (n + 1)

/-- The uniform bound on this scalar factor from the density and kernel bounds. -/
def ForrelationGaussianFactor.bound : ForrelationGaussianFactor → ℝ
  | .cdf => 1
  | .density n | .kernel n => (n : ℝ) ^ ((n : ℝ) / 2)

theorem ForrelationGaussianFactor.hasDerivAt (f : ForrelationGaussianFactor) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (f.value t) (f.derivative.value t x) x := by
  cases f with
  | cdf => simpa only [value, derivative, iteratedDeriv_zero] using forrelationGaussianPhi_hasDerivAt x
  | density n =>
    change HasDerivAt (iteratedDeriv n gaussDensity) (iteratedDeriv (n + 1) gaussDensity x) x
    rw [iteratedDeriv_succ]
    exact (forrelation_gaussDensity_contDiff.differentiable_iteratedDeriv n (by simp) x).hasDerivAt
  | kernel n =>
    change HasDerivAt (iteratedDeriv n (forrelationGaussianKernel t))
      (iteratedDeriv (n + 1) (forrelationGaussianKernel t) x) x
    rw [iteratedDeriv_succ]
    exact ((forrelationGaussianKernel_contDiff ht).differentiable_iteratedDeriv n
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) x).hasDerivAt

theorem ForrelationGaussianFactor.continuous (f : ForrelationGaussianFactor) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (f.value t) :=
  continuous_iff_continuousAt.mpr fun x => (f.hasDerivAt ht x).continuousAt

theorem ForrelationGaussianFactor.abs_le_bound (f : ForrelationGaussianFactor) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |f.value t x| ≤ f.bound := by
  cases f with
  | cdf => exact (forrelationGaussianPhi_abs_le x).trans (by norm_num [bound])
  | density n => exact forrelation_gaussDensity_iteratedDeriv_abs_le n x
  | kernel n => exact forrelationGaussianKernel_iteratedDeriv_abs_le n ht x

/-- A product of scalar configuration factors on linear projections of a row. -/
def forrelationGaussianFactorProduct {I J : Type} [Fintype I] (t : ℝ)
    (v : J → Row I) (S : Finset J) (f : J → ForrelationGaussianFactor) (x : Row I) : ℝ :=
  ∏ j ∈ S, (f j).value t (inner ℝ (v j) x)

private theorem factor_product_continuous {I J : Type} [Fintype I] (t : ℝ) (ht : 0 ≤ t)
    (v : J → Row I) (S : Finset J) (f : J → ForrelationGaussianFactor) :
    Continuous (forrelationGaussianFactorProduct t v S f) := by
  unfold forrelationGaussianFactorProduct
  exact continuous_finsetProd _ fun j _ => ((f j).continuous ht).comp (innerSL ℝ (v j)).continuous

private theorem factor_product_abs_le {I J : Type} [Fintype I] (t : ℝ) (ht : 0 ≤ t)
    (v : J → Row I) (S : Finset J) (f : J → ForrelationGaussianFactor) (x : Row I) :
    |forrelationGaussianFactorProduct t v S f x| ≤ ∏ j ∈ S, (f j).bound := by
  rw [forrelationGaussianFactorProduct, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => (f j).abs_le_bound ht _)

/-- The Gaussian expectation of a configuration product is an integral of a bounded continuous function. -/
theorem forrelation_gaussian_factor_product_integrable {I J : Type} [Fintype I] (t : ℝ) (ht : 0 ≤ t)
    (v : J → Row I) (S : Finset J) (f : J → ForrelationGaussianFactor) :
    Integrable (forrelationGaussianFactorProduct t v S f) (stdGaussian (Row I)) :=
  Integrable.of_bound (factor_product_continuous t ht v S f).measurable.aestronglyMeasurable _
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using factor_product_abs_le t ht v S f x)

private theorem factor_product_update {I J : Type} [Fintype I] [DecidableEq J] (t : ℝ)
    (v : J → Row I) (S : Finset J) (f : J → ForrelationGaussianFactor) {j : J} (hj : j ∈ S)
    (g : ForrelationGaussianFactor) (x : Row I) :
    forrelationGaussianFactorProduct t v S (Function.update f j g) x =
      forrelationGaussianFactorProduct t v (S.erase j) f x * g.value t (inner ℝ (v j) x) := by
  unfold forrelationGaussianFactorProduct
  rw [← Finset.prod_erase_mul S (fun i => (Function.update f j g i).value t (inner ℝ (v i) x)) hj,
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private theorem factor_product_ibp {I J : Type} [Fintype I] [DecidableEq J]
    (u : Row I) (hu : ‖u‖ = 1) (s : ℝ)
    (v : J → Row I) (S : Finset J) (f : J → ForrelationGaussianFactor) :
    (∫ x, forrelationGaussianPhi (s * inner ℝ u x) * forrelationGaussianFactorProduct (s ^ 2) v S f x
      ∂(stdGaussian (Row I))) =
      ∑ j ∈ S, (s * inner ℝ (v j) u) *
        ∫ x, forrelationGaussianKernel (s ^ 2) (s * inner ℝ u x) *
          forrelationGaussianFactorProduct (s ^ 2) v S (Function.update f j (f j).derivative) x
          ∂(stdGaussian (Row I)) := by
  let t := s ^ 2
  have ht : 0 ≤ t := sq_nonneg s
  let P := stdGaussian (Row I)
  let g := forrelationGaussianFactorProduct t v S f
  let b (j : J) (x : Row I) := forrelationGaussianFactorProduct t v S (Function.update f j (f j).derivative) x
  let dg (x : Row I) : Row I →L[ℝ] ℝ := ∑ j ∈ S, b j x • innerSL ℝ (v j)
  let K (x : Row I) := forrelationGaussianKernel t (s * inner ℝ u x)
  have hder (x : Row I) : HasFDerivAt g (dg x) x := by
    have h := HasFDerivAt.finsetProd (u := S) (fun j _ =>
      ((f j).hasDerivAt ht (inner ℝ (v j) x)).comp_hasFDerivAt x (innerSL ℝ (v j)).hasFDerivAt)
    refine h.congr_fderiv ?_
    apply Finset.sum_congr rfl
    intro j hj
    rw [smul_smul]
    congr 1
    exact (factor_product_update t v S f hj (f j).derivative x).symm
  have happly (x : Row I) : dg x u = ∑ j ∈ S, inner ℝ (v j) u * b j x := by
    simp only [dg, sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, mul_comm]
  have hbound (x : Row I) : |dg x u| ≤
      ∑ j ∈ S, |inner ℝ (v j) u| * ∏ i ∈ S, (Function.update f j (f j).derivative i).bound := by
    rw [happly]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (factor_product_abs_le t ht v S _ x) (abs_nonneg _)
  have hcont (j : J) : Continuous (b j) := factor_product_continuous t ht v S _
  have hmeas : Measurable (fun x => dg x u) := by
    simp_rw [happly]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (hcont j)).measurable
  have hK : Continuous K :=
    ((ForrelationGaussianFactor.kernel 0).continuous ht).comp (by
      exact (innerSL ℝ u).continuous.const_mul s)
  have hKi (j : J) : Integrable (fun x => K x * b j x) P := by
    refine Integrable.of_bound (hK.mul (hcont j)).measurable.aestronglyMeasurable
      (∏ i ∈ S, (Function.update f j (f j).derivative i).bound) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |K x| ≤ 1 := by
      simpa only [K, ForrelationGaussianFactor.value, ForrelationGaussianFactor.bound, iteratedDeriv_zero,
        Nat.cast_zero, zero_div, Real.rpow_zero] using
        (ForrelationGaussianFactor.kernel 0).abs_le_bound ht (s * inner ℝ u x)
    have hm := mul_le_mul_of_nonneg_right h1 (abs_nonneg (b j x))
    exact (by simpa only [one_mul] using hm : |K x| * |b j x| ≤ |b j x|).trans
      (factor_product_abs_le t ht v S _ x)
  change (∫ x, forrelationGaussianPhi (s * inner ℝ u x) * g x ∂P) =
    ∑ j ∈ S, (s * inner ℝ (v j) u) * ∫ x, K x * b j x ∂P
  rw [forrelation_gaussian_row_ibp u hu s g dg hder hmeas _ _ (factor_product_abs_le t ht v S f) hbound]
  change s * (∫ x, K x * dg x u ∂P) = _
  have he (x : Row I) : K x * dg x u = ∑ j ∈ S, inner ℝ (v j) u * (K x * b j x) := by
    rw [happly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _ => (hKi j).const_mul _), Finset.mul_sum]
  simp only [integral_const_mul, mul_assoc]

/-- Absorb a CDF factor in one selected coordinate. Each resulting row
integral has a kernel at that coordinate and a derivative at the
coordinate chosen by the covariance sum. -/
theorem forrelation_gaussian_factor_product_absorb {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (S : Finset J) (f : J → ForrelationGaussianFactor)
    {a : J} (ha : a ∈ S) (hf : f a = .cdf) (hu : ‖u a‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, forrelationGaussianFactorProduct t (fun j => Real.sqrt t • u j) S f x ∂(stdGaussian (Row I))) =
      ∑ j ∈ S.erase a, (t * inner ℝ (u j) (u a)) *
        ∫ x, forrelationGaussianFactorProduct t (fun i => Real.sqrt t • u i) S
          (Function.update (Function.update f j (f j).derivative) a (.kernel 0)) x
          ∂(stdGaussian (Row I)) := by
  let s := Real.sqrt t
  let v := fun j => s • u j
  let P := stdGaussian (Row I)
  have hs : s ^ 2 = t := Real.sq_sqrt ht
  have hleft (x : Row I) : forrelationGaussianFactorProduct t v S f x =
      forrelationGaussianPhi (s * inner ℝ (u a) x) * forrelationGaussianFactorProduct t v (S.erase a) f x := by
    unfold forrelationGaussianFactorProduct
    rw [← Finset.prod_erase_mul S (fun i => (f i).value t (inner ℝ (v i) x)) ha, hf]
    simp only [v, ForrelationGaussianFactor.value, real_inner_smul_left, mul_comm]
  change (∫ x, forrelationGaussianFactorProduct t v S f x ∂P) = _
  simp_rw [hleft]
  have hi := factor_product_ibp (u a) hu s v (S.erase a) f
  rw [hs] at hi
  rw [hi]
  apply Finset.sum_congr rfl
  intro j _
  have hcoeff : s * inner ℝ (v j) (u a) = t * inner ℝ (u j) (u a) := by
    calc
      _ = s ^ 2 * inner ℝ (u j) (u a) := by simp only [v, real_inner_smul_left, pow_two, mul_assoc]
      _ = _ := by rw [hs]
  rw [hcoeff]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  rw [factor_product_update _ _ _ _ ha]
  simp only [ForrelationGaussianFactor.value, iteratedDeriv_zero, v, s, real_inner_smul_left, mul_comm]

end
end
end QuantumMachineLearning.Papers.MassiveData26
