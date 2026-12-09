module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianMoments
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-!
# Bounds for all derivatives of the Gaussian density

The characteristic function of the standard normal is the
unnormalized density. Differentiating the characteristic function
bounds the scalar derivatives by its absolute moments. This proves
the density bound (2.3) used in Lemma 4.3.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory
open scoped ContDiff
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)

noncomputable section
@[expose] public section

/-- The paper's Gaussian density is smooth. -/
theorem forrelation_gaussDensity_contDiff : ContDiff ℝ ⊤ gaussDensity := by
  unfold gaussDensity
  fun_prop

private theorem iteratedDeriv_ofReal (f : ℝ → ℝ) (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    iteratedDeriv n (fun x => (f x : ℂ)) = fun x => Complex.ofReal (iteratedDeriv n f x) := by
  induction n with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
    funext x
    have h := (hf.differentiable_iteratedDeriv n (by simp)).differentiableAt (x := x)
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h.hasDerivAt).deriv

private theorem charFun_std_normal (x : ℝ) :
    charFun (gaussianReal 0 1) x = (Real.exp (-(x ^ 2) / 2) : ℂ) := by
  rw [charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  simp [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow, neg_div]

private theorem exp_iteratedDeriv_abs_le_moment (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) x| ≤
      forrelationGaussianAbsMoment n := by
  let e := fun u : ℝ => Real.exp (-(u ^ 2) / 2)
  have he : ContDiff ℝ ⊤ e := by dsimp [e]; fun_prop
  have hc : charFun (gaussianReal 0 1) = fun u => (e u : ℂ) := funext charFun_std_normal
  have hi : MemLp id (n : ENNReal) (gaussianReal 0 1) := memLp_id_gaussianReal' (p := (n : ENNReal)) (by simp)
  have hd := iteratedDeriv_charFun (t := x) hi
  rw [hc, iteratedDeriv_ofReal e he n] at hd
  change Complex.ofReal (iteratedDeriv n e x) = _ at hd
  have hnorm : ∀ᵐ (z : ℝ) ∂(gaussianReal 0 1),
      ‖(z : ℂ) ^ n * Complex.exp (x * z * Complex.I)‖ ≤ |z| ^ n := by
    exact ae_of_all _ fun z => by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  calc
    _ = ‖Complex.ofReal (iteratedDeriv n e x)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖∫ z : ℝ, (z : ℂ) ^ n * Complex.exp (x * z * Complex.I) ∂(gaussianReal 0 1)‖ := by
      rw [hd, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    _ ≤ _ := norm_integral_le_of_norm_le (forrelation_gaussian_abs_pow_integrable n) hnorm

/-- The factorial estimate in (2.3) for the normal density of the paper. -/
theorem forrelation_gaussDensity_iteratedDeriv_abs_le_factorial (n : ℕ) (x : ℝ) :
    |iteratedDeriv n gaussDensity x| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (n.factorial : ℝ) := by
  let e := fun u : ℝ => Real.exp (-(u ^ 2) / 2)
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  change |iteratedDeriv n (fun u => c * e u) x| ≤ _
  rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    ((exp_iteratedDeriv_abs_le_moment n x).trans (forrelation_gaussian_abs_moment_le_sqrt_factorial n)) hc

/-- The density bound in equation (2.3) used for the kernel estimates. -/
theorem forrelation_gaussDensity_iteratedDeriv_abs_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n gaussDensity x| ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hc₁ : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).2
      nlinarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ hs
  calc
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (n.factorial : ℝ) :=
      forrelation_gaussDensity_iteratedDeriv_abs_le_factorial n x
    _ ≤ 1 * Real.sqrt (n.factorial : ℝ) := mul_le_mul_of_nonneg_right hc₁ (Real.sqrt_nonneg _)
    _ ≤ _ := by simpa only [one_mul] using forrelation_sqrt_factorial_le_rpow n


/-- The derivative of the centered CDF is the source Gaussian density. -/
theorem forrelationGaussianPhi_hasDerivAt (x : ℝ) :
    HasDerivAt forrelationGaussianPhi (gaussDensity x) x := by
  have hc := forrelation_gaussDensity_contDiff.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Every positive-order CDF derivative is the density derivative of one lower order. -/
theorem forrelationGaussianPhi_iteratedDeriv_succ (n : ℕ) :
    iteratedDeriv (n + 1) forrelationGaussianPhi = iteratedDeriv n gaussDensity := by
  have he : deriv forrelationGaussianPhi = gaussDensity :=
    funext fun x => (forrelationGaussianPhi_hasDerivAt x).deriv
  rw [iteratedDeriv_succ', he]

/-- The centered CDF has bounded derivatives of all positive orders. -/
theorem forrelationGaussianPhi_iteratedDeriv_abs_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv (n + 1) forrelationGaussianPhi x| ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  rw [forrelationGaussianPhi_iteratedDeriv_succ]
  exact forrelation_gaussDensity_iteratedDeriv_abs_le n x

/-- The centered CDF is smooth, including at the origin. -/
theorem forrelationGaussianPhi_contDiff : ContDiff ℝ ∞ forrelationGaussianPhi := by
  apply contDiff_infty_iff_deriv.mpr
  have he : deriv forrelationGaussianPhi = gaussDensity :=
    funext fun x => (forrelationGaussianPhi_hasDerivAt x).deriv
  refine ⟨fun x => (forrelationGaussianPhi_hasDerivAt x).differentiableAt, ?_⟩
  rw [he]
  exact forrelation_gaussDensity_contDiff.of_le le_top
end
end
end QuantumMachineLearning.Papers.MassiveData26
