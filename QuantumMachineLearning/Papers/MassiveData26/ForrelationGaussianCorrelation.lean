module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPhi
public import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian smoothing preserves the source pair correlations

Condition on the first coordinate and use the law of the difference
of two independent Gaussian variables. The remaining single integral
is controlled by the lower bound on the centered CDF.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section
@[expose] public section

private theorem gaussian_affine_difference_law (b : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p => (-b) * p.1 + p.2) =
      gaussianReal 0 (1 + ⟨b ^ 2, sq_nonneg b⟩) := by
  let γ := gaussianReal 0 1
  have h₁ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) γ (γ.prod γ) :=
    ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩
  have h₂ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) γ (γ.prod γ) :=
    ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩
  have hi : IndepFun (fun p : ℝ × ℝ => (-b) * p.1) Prod.snd (γ.prod γ) :=
    indepFun_prod (by fun_prop : Measurable (fun x : ℝ => (-b) * x)) measurable_id
  have h := gaussianReal_add_gaussianReal_of_indepFun hi (gaussianReal_const_mul h₁ (-b)) h₂
  change (γ.prod γ).map (fun p : ℝ × ℝ => (-b) * p.1 + p.2) = _ at h
  change (γ.prod γ).map (fun p : ℝ × ℝ => (-b) * p.1 + p.2) = _
  rw [h, mul_zero, add_zero, mul_one]
  have hvar : (⟨(-b) ^ 2, sq_nonneg (-b)⟩ : ℝ≥0) + 1 =
      1 + ⟨b ^ 2, sq_nonneg b⟩ := by
    ext
    simp only [neg_sq, add_comm]
  exact congrArg (gaussianReal 0) hvar

private theorem gaussian_scaled_cdf (a b : ℝ) :
    (gaussianReal 0 (1 + ⟨b ^ 2, sq_nonneg b⟩)).real (Iic a) =
      (gaussianReal 0 1).real (Iic (a / Real.sqrt (1 + b ^ 2))) := by
  let s := Real.sqrt (1 + b ^ 2)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsq : s ^ 2 = 1 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hlaw : (gaussianReal 0 1).map (fun x => s * x) =
      gaussianReal 0 (1 + ⟨b ^ 2, sq_nonneg b⟩) := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    ext
    exact hsq
  rw [← hlaw, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, measureReal_def]
  congr 2
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [mul_comm s]
  exact (le_div_iff₀ hs).symm

/-- Integrating the centered CDF at an affine Gaussian input gives the
centered CDF with the input rescaled by the combined standard deviation. -/
theorem forrelationGaussianPhi_affine_average (a b : ℝ) :
    (∫ z, forrelationGaussianPhi (a + b * z) ∂(gaussianReal 0 1)) =
      forrelationGaussianPhi (a / Real.sqrt (1 + b ^ 2)) := by
  let γ := gaussianReal 0 1
  let d := fun p : ℝ × ℝ => (-b) * p.1 + p.2
  let E := d ⁻¹' Iic a
  let f := E.indicator (fun _ => (1 : ℝ))
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hE : MeasurableSet E := hd measurableSet_Iic
  have hf : Integrable f (γ.prod γ) := (integrable_const _).indicator hE
  have hfibre (z : ℝ) : (∫ y, f (z, y) ∂γ) = γ.real (Iic (a + b * z)) := by
    have he : (fun y => f (z, y)) = (Iic (a + b * z)).indicator (fun _ => (1 : ℝ)) := by
      funext y
      have hcut : (z, y) ∈ E ↔ y ≤ a + b * z := by
        change (-b) * z + y ≤ a ↔ y ≤ a + b * z
        constructor <;> intro h <;> nlinarith only [h]
      change E.indicator (fun _ => (1 : ℝ)) (z, y) =
        (Iic (a + b * z)).indicator (fun _ => (1 : ℝ)) y
      by_cases hy : y ∈ Iic (a + b * z)
      · rw [Set.indicator_of_mem (hcut.mpr hy), Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem (fun h => hy (hcut.mp h)), Set.indicator_of_notMem hy]
    rw [he]
    exact integral_indicator_one measurableSet_Iic
  have hmass : (∫ z, γ.real (Iic (a + b * z)) ∂γ) =
      γ.real (Iic (a / Real.sqrt (1 + b ^ 2))) := by
    calc
      _ = ∫ p, f p ∂(γ.prod γ) := by rw [integral_prod _ hf]; simp_rw [hfibre]
      _ = (γ.prod γ).real E := integral_indicator_one hE
      _ = (gaussianReal 0 (1 + ⟨b ^ 2, sq_nonneg b⟩)).real (Iic a) := by
        rw [← gaussian_affine_difference_law b]
        change (γ.prod γ).real E = ((γ.prod γ).map d).real (Iic a)
        simp only [measureReal_def, Measure.map_apply hd measurableSet_Iic, E]
      _ = _ := gaussian_scaled_cdf a b
  have hφ : Integrable (fun z => forrelationGaussianPhi (a + b * z)) γ := by
    apply Integrable.of_bound
      ((forrelationGaussianPhi_continuous.comp (by fun_prop)).measurable.aestronglyMeasurable)
      (1 / 2)
    exact ae_of_all _ fun x => forrelationGaussianPhi_abs_le (a + b * x)
  have hcdf : Integrable (fun z => γ.real (Iic (a + b * z))) γ := by
    have he : (fun z => forrelationGaussianPhi (a + b * z) + 1 / 2) =
        (fun z => γ.real (Iic (a + b * z))) := by
      funext z
      rw [forrelationGaussianPhi_cdf]
      dsimp [γ]
      ring
    rw [← he]
    exact hφ.add (integrable_const _)
  simp_rw [forrelationGaussianPhi_cdf]
  rw [integral_sub hcdf (integrable_const _)]
  simpa using congrArg (fun m : ℝ => m - 1 / 2) hmass

private theorem phi_abs_tangent (x : ℝ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * (|x| * Real.exp (-x ^ 2 / 6)) ≤ |forrelationGaussianPhi x| := by
  have h := forrelationGaussianPhi_lower (abs_nonneg x)
  rw [sq_abs] at h
  refine h.trans ?_
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_abs_self _
  · rw [abs_of_nonpos hx, forrelationGaussianPhi_neg]
    exact neg_le_abs _

private theorem phi_mul_tangent {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) (x : ℝ) :
    (a / (2 * Real.pi)) * (x ^ 2 * Real.exp (-x ^ 2 / 3)) ≤
      forrelationGaussianPhi x * forrelationGaussianPhi (a * x) := by
  let A := (Real.sqrt (2 * Real.pi))⁻¹
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hp : forrelationGaussianPhi x * forrelationGaussianPhi (a * x) =
      |forrelationGaussianPhi x| * |forrelationGaussianPhi (a * x)| := by
    rcases le_total 0 x with hx | hx
    · have h₁ : 0 ≤ forrelationGaussianPhi x := by
        exact (mul_nonneg hA (mul_nonneg hx (Real.exp_nonneg _))).trans (forrelationGaussianPhi_lower hx)
      have h₂ : 0 ≤ forrelationGaussianPhi (a * x) := by
        have hax := mul_nonneg ha hx
        exact (mul_nonneg hA (mul_nonneg hax (Real.exp_nonneg _))).trans (forrelationGaussianPhi_lower hax)
      rw [abs_of_nonneg h₁, abs_of_nonneg h₂]
    · have h₁ : 0 ≤ forrelationGaussianPhi (-x) := by
        have hx' : 0 ≤ -x := neg_nonneg.mpr hx
        exact (mul_nonneg hA (mul_nonneg hx' (Real.exp_nonneg _))).trans (forrelationGaussianPhi_lower hx')
      have h₂ : 0 ≤ forrelationGaussianPhi (-(a * x)) := by
        have hax : 0 ≤ -(a * x) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha hx)
        exact (mul_nonneg hA (mul_nonneg hax (Real.exp_nonneg _))).trans (forrelationGaussianPhi_lower hax)
      rw [forrelationGaussianPhi_neg] at h₁ h₂
      rw [abs_of_nonpos (neg_nonneg.mp h₁), abs_of_nonpos (neg_nonneg.mp h₂)]
      ring
  have hexp : Real.exp (-x ^ 2 / 6) ≤ Real.exp (-(a * x) ^ 2 / 6) := by
    have hsq : a ^ 2 ≤ 1 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁)]
    have h := mul_le_mul_of_nonneg_right hsq (sq_nonneg x)
    exact Real.exp_le_exp.mpr (by nlinarith only [h])
  have h₂ : A * (a * |x| * Real.exp (-x ^ 2 / 6)) ≤ |forrelationGaussianPhi (a * x)| := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hA).trans ?_
    simpa only [A, abs_mul, abs_of_nonneg ha] using phi_abs_tangent (a * x)
  have hprod : A * (|x| * Real.exp (-x ^ 2 / 6)) * (A * (a * |x| * Real.exp (-x ^ 2 / 6))) ≤
       |forrelationGaussianPhi x| * |forrelationGaussianPhi (a * x)| :=
    mul_le_mul (phi_abs_tangent x) h₂ (by positivity) (abs_nonneg _)
  rw [hp]
  refine le_trans ?_ hprod
  apply le_of_eq
  have hA₂ : A ^ 2 = (2 * Real.pi)⁻¹ := by
    dsimp [A]
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hx₂ := sq_abs x
  have he : Real.exp (-x ^ 2 / 6) ^ 2 = Real.exp (-x ^ 2 / 3) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = A ^ 2 * a * |x| ^ 2 * Real.exp (-x ^ 2 / 6) ^ 2 := by
      rw [hA₂, hx₂, he]
      ring
    _ = _ := by ring

private theorem phi_scaled_average_lower {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (9 / 160 : ℝ) * a ≤ ∫ x, forrelationGaussianPhi x * forrelationGaussianPhi (a * x)
      ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  have ht : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2 / 3)) γ := by
    by_contra h
    have hz := integral_undef h
    change (∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 3) ∂(gaussianReal 0 1)) = 0 at hz
    rw [forrelation_gaussian_tilt_second_moment] at hz
    exact (ne_of_gt (by positivity : 0 < (3 / 5 : ℝ) * Real.sqrt (3 / 5))) hz
  have hg : Integrable (fun x => forrelationGaussianPhi x * forrelationGaussianPhi (a * x)) γ := by
    refine Integrable.of_bound (by
      have hc : Continuous (fun x : ℝ => forrelationGaussianPhi x * forrelationGaussianPhi (a * x)) :=
        forrelationGaussianPhi_continuous.mul (forrelationGaussianPhi_continuous.comp (by fun_prop))
      exact hc.measurable.aestronglyMeasurable) (1 / 4) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (forrelationGaussianPhi_abs_le _) (forrelationGaussianPhi_abs_le _)
        (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hm := integral_mono (ht.const_mul (a / (2 * Real.pi))) hg (phi_mul_tangent ha ha₁)
  rw [integral_const_mul, forrelation_gaussian_tilt_second_moment] at hm
  refine le_trans ?_ hm
  have hs : (3 / 4 : ℝ) ≤ Real.sqrt (3 / 5) := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hpi : (1 / 8 : ℝ) ≤ (2 * Real.pi)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_le_four])
  calc
    _ = (a * (1 / 8 : ℝ)) * ((3 / 5 : ℝ) * (3 / 4)) := by ring
    _ ≤ (a * (2 * Real.pi)⁻¹) * ((3 / 5 : ℝ) * Real.sqrt (3 / 5)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpi ha) (mul_le_mul_of_nonneg_left hs (by norm_num))
        (by norm_num) (by positivity)
    _ = _ := by ring

/-- Lemma 4.6 for a Gaussian pair realized from two independent
standard normal variables. The bound also holds for degenerate pairs. -/
theorem forrelation_gaussian_pair_correlation {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    ρ ^ 2 / 32 ≤ ρ * ∫ p : ℝ × ℝ,
      forrelationGaussianPhi p.1 * forrelationGaussianPhi
        (ρ * p.1 + Real.sqrt (1 - ρ ^ 2) * p.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  let γ := gaussianReal 0 1
  let b := Real.sqrt (1 - ρ ^ 2)
  let s := Real.sqrt (2 - ρ ^ 2)
  let a := |ρ| / s
  have hρ₂ : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs ρ]
    exact (pow_le_pow_left₀ (abs_nonneg _) hρ _).trans_eq (one_pow _)
  have hs₁ : 1 ≤ s := by
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hs : 0 < s := by linarith
  have hsl : s ≤ 3 / 2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by nlinarith [sq_nonneg ρ]⟩
  have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hs.le
  have ha₁ : a ≤ 1 := (div_le_one hs).mpr (hρ.trans hs₁)
  have haLower : (2 / 3 : ℝ) * |ρ| ≤ a := by
    apply (le_div_iff₀ hs).mpr
    have h := mul_le_mul_of_nonneg_left hsl (show 0 ≤ (2 / 3 : ℝ) * |ρ| by positivity)
    nlinarith only [h]
  have hbEq : Real.sqrt (1 + b ^ 2) = s := by
    unfold b s
    rw [Real.sq_sqrt (sub_nonneg.mpr hρ₂)]
    congr 1
    ring
  let f := fun p : ℝ × ℝ =>
    forrelationGaussianPhi p.1 * forrelationGaussianPhi (ρ * p.1 + b * p.2)
  have hf : Integrable f (γ.prod γ) := by
    have hc : Measurable f := (forrelationGaussianPhi_continuous.measurable.comp measurable_fst).mul
      (forrelationGaussianPhi_continuous.measurable.comp (by fun_prop))
    refine Integrable.of_bound hc.aestronglyMeasurable (1 / 4) (ae_of_all _ fun x => ?_)
    change |forrelationGaussianPhi x.1 * forrelationGaussianPhi (ρ * x.1 + b * x.2)| ≤ _
    rw [abs_mul]
    exact (mul_le_mul (forrelationGaussianPhi_abs_le _) (forrelationGaussianPhi_abs_le _)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have heq : (∫ p, f p ∂(γ.prod γ)) =
      ∫ x, forrelationGaussianPhi x * forrelationGaussianPhi ((ρ / s) * x) ∂γ := by
    rw [integral_prod _ hf]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change (∫ y, forrelationGaussianPhi x * forrelationGaussianPhi (ρ * x + b * y) ∂γ) = _
      rw [integral_const_mul, forrelationGaussianPhi_affine_average, hbEq]
      congr 2
      ring
  have hsigned : ρ * (∫ p, f p ∂(γ.prod γ)) =
      |ρ| * ∫ x, forrelationGaussianPhi x * forrelationGaussianPhi (a * x) ∂γ := by
    rw [heq]
    rcases le_total 0 ρ with hp | hn
    · simp [a, abs_of_nonneg hp]
    · rw [abs_of_nonpos hn]
      rw [show ρ / s = -a by dsimp [a]; rw [abs_of_nonpos hn]; ring]
      simp_rw [neg_mul, forrelationGaussianPhi_neg, mul_neg, integral_neg]
      rw [mul_neg]
  change ρ ^ 2 / 32 ≤ ρ * ∫ p, f p ∂(γ.prod γ)
  rw [hsigned]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (phi_scaled_average_lower ha ha₁) (abs_nonneg _))
  have h := mul_le_mul_of_nonneg_left haLower (abs_nonneg ρ)
  nlinarith only [h, sq_abs ρ, sq_nonneg ρ]

end
end
end QuantumMachineLearning.Papers.MassiveData26
