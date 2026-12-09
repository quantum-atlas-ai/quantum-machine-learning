module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import QuantumMachineLearning.Papers.LearningExperiments21.MaskedLikelihood
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Tactic.Linarith

/-!

# Measurable decision bounds for a shared hidden sign

The finite product estimate applies pointwise to the likelihood of an
arbitrary measurable transcript. Integrating it controls the difference
of probabilities of any measurable decision event.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory
open QuantumMachineLearning.Papers.LearningExperiments21 (masked_likelihood_lower)
open scoped BigOperators ENNReal

/-- The two complete transcript laws mixed with one common fair sign. -/
public noncomputable def measurableHiddenSignLaw {X : Type} [MeasurableSpace X]
    (positive negative : Measure X) : Measure X :=
  (2 : ℝ≥0∞)⁻¹ • (positive + negative)

/-- A fair mixture of probability laws is a probability law. -/
public instance measurableHiddenSignLaw_isProbabilityMeasure {X : Type} [MeasurableSpace X]
    (positive negative : Measure X) [IsProbabilityMeasure positive] [IsProbabilityMeasure negative] :
    IsProbabilityMeasure (measurableHiddenSignLaw positive negative) where
  measure_univ := by
    rw [measurableHiddenSignLaw, Measure.smul_apply, Measure.add_apply, measure_univ,
      measure_univ, one_add_one_eq_two, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Domination of both signed laws implies domination of their fair mixture. -/
public theorem measurableHiddenSignLaw_absolutelyContinuous {X : Type} [MeasurableSpace X]
    {positive negative reference : Measure X} (hp : positive ≪ reference) (hn : negative ≪ reference) :
    measurableHiddenSignLaw positive negative ≪ reference :=
  (hp.add_left hn).smul_left (2 : ℝ≥0∞)⁻¹

/-- The hidden-sign law gives each event the mean of its two masses. -/
public theorem measurableHiddenSignLaw_real {X : Type} [MeasurableSpace X]
    (positive negative : Measure X) [IsFiniteMeasure positive] [IsFiniteMeasure negative] (s : Set X) :
    (measurableHiddenSignLaw positive negative).real s = (positive.real s + negative.real s) / 2 := by
  rw [measureReal_def, measurableHiddenSignLaw, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  change (2 : ℝ)⁻¹ * ((positive s).toReal + (negative s).toReal) =
    ((positive s).toReal + (negative s).toReal) / 2
  rw [div_eq_mul_inv, mul_comm]

/-- Mixing the two complete laws averages their Radon–Nikodym derivatives. -/
public theorem measurableHiddenSignLaw_rnDeriv_real {X : Type} [MeasurableSpace X]
    (positive negative reference : Measure X) [IsFiniteMeasure positive] [IsFiniteMeasure negative]
    [IsFiniteMeasure reference] :
    ∀ᵐ x ∂reference, ((measurableHiddenSignLaw positive negative).rnDeriv reference x).toReal =
      ((positive.rnDeriv reference x).toReal + (negative.rnDeriv reference x).toReal) / 2 := by
  have hs := Measure.rnDeriv_smul_left_of_ne_top' (μ := reference)
    (ν := positive + negative) (r := (2 : ℝ≥0∞)⁻¹) (by simp)
  filter_upwards [hs, Measure.rnDeriv_add' positive negative reference,
    Measure.rnDeriv_ne_top positive reference, Measure.rnDeriv_ne_top negative reference]
    with x hx hadd hp hn
  rw [measurableHiddenSignLaw, hx, Pi.smul_apply, smul_eq_mul, hadd, Pi.add_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_add hp hn]
  change (2 : ℝ)⁻¹ * _ = _
  rw [div_eq_mul_inv, mul_comm]

/-- A masked likelihood bounds the signed difference on every decision
event by the expected sum of squared tilts under the reference law. -/
public theorem measurable_masked_decision_deficit_le {X : Type} [MeasurableSpace X]
    {t : ℕ} (reference alternative : Measure X) [IsFiniteMeasure reference]
    [IsFiniteMeasure alternative] (hac : alternative ≪ reference)
    (u : X → Fin t → ℝ)
    (hu : ∀ᵐ x ∂reference, ∀ i, u x i ∈ Set.Icc (-1 : ℝ) 1)
    (hmoment : Integrable (fun x => ∑ i, u x i ^ 2) reference)
    (hfactor : ∀ᵐ x ∂reference, (alternative.rnDeriv reference x).toReal =
      ((∏ i, (1 + u x i)) + ∏ i, (1 - u x i)) / 2)
    (s : Set X) :
    reference.real s - alternative.real s ≤ ∫ x, ∑ i, u x i ^ 2 ∂reference := by
  have hdensity : Integrable (fun x => (alternative.rnDeriv reference x).toReal) reference :=
    Measure.integrable_toReal_rnDeriv
  have hbound : ∀ᵐ x ∂reference, 1 - (alternative.rnDeriv reference x).toReal ≤ ∑ i, u x i ^ 2 := by
    filter_upwards [hu, hfactor] with x hx hf
    rw [hf]
    linarith only [masked_likelihood_lower (u x) hx]
  calc
    _ = ∫ x in s, 1 - (alternative.rnDeriv reference x).toReal ∂reference := by
      rw [integral_sub (integrable_const (1 : ℝ)) hdensity.restrict,
        Measure.setIntegral_toReal_rnDeriv hac s]
      simp only [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x in s, ∑ i, u x i ^ 2 ∂reference :=
      integral_mono_ae ((integrable_const (1 : ℝ)).sub hdensity.restrict)
        hmoment.restrict (ae_restrict_of_ae hbound)
    _ ≤ _ := by
      have hsubset : ∫ x in s, ∑ i, u x i ^ 2 ∂reference ≤
          ∫ x in Set.univ, ∑ i, u x i ^ 2 ∂reference :=
        setIntegral_mono_set hmoment.restrict
        (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg (u x i))
        (Set.subset_univ s).eventuallySubset
      simpa only [setIntegral_univ] using hsubset

/-- A finite hard family with bounded mean squared tilt forces the same
sample-count inequality for arbitrary measurable decision events. -/
public theorem measurable_masked_sample_count {X J : Type} [MeasurableSpace X]
    [Fintype J] [Nonempty J] {t : ℕ} (reference : Measure X) [IsProbabilityMeasure reference]
    (alternative : J → Measure X) [∀ j, IsProbabilityMeasure (alternative j)]
    (hac : ∀ j, alternative j ≪ reference) (u : J → X → Fin t → ℝ)
    (hu : ∀ j, ∀ᵐ x ∂reference, ∀ i, u j x i ∈ Set.Icc (-1 : ℝ) 1)
    (hint : ∀ j, Integrable (fun x => ∑ i, u j x i ^ 2) reference)
    (hfactor : ∀ j, ∀ᵐ x ∂reference, ((alternative j).rnDeriv reference x).toReal =
      ((∏ i, (1 + u j x i)) + ∏ i, (1 - u j x i)) / 2)
    (κ δ : ℝ)
    (hmoment : ∀ᵐ x ∂reference, ∀ i, (∑ j, u j x i ^ 2) ≤ κ * Fintype.card J)
    (event : J → Set X)
    (hdecision : ∀ j, 1 - 2 * δ ≤ reference.real (event j) - (alternative j).real (event j)) :
    1 - 2 * δ ≤ (t : ℝ) * κ := by
  have hcard : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hintegrable : Integrable (fun x => ∑ j, ∑ i, u j x i ^ 2) reference :=
    integrable_finsetSum _ fun j _ => hint j
  apply le_of_mul_le_mul_right _ hcard
  calc
    (1 - 2 * δ) * Fintype.card J = ∑ _ : J, (1 - 2 * δ) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ ∑ j, ∫ x, ∑ i, u j x i ^ 2 ∂reference :=
      Finset.sum_le_sum fun j _ => (hdecision j).trans
        (measurable_masked_decision_deficit_le reference (alternative j) (hac j) (u j)
          (hu j) (hint j) (hfactor j) (event j))
    _ = ∫ x, ∑ j, ∑ i, u j x i ^ 2 ∂reference :=
      (integral_finsetSum _ fun j _ => hint j).symm
    _ ≤ ∫ _ : X, (t : ℝ) * κ * Fintype.card J ∂reference := by
      refine integral_mono_ae hintegrable (integrable_const _) ?_
      filter_upwards [hmoment] with x hx
      rw [Finset.sum_comm]
      calc
        _ ≤ ∑ _ : Fin t, κ * Fintype.card J := Finset.sum_le_sum fun i _ => hx i
        _ = _ := by simp [nsmul_eq_mul, mul_assoc]
    _ = _ := by simp

end QuantumMachineLearning.Papers.InformationBounds21
