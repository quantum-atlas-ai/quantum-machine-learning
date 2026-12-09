module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationRounding
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# Rounding with a continuous hidden input law

The output is a finite law on sign records, although the input means
are obtained from an arbitrary probability measure.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (forrK)
open MeasureTheory

noncomputable section
@[expose] public section

variable {X : Type} [MeasurableSpace X] {N k : ℕ}

private theorem round_prob_integrable (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → Fin k → Fin N → ℝ) (hw : ∀ x j i, |w x j i| ≤ 1)
    (hm : ∀ j i, Measurable (fun x => w x j i)) (z : Fin k → Fin N → Bool) :
    Integrable (fun x => (forrelationRound (w x) (hw x)).prob z) μ := by
  have hz : Measurable (fun x => (forrelationRound (w x) (hw x)).prob z) := by
    change Measurable (fun x => ∏ j, ∏ i, (forrelationRoundSign (w x j i) (hw x j i)).prob (z j i))
    apply Finset.measurable_prod
    intro j _
    apply Finset.measurable_prod
    intro i _
    cases hb : z j i with
    | false =>
      change Measurable (fun x => (1 - w x j i) / 2)
      exact (measurable_const.sub (hm j i)).div_const (2 : ℝ)
    | true =>
      change Measurable (fun x => (1 + w x j i) / 2)
      exact (measurable_const.add (hm j i)).div_const (2 : ℝ)
  refine Integrable.of_bound hz.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  let p := forrelationRound (w x) (hw x)
  rw [Real.norm_of_nonneg (p.nonneg z)]
  exact (Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ z)).trans_eq p.sum_one

/-- The marginal distribution of signs obtained by rounding means
sampled under a measurable hidden probability law. -/
def forrelationMeasureRound (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → Fin k → Fin N → ℝ) (hw : ∀ x j i, |w x j i| ≤ 1)
    (hm : ∀ j i, Measurable (fun x => w x j i)) : FinDist (Fin k → Fin N → Bool) where
  prob z := ∫ x, (forrelationRound (w x) (hw x)).prob z ∂μ
  nonneg z := integral_nonneg fun x => (forrelationRound (w x) (hw x)).nonneg z
  sum_one := by
    rw [← integral_finsetSum _ (fun z _ => round_prob_integrable μ w hw hm z)]
    simp only [FinDist.sum_one, integral_const, probReal_univ, one_smul]

/-- Averaging a score over the marginal is the integrated conditional
expectation of that score under independent sign rounding. -/
theorem forrelation_measure_round_expect_apply (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → Fin k → Fin N → ℝ) (hw : ∀ x j i, |w x j i| ≤ 1)
    (hm : ∀ j i, Measurable (fun x => w x j i)) (f : (Fin k → Fin N → Bool) → ℝ) :
    (forrelationMeasureRound μ w hw hm).expect f =
      ∫ x, (forrelationRound (w x) (hw x)).expect f ∂μ := by
  unfold FinDist.expect
  change (∑ z, (∫ x, (forrelationRound (w x) (hw x)).prob z ∂μ) * f z) = _
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun z _ => (round_prob_integrable μ w hw hm z).mul_const (f z))]

/-- The Forrelation expectation after rounding is the integrated
multilinear Forrelation of the hidden means. -/
theorem forrelation_measure_round_expect (μ : Measure X) [IsProbabilityMeasure μ]
    (H : Matrix (Fin N) (Fin N) ℝ) (w : X → Fin k → Fin N → ℝ)
    (hw : ∀ x j i, |w x j i| ≤ 1) (hm : ∀ j i, Measurable (fun x => w x j i)) :
    (forrelationMeasureRound μ w hw hm).expect (forrK k H) =
      ∫ x, realForrelation H (w x) ∂μ := by
  rw [forrelation_measure_round_expect_apply]
  apply integral_congr_ae
  exact ae_of_all _ fun x => forrelation_round_expect H (w x) (hw x)

end
end
end QuantumMachineLearning.Papers.MassiveData26
