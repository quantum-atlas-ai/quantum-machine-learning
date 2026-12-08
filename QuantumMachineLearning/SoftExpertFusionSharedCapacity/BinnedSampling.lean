module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCountMoments
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The finite pushforward of independent observations

For an arbitrary probability measure and a measurable finite-valued binning
map, the actual iid binned sample has exactly the finite product weights.
This transports both statistics and events using the same law.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Every finite measurable singleton space with a probability measure induces a normalized
real-valued finite probability table. -/
@[expose] public noncomputable def atomLaw {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (ν : Measure A) [IsProbabilityMeasure ν] : FinDist A where
  prob a := ν.real {a}
  nonneg _ := measureReal_nonneg
  sum_one := by rw [sum_measureReal_singleton]; simp

/-- The finite distribution is formed from the masses of actual observed bins. -/
@[expose] public noncomputable def binnedLaw {X A : Type} [MeasurableSpace X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure X)
    [IsProbabilityMeasure μ] (key : X → A) (hk : Measurable key) : FinDist A := by
  letI := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  exact atomLaw (μ.map key)

/-- One observable on the finite population has the same expectation as its original pullback. -/
public theorem binned_expect {X A : Type} [MeasurableSpace X] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure X) [IsProbabilityMeasure μ]
    (key : X → A) (hk : Measurable key) (g : A → ℝ) :
    (∫ x, g (key x) ∂μ) = (binnedLaw μ key hk).expect g := by
  have := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  rw [← integral_map_of_stronglyMeasurable hk (measurable_of_countable g).stronglyMeasurable,
    integral_fintype Integrable.of_finite]
  rfl

/-- The original iid record, evaluated through one measurable bin per input, has exactly
the finite expectation used by the statistical consumers. -/
public theorem binned_record_expect {X A : Type} [MeasurableSpace X] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure X) [IsProbabilityMeasure μ]
    (key : X → A) (hk : Measurable key) {n : ℕ} (g : (Fin n → A) → ℝ) :
    (∫ xs : Fin n → X, g (fun i => key (xs i)) ∂(Measure.pi (fun _ : Fin n => μ))) =
      recordMean (binnedLaw μ key hk) g := by
  classical
  let ν := μ.map key
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hk.aemeasurable).mpr inferInstance
  have hp : MeasurePreserving key μ ν := ⟨hk,rfl⟩
  have h := measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν) (fun _ => hp)
  rw [← integral_map_of_stronglyMeasurable h.measurable (measurable_of_countable g).stronglyMeasurable,
    h.map_eq, integral_fintype Integrable.of_finite]
  unfold recordMean
  apply Finset.sum_congr rfl
  intro s _
  simp [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, FinDist.probOf,
    binnedLaw, atomLaw,ν,smul_eq_mul]

/-- Event probabilities also agree with the finite theorem, without requiring the event
to have a continuous boundary. -/
public theorem binned_record_event {X A : Type} [MeasurableSpace X] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure X) [IsProbabilityMeasure μ]
    (key : X → A) (hk : Measurable key) {n : ℕ} (P : (Fin n → A) → Prop) [DecidablePred P] :
    (Measure.pi (fun _ : Fin n => μ)).real {xs | P (fun i => key (xs i))} =
      (binnedLaw μ key hk).probEvent P := by
  classical
  have hset : MeasurableSet {xs : Fin n → X | P (fun i => key (xs i))} :=
    (Set.to_countable {v : Fin n → A | P v}).measurableSet.preimage
      (Measurable.of_eval fun i => hk.comp (measurable_pi_apply i))
  have h := binned_record_expect μ key hk (fun ys => if P ys then (1:ℝ) else 0)
  rw [← integral_indicator_one (μ:=Measure.pi (fun _ : Fin n => μ)) hset]
  convert h using 1
  · congr 1
    funext xs
    by_cases hp : P (fun i => key (xs i)) <;> simp [Set.indicator,hp]
  · simp [FinDist.probEvent, recordMean, mul_ite, Finset.sum_filter]

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
