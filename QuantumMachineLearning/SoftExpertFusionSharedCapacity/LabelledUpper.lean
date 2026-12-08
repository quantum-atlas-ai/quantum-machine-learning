module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MeasurePopulation

/-!
# Signed complexity uses the observed feature marginal

For any joint law of features and labels, the score uses the features
alone. A label-dependent loss can be selected by fitting on the observed
record. The mean width in the upper tail uses the feature marginal of
that same joint law.

-/

open MeasureTheory
open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Forgetting labels in a product record sends the iid joint law to the iid
feature marginal. The width and its population expectation retain that law. -/
public theorem marginal_width {X Y S : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype S] [Nonempty S] (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    (f : S → X → ℝ) (hf : ∀ s, Measurable (f s)) {n : ℕ} (hn : 0 < n) :
    (∫ zs, empiricalSignedComplexity (Set.range fun s (z : X × Y) => f s z.1) zs
      ∂Measure.pi (fun _ : Fin n => μ)) =
    ∫ xs, empiricalSignedComplexity (Set.range f) xs ∂Measure.pi (fun _ : Fin n => μ.map Prod.fst) := by
  let ν := μ.map Prod.fst
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hp : MeasurePreserving Prod.fst μ ν := ⟨measurable_fst,rfl⟩
  have H := measurePreserving_pi (fun _ : Fin n => μ) (fun _ : Fin n => ν) (fun _ => hp)
  have eq (zs : Fin n → X × Y) : empiricalSignedComplexity (Set.range fun s (z : X × Y) => f s z.1) zs =
      empiricalSignedComplexity (Set.range f) (fun i => (zs i).1) := by
    have h := width_perturbation hn (fun s (z : X × Y) => f s z.1) f zs (fun i => (zs i).1) 0
      (fun _ _ => by simp)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  simp_rw [eq]
  change _ = ∫ xs, empiricalSignedComplexity (Set.range f) xs ∂Measure.pi (fun _ : Fin n => ν)
  rw [← H.map_eq]
  exact (integral_map_of_stronglyMeasurable H.measurable (width_measurable f hf n).stronglyMeasurable).symm

/-- Label-dependent bounded losses for a feature-only model have the same Rademacher
upper bound under an arbitrary joint law, with the actual input marginal in its width. -/
public theorem labelled_population_upper {X Y S : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype S] [Nonempty S] (μ : Measure (X × Y)) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (f : S → X → ℝ) (hf : ∀ s, Measurable (f s))
    (fb : ∀ s x, |f s x| ≤ 1) (loss : X × Y → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ s, Measurable (fun z : X × Y => loss z (f s z.1)))
    (hl : ∀ s (z : X × Y), loss z (f s z.1) ∈ Set.Icc 0 1)
    (lip : ∀ z u v, |loss z u-loss z v| ≤ L*|u-v|) (t : ℝ) (ht : 0 < t) :
    let B := ∫ xs, empiricalSignedComplexity (Set.range f) xs
      ∂Measure.pi (fun _ : Fin n => μ.map Prod.fst)
    (Measure.pi (fun _ : Fin n => μ)).real {zs | ∃ s, 2*L*B+t <
      (∫ z, loss z (f s z.1) ∂μ) - FinDist.avg (fun z => loss z (f s z.1)) zs} ≤
      Real.exp (-2*(n:ℝ)*t^2) := by
  have proved := measurable_population_upper μ hn (fun s (z : X × Y) => f s z.1)
    (fun s => (hf s).comp measurable_fst) (fun s z => fb s z.1)
    loss L hL hg hl lip t ht
  dsimp only at proved ⊢
  rw [marginal_width μ f hf hn] at proved
  exact proved

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
