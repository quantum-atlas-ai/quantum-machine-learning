module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MeasureAffine
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The affine witness under independent fair labels

Both the expected complexity and the lower-tail event are evaluated on the
original input measure. The sample space may be uncountable.

-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Each fixed score has population affine risk one half, now under the actual product
of an arbitrary measured input law and an independent fair label. -/
public theorem measurable_affine_risk {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    (∫ z, affineLoss (f z.1) z.2 ∂μ.prod (uniformOn (Set.univ : Set Bool))) = 1/2 := by
  classical
  let ν := uniformOn (Set.univ : Set Bool)
  have flip (b : Bool) : ν.real {b} = 1/2 := by
    rw [measureReal_def,show ν {b} = _ from uniformOn_univ]
    norm_num
  have meas : Measurable (fun z : X × Bool => affineLoss (f z.1) z.2) :=
    ((((measurable_of_countable fairSign).comp measurable_snd).mul
      ((hf.comp measurable_fst).const_add 2)).const_sub 3).div_const 6
  have bound (z : X × Bool) : |affineLoss (f z.1) z.2| ≤ 1 := by
    have hz := abs_le.mp (hb z.1)
    rcases z with ⟨x,b⟩
    cases b <;> simp only [affineLoss,fairSign,ite_true,Bool.false_eq_true,ite_false,one_mul,neg_mul] <;>
      apply abs_le.mpr <;> constructor <;> dsimp at * <;> linarith
  have inner (x : X) : (∫ y, affineLoss (f x) y ∂ν) = 1/2 := by
    rw [integral_fintype Integrable.of_finite,Fintype.sum_bool]
    simp only [flip,smul_eq_mul]
    linarith [fair_risk (f x)]
  rw [integral_prod _ (real_integrable_bounded (μ.prod ν) _ meas 1 bound)]
  simp only [inner,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

/-- For every finite nonempty shared class and every input distribution, adding
independent fair labels attains the predicted worst risk gap at fixed confidence. -/
public theorem measurable_affine_lower {X S : Type} [MeasurableSpace X] [Fintype S] [Nonempty S]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : S → X → ℝ) (hf : ∀ s, Measurable (f s))
    (fb : ∀ s x, |f s x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    let law := Measure.pi (fun _ : Fin n => μ)
    let B := ∫ xs, empiricalSignedComplexity (Set.range f) xs ∂law
    let labelled := Measure.pi (fun _ : Fin n => μ.prod (uniformOn (Set.univ : Set Bool)))
    (1:ℝ)/24 ≤ labelled.real {s | (B+1/Real.sqrt n)/120 ≤ affineWorst f s} := by
  classical
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let law := Measure.pi (fun _ : Fin n => μ)
  let B := ∫ xs, empiricalSignedComplexity (Set.range f) xs ∂law
  let ν := uniformOn (Set.univ : Set Bool)
  let labelled := Measure.pi (fun _ : Fin n => μ.prod ν)
  apply closed_tail_of_slack labelled (affineWorst f) (affineWorst_measurable f hf n)
  intro eps he
  obtain ⟨m,key,repr,hk,close⟩ := finite_observation_quantizer f hf 1 zero_le_one fb eps he
  let A := S → Fin (m+1)
  let F := fun s (a : A) => f s (repr a)
  let p := binnedLaw μ key hk
  let B' := recordMean p (fun xs : Fin n → A => empiricalSignedComplexity (Set.range F) xs)
  have cf (s x) : |f s x-F s (key x)| ≤ eps := (close x s).le
  have cb : |B-B'| ≤ eps := by
    unfold B B'
    rw [← binned_record_expect μ key hk]
    apply integral_close
    · exact real_integrable_bounded law _ (width_measurable f hf n) 1 (width_bounded f 1 fb hn)
    · exact real_integrable_bounded law _
        ((measurable_of_countable (fun zs : Fin n → A => empiricalSignedComplexity (Set.range F) zs)).comp
          (Measurable.of_eval (fun i => hk.comp (measurable_pi_apply i))))
        1 (fun xs => width_bounded F 1 (fun s a => fb s (repr a)) hn _)
    · exact fun xs => width_perturbation hn f F xs (fun i => key (xs i)) eps (fun s i => cf s (xs i))
  let E := fun zs : Fin n → A × Bool => (B'+1/Real.sqrt n)/120 ≤ affineWorst F zs
  let jointkey := Prod.map key (id : Bool → Bool)
  have hj : Measurable jointkey := hk.prodMap measurable_id
  have finitelower := affine_population_lower p F (fun s a => fb s (repr a)) hn
  have eq := binned_record_event (μ.prod ν) jointkey hj E
  rw [show binnedLaw (μ.prod ν) jointkey hj = fairLabelLaw p from binned_fair_labels μ key hk] at eq
  refine finitelower.trans (eq.ge.trans (measureReal_mono ?_))
  intro xs hx
  change (B'+1/Real.sqrt n)/120 ≤ affineWorst F (fun i => jointkey (xs i)) at hx
  change (B+1/Real.sqrt n)/120-eps ≤ affineWorst f xs
  have cy := affineWorst_close hn f F xs (fun i => jointkey (xs i)) (fun _ => rfl) eps
    (fun s i => cf s (xs i).1)
  linarith [(abs_le.mp cb).2]

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
