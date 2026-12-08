module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MeasurePopulation
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Attainment on the original measurable input law

The lower witness adds independent fair labels to that same population.
Finite approximants preserve the labels coordinate by coordinate. Taking
closed superlevel limits preserves possible atoms at the cutoff.

-/

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Classical Topology
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Binning the features preserves every label and its independence from the inputs. -/
public theorem binned_fair_labels {X A : Type} [MeasurableSpace X] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (μ : Measure X) [IsProbabilityMeasure μ]
    (key : X → A) (hk : Measurable key) :
    binnedLaw (μ.prod (uniformOn (Set.univ : Set Bool))) (Prod.map key id) (hk.prodMap measurable_id) =
      fairLabelLaw (binnedLaw μ key hk) := by
  classical
  let ν := uniformOn (Set.univ : Set Bool)
  have flip (b : Bool) : ν.real {b} = 1/2 := by
    rw [measureReal_def,show ν {b} = _ from uniformOn_univ]
    norm_num
  have probs (z : A × Bool) :
      (binnedLaw (μ.prod ν) (Prod.map key id) (hk.prodMap measurable_id)).prob z =
        (fairLabelLaw (binnedLaw μ key hk)).prob z := by
    rcases z with ⟨a,b⟩
    change ((μ.prod ν).map (Prod.map key id)).real {(a,b)} = (μ.map key).real {a}/2
    rw [← Measure.map_prod_map μ ν hk measurable_id,Measure.map_id,← Set.singleton_prod_singleton,
      measureReal_prod_prod,flip]
    ring
  generalize h₁ : binnedLaw (μ.prod (uniformOn (Set.univ : Set Bool))) (Prod.map key id)
    (hk.prodMap measurable_id) = p
  generalize h₂ : fairLabelLaw (binnedLaw μ key hk) = q
  have eqp : p.prob = q.prob := by rw [← h₁,← h₂]; exact funext probs
  cases p
  cases q
  congr

/-- The true worst affine gap is a measurable random variable on the labelled iid sample. -/
public theorem affineWorst_measurable {X S : Type} [MeasurableSpace X] [Fintype S]
    (f : S → X → ℝ) (hf : ∀ s, Measurable (f s)) (n : ℕ) :
    Measurable (affineWorst (n:=n) f) := by
  unfold affineWorst
  apply Measurable.iSup
  intro s
  apply Measurable.const_sub
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  unfold affineLoss
  apply Measurable.div_const
  apply Measurable.const_sub
  apply Measurable.mul
  · exact (measurable_of_countable fairSign).comp (measurable_snd.comp (measurable_pi_apply i))
  · exact ((hf s).comp (measurable_fst.comp (measurable_pi_apply i))).const_add _

/-- Scores that approximate one another on a record retain their worst fair-label
affine gaps to within eps/6 using exactly the same observed label word. -/
public theorem affineWorst_close {X Y S : Type} [Fintype S] [Nonempty S] {n : ℕ}
    (hn : 0 < n) (f : S → X → ℝ) (g : S → Y → ℝ) (xs : Fin n → X × Bool)
    (ys : Fin n → Y × Bool) (labels : ∀ i, (xs i).2 = (ys i).2)
    (eps : ℝ) (h : ∀ s i, |f s (xs i).1-g s (ys i).1| ≤ eps) :
    affineWorst g ys ≤ affineWorst f xs + eps/6 := by
  classical
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨s,rfl⟩
  have hl (i) : |affineLoss (f s (xs i).1) (xs i).2-affineLoss (g s (ys i).1) (ys i).2| ≤ eps/6 := by
    rw [labels i,affineLoss,affineLoss,← sub_div,abs_div]
    have eq : (3 - fairSign (ys i).2 * (2 + f s (xs i).1)) -
        (3 - fairSign (ys i).2 * (2 + g s (ys i).1)) =
        -(fairSign (ys i).2) * (f s (xs i).1 - g s (ys i).1) := by ring
    rw [eq,abs_mul,abs_neg]
    have hs : |fairSign (ys i).2| = 1 := by cases (ys i).2 <;> norm_num [fairSign]
    simpa only [hs,one_mul,show |(6:ℝ)| = 6 by norm_num] using div_le_div_of_nonneg_right (h s i) (by norm_num : (0:ℝ) ≤ 6)
  have avg := record_avg_close hn (fun z : X × Bool => affineLoss (f s z.1) z.2)
    (fun z : Y × Bool => affineLoss (g s z.1) z.2) xs ys (eps/6) hl
  have low : 1/2 - FinDist.avg (fun z : X × Bool => affineLoss (f s z.1) z.2) xs ≤
      affineWorst f xs := le_csSup (Set.finite_range _).bddAbove ⟨s,rfl⟩
  change 1/2 - FinDist.avg (fun z : Y × Bool => affineLoss (g s z.1) z.2) ys ≤ _
  linarith [(abs_le.mp avg).2]

/-- Positive slack can be removed from a lower bound on a closed superlevel event,
including when a positive mass lies exactly at the limiting threshold. -/
public theorem closed_tail_of_slack {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : Ω → ℝ) (hg : Measurable g) (a c : ℝ)
    (h : ∀ eps : ℝ, 0 < eps → c ≤ μ.real {z | a-eps ≤ g z}) : c ≤ μ.real {z | a ≤ g z} := by
  let E (n : ℕ) := {z | a-1/((n:ℝ)+1) ≤ g z}
  have mon : Antitone E := by
    intro i j hij z hz
    have h' : 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
    change a-1/((i:ℝ)+1) ≤ g z
    change a-1/((j:ℝ)+1) ≤ g z at hz
    linarith
  have eint : (⋂ n, E n) = {z | a ≤ g z} := by
    ext z
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,E]
    constructor
    · intro hz
      by_contra! bad
      obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr bad)
      linarith [hz j]
    · intro hz n
      linarith [show 0 ≤ 1/((n:ℝ)+1) by positivity]
  have lim := tendsto_measure_iInter_atTop (μ:=μ) (s:=E)
    (fun _ => (measurableSet_le measurable_const hg).nullMeasurableSet)
    mon ⟨0,measure_ne_top _ _⟩
  rw [eint] at lim
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim)
    (fun j => h (1/((j:ℝ)+1)) (by positivity))

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
