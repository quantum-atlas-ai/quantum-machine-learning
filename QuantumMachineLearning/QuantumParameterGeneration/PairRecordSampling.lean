module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSamplingConfidence
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Complete-record laws and their actual pair moments

The probability mass function is constructed from the existing original-record
law. Its three signed observables have the supplied pair moments as expectations.
An infinite product then supplies a genuine mathematical iid record experiment.
Neither this construction nor its concentration theorem certifies a seeded
pseudorandom program or constructs the supplied original-record equivalence.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-- The three signed observations of one informative pair. -/
def pairSpinMoment (k : Fin 3) (s : Bool × Bool) : ℝ :=
  if k = 0 then kernelSpin s.1 else
  if k = 1 then kernelSpin s.2 else kernelSpin s.1 * kernelSpin s.2

/-- The observable reads the decoded pair while retaining the full record domain. -/
def pairRecordMoment {ι X Y : Type*} (e : X ≃ (ι → Bool × Bool) × Y)
    (k : Fin 3) (i : ι) (x : X) : ℝ :=
  pairSpinMoment k ((e x).1 i)

theorem pairSpinMoment_mem (k : Fin 3) (s : Bool × Bool) :
    pairSpinMoment k s ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases s with ⟨s, t⟩
  fin_cases k <;> cases s <;> cases t <;>
    norm_num [pairSpinMoment, kernelSpin]

theorem pairSpinMoment_sq (k : Fin 3) (s : Bool × Bool) :
    pairSpinMoment k s ^ 2 = 1 := by
  rcases s with ⟨s, t⟩
  fin_cases k <;> cases s <;> cases t <;>
    norm_num [pairSpinMoment, kernelSpin]

theorem pairRecordMoment_mem {ι X Y : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (k : Fin 3) (i : ι) (x : X) :
    pairRecordMoment e k i x ∈ Set.Icc (-1 : ℝ) 1 :=
  pairSpinMoment_mem k ((e x).1 i)

theorem measurable_pairRecordMoment {ι X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ (ι → Bool × Bool) × Y) (k : Fin 3) (i : ι) :
    Measurable (pairRecordMoment e k i) :=
  measurable_of_countable _

private theorem product_basis {ι : Type*} [Fintype ι]
    (k : Fin 3) (i : ι) (s : ι → Bool × Bool) :
    pairProductWeight
      (fun j => if j = i ∧ k = 0 then 1 else 0)
      (fun j => if j = i ∧ k = 1 then 1 else 0)
      (fun j => if j = i ∧ k = 2 then 1 else 0) s =
      1 + pairSpinMoment k (s i) := by
  classical
  unfold pairProductWeight
  rw [Finset.prod_eq_single i]
  · fin_cases k <;> simp [pairSpinWeight, pairSpinMoment]
  · intro j _ hji
    simp [hji, pairSpinWeight]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private theorem kernel_basis {ι : Type*} [Fintype ι]
    (θ : Fin 3 → ι → ℝ) (k : Fin 3) (i : ι) :
    pairProductKernel (θ 0) (θ 1) (θ 2)
      (fun j => if j = i ∧ k = 0 then 1 else 0)
      (fun j => if j = i ∧ k = 1 then 1 else 0)
      (fun j => if j = i ∧ k = 2 then 1 else 0) =
      1 + θ k i := by
  classical
  unfold pairProductKernel
  rw [Finset.prod_eq_single i]
  · fin_cases k <;> simp
  · intro j _ hji
    simp [hji]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- Original-record averaging of a second product density is exactly the pair kernel. -/
theorem pairRecordProb_weighted_product {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) :
    (∑ x, pairRecordProb e a b c x * pairProductWeight u v w (e x).1) =
      pairProductKernel a b c u v w := by
  have hsum :
      (∑ x : X, pairProductWeight a b c (e x).1 * pairProductWeight u v w (e x).1) =
      (Fintype.card Y : ℝ) *
        ∑ s : ι → Bool × Bool, pairProductWeight a b c s * pairProductWeight u v w s := by
    rw [e.sum_comp (fun z : (ι → Bool × Bool) × Y =>
      pairProductWeight a b c z.1 * pairProductWeight u v w z.1),
      Fintype.sum_prod_type, Finset.mul_sum]
    simp
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (4 : ℝ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    _ = (∑ x : X, pairProductWeight a b c (e x).1 *
        pairProductWeight u v w (e x).1) / pairRecordScale ι Y := by
      simp only [pairRecordProb, div_mul_eq_mul_div, Finset.sum_div]
    _ = (∑ s : ι → Bool × Bool, pairProductWeight a b c s *
        pairProductWeight u v w s) / (4 : ℝ) ^ Fintype.card ι := by
      rw [hsum]
      unfold pairRecordScale
      field_simp
    _ = _ := pairProductWeight_inner a b c u v w

/-- The three complete-record signed-count expectations are the true pair moments. -/
theorem pairRecordProb_moment {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (k : Fin 3) (i : ι) :
    (∑ x, pairRecordProb e (θ 0) (θ 1) (θ 2) x * pairRecordMoment e k i x) =
      θ k i := by
  classical
  have h := pairRecordProb_weighted_product e (θ 0) (θ 1) (θ 2)
    (fun j => if j = i ∧ k = 0 then 1 else 0)
    (fun j => if j = i ∧ k = 1 then 1 else 0)
    (fun j => if j = i ∧ k = 2 then 1 else 0)
  simp_rw [product_basis, mul_add, mul_one] at h
  rw [Finset.sum_add_distrib, (pairRecordProb_is_law e (θ 0) (θ 1) (θ 2) hθ).2,
    kernel_basis θ k i] at h
  unfold pairRecordMoment
  linarith

/-- A genuine finite PMF on all original records, including zero-mass records. -/
noncomputable def pairRecordPMF {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (pairRecordProb e (θ 0) (θ 1) (θ 2) x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ => (pairRecordProb_is_law e (θ 0) (θ 1) (θ 2) hθ).1 x)]
    rw [(pairRecordProb_is_law e (θ 0) (θ 1) (θ 2) hθ).2]
    simp)

theorem pairRecordPMF_apply {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) (x : X) :
    pairRecordPMF e θ hθ x = ENNReal.ofReal (pairRecordProb e (θ 0) (θ 1) (θ 2) x) := rfl

/-- The full-record probability measure, not the smaller informative-spin marginal. -/
noncomputable def pairRecordMeasure {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) : Measure X :=
  (pairRecordPMF e θ hθ).toMeasure

instance pairRecordMeasure_isProbability {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) :
    IsProbabilityMeasure (pairRecordMeasure e θ hθ) := by
  unfold pairRecordMeasure
  infer_instance

theorem integral_pairRecordMoment {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (k : Fin 3) (i : ι) :
    (∫ x, pairRecordMoment e k i x ∂pairRecordMeasure e θ hθ) = θ k i := by
  rw [pairRecordMeasure, PMF.integral_eq_sum]
  simp only [pairRecordPMF_apply, smul_eq_mul]
  have hn := (pairRecordProb_is_law e (θ 0) (θ 1) (θ 2) hθ).1
  simp_rw [ENNReal.toReal_ofReal (hn _)]
  exact pairRecordProb_moment e θ hθ k i

/-- A record stream with the actual full-record marginal has the proved moment expectation. -/
theorem integral_pairRecordMoment_of_law {Ω ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y)
    (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (record : Ω → X) (hlaw : MeasurePreserving record μ (pairRecordMeasure e θ hθ))
    (k : Fin 3) (i : ι) :
    (∫ ω, pairRecordMoment e k i (record ω) ∂μ) = θ k i := by
  rw [← integral_map hlaw.measurable.aemeasurable
    (measurable_pairRecordMoment e k i).aestronglyMeasurable, hlaw.map_eq]
  exact integral_pairRecordMoment e θ hθ k i

/-- Real iid complete records on the countable product probability space. -/
noncomputable def pairRecordIID {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) : Measure (ℕ → X) :=
  Measure.infinitePi (fun _ : ℕ => pairRecordMeasure e θ hθ)

instance pairRecordIID_isProbability {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) :
    IsProbabilityMeasure (pairRecordIID e θ hθ) := by
  unfold pairRecordIID
  infer_instance

theorem pairRecordIID_eval_law {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) (j : ℕ) :
    MeasurePreserving (fun ω : ℕ → X => ω j)
      (pairRecordIID e θ hθ) (pairRecordMeasure e θ hθ) :=
  measurePreserving_eval_infinitePi (fun _ : ℕ => pairRecordMeasure e θ hθ) j

theorem pairRecordIID_independent {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y] [MeasurableSpace X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) :
    iIndepFun (fun j (ω : ℕ → X) => ω j) (pairRecordIID e θ hθ) :=
  iIndepFun_infinitePi (X := fun (_ : ℕ) (x : X) => x) (fun _ => measurable_id)


/-- Actual signed observations of every complete record, indexed as in the sampling API. -/
def pairRecordObservations {Ω ι X Y : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (records : ℕ → Ω → X) :
    Fin 3 → ι → ℕ → Ω → ℝ :=
  fun k i j ω => pairRecordMoment e k i (records j ω)

/-- Concentration from the full-record marginal law; moment expectations are derived. -/
theorem measure_pairRecordMoment_tail {Ω ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hθ : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (records : ℕ → Ω → X) (hindep : iIndepFun records μ)
    (hlaw : ∀ j, MeasurePreserving (records j) μ (pairRecordMeasure e θ hθ))
    (k : Fin 3) (i : ι) (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    μ {ω | r < |pairSampleMean (pairRecordObservations e records k i) n ω - θ k i|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * r ^ 2 / 2)) := by
  exact pairSampleMean_tail_of_records μ records hindep
    (fun j => (hlaw j).measurable.aemeasurable)
    (pairRecordMoment e k i) (measurable_pairRecordMoment e k i)
    (pairRecordMoment_mem e k i) (θ k i)
    (fun j => integral_pairRecordMoment_of_law μ e θ hθ (records j) (hlaw j) k i)
    n hn r hr

/-- Common sixteen-look coverage from complete-record laws, without assumed moment means. -/
theorem measure_pairRecordBox_failure_le {Ω ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (records : ℕ → Ω → X) (hindep : iIndepFun records μ)
    (hlaw : ∀ j, MeasurePreserving (records j) μ (pairRecordMeasure e θ hphysical))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t) :
    μ (pairBoxGood (θ 0) (θ 1) (θ 2)
      (pairScheduledLower (pairRecordObservations e records 0) r)
      (pairScheduledUpper (pairRecordObservations e records 0) r)
      (pairScheduledLower (pairRecordObservations e records 1) r)
      (pairScheduledUpper (pairRecordObservations e records 1) r)
      (pairScheduledLower (pairRecordObservations e records 2) r)
      (pairScheduledUpper (pairRecordObservations e records 2) r))ᶜ ≤
      (1 / 40 : ℝ≥0∞) := by
  apply measure_pairScheduledBox_failure_le μ (pairRecordObservations e records) θ r
  · intro k i
    exact pairMomentObservation_independent μ records hindep
      (pairRecordMoment e k i) (measurable_pairRecordMoment e k i)
  · intro k i j
    exact (measurable_pairRecordMoment e k i).comp_aemeasurable
      (hlaw j).measurable.aemeasurable
  · intro k i j
    exact ae_of_all μ (fun ω => pairRecordMoment_mem e k i (records j ω))
  · intro k i j
    exact integral_pairRecordMoment_of_law μ e θ hphysical (records j) (hlaw j) k i
  · exact hθ
  · exact hr

/-- The concrete ideal iid record construction supplies every sampling premise. -/
theorem measure_pairRecordIIDBox_failure_le {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t) :
    (pairRecordIID e θ hphysical)
      (pairBoxGood (θ 0) (θ 1) (θ 2)
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 0) r)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 0) r)
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 1) r)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 1) r)
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 2) r)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 2) r))ᶜ ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairRecordBox_failure_le (pairRecordIID e θ hphysical) e θ hphysical
    (fun j ω => ω j) (pairRecordIID_independent e θ hphysical)
    (pairRecordIID_eval_law e θ hphysical) hθ r hr

/-- Actual original-record RMS at a data-dependent return under the constructed iid law. -/
theorem measure_pairRecordIIDBadReturn_le_box {κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (u v w : (ℕ → X) → Option (Fin 15) → κ → ι → ℝ)
    (pick : (ℕ → X) → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 0) r ω t)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 0) r ω t)
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 1) r ω t)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 1) r ω t)
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 2) r ω t)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2) :
    (pairRecordIID e θ hphysical)
      (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w pick η) ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_box (pairRecordIID e θ hphysical) e
    (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 0) r)
    (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 0) r)
    (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 1) r)
    (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 1) r)
    (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 2) r)
    (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 2) r)
    u v w pick η (1 / 40) hη haccept
    (measure_pairRecordIIDBox_failure_le e θ hphysical hθ r hr)

end Qatlib.QuantumParameterGeneration
