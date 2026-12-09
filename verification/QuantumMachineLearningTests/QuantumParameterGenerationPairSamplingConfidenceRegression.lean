import QuantumMachineLearning.QuantumParameterGeneration.PairSamplingConfidence
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal NNReal
open MeasureTheory ProbabilityTheory

-- The tail concerns the arithmetic mean of the actual bounded observations.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → ℝ) (θ : ℝ) (hindep : iIndepFun Z μ)
    (hm : ∀ j, AEMeasurable (Z j) μ)
    (hb : ∀ j, ∀ᵐ ω ∂μ, -1 ≤ Z j ω ∧ Z j ω ≤ 1)
    (he : ∀ j, ∫ ω, Z j ω ∂μ = θ)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    μ {ω | r < |(∑ j ∈ Finset.range n, Z j ω) / n - θ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * r ^ 2 / 2)) :=
  pairSampleMean_tail μ Z θ hindep hm hb he n hn r hr

-- A +/-1-valued coordinate may share each whole record with other coordinates.
example {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (records : ℕ → Ω → R)
    (hi : iIndepFun records μ) (hm : ∀ j, AEMeasurable (records j) μ)
    (f : R → ℝ) (hf : Measurable f) (hspin : ∀ x, f x = -1 ∨ f x = 1)
    (θ : ℝ) (he : ∀ j, ∫ ω, f (records j ω) ∂μ = θ)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    μ {ω | r < |(∑ j ∈ Finset.range n, f (records j ω)) / n - θ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * r ^ 2 / 2)) := by
  apply pairSampleMean_tail_of_records μ records hi hm f hf _ θ he n hn r hr
  intro x
  rcases hspin x with h | h <;> simp [h]

-- Actual extreme positive looks and the additional deterministic zero look.
example : pairLookSampleSize none = 0 ∧ pairLookSampleSize (some 0) = 32 ∧
    pairLookSampleSize (some 14) = 524288 ∧ Fintype.card (Option (Fin 15)) = 16 := by
  norm_num [pairLookSampleSize, pairPositiveSampleSize]

example : pairScheduleBudget (Fin 10) none = 0 ∧
    pairScheduleBudget (Fin 10) (some 0) = (1 / 18000 : ℝ≥0∞) ∧
    pairSamplingLogArgument (Fin 10) = 36000 := by
  refine ⟨rfl, ?_, ?_⟩
  · change pairCoordinateBudget (Fin 15) (Fin 10) (1 / 40) = _
    rw [← pairSamplingBudget_eq]
    norm_num [pairSamplingLogArgument, ENNReal.ofReal_div_of_pos]
  · norm_num [pairSamplingLogArgument]

-- The empty block type never cancels a zero denominator.
example :
    (∑ t : Option (Fin 15), ∑ _i : Fin 0,
      (pairScheduleBudget (Fin 0) t + pairScheduleBudget (Fin 0) t +
        pairScheduleBudget (Fin 0) t)) = 0 := by simp

example (ι : Type*) [Fintype ι] :
    (∑ t : Option (Fin 15), ∑ _i : ι,
      (pairScheduleBudget ι t + pairScheduleBudget ι t + pairScheduleBudget ι t)) ≤
      (1 / 40 : ℝ≥0∞) :=
  pairScheduleBudget_sum_le ι

-- The desired budget follows from an outward radius, not an assumed tail inequality.
example (n : ℕ) (hn : 0 < n) (r : ℝ)
    (hr : Real.sqrt (2 * Real.log 36000 / n) ≤ r) :
    2 * Real.exp (-(n : ℝ) * r ^ 2 / 2) ≤ 1 / 18000 := by
  convert pairHoeffdingRadius_bound n hn 36000 r (by norm_num) hr using 1
  norm_num

-- Both closed truth boundaries survive clipping and outward endpoint rounding.
example (m r : ℝ) (h : |m - (1 / 2 : ℝ)| ≤ r) :
    (⌊(65536 : ℝ) * max (-(1 / 2 : ℝ)) (m - r)⌋ : ℝ) / 65536 ≤ 1 / 2 ∧
    (1 / 2 : ℝ) ≤ (⌈(65536 : ℝ) * min (1 / 2 : ℝ) (m + r)⌉ : ℝ) / 65536 :=
  pairSampleGrid_covers m r (1 / 2) (by norm_num) h

example (m r : ℝ) (h : |m - (-(1 / 2 : ℝ))| ≤ r) :
    pairSampleLowerGrid m r ≤ -(1 / 2 : ℝ) ∧
    -(1 / 2 : ℝ) ≤ pairSampleUpperGrid m r :=
  pairSampleGrid_covers m r (-(1 / 2)) (by norm_num) h

-- N=0 coverage is deterministic and imposes no independence or sample conditions.
example {Ω ι : Type*} (Z : ι → ℕ → Ω → ℝ) (r : Fin 15 → ℝ)
    (θ : ι → ℝ) (hθ : ∀ i, -(1 / 2 : ℝ) ≤ θ i ∧ θ i ≤ 1 / 2) (i : ι) :
    pairMomentFailure θ (pairScheduledLower Z r) (pairScheduledUpper Z r) none i = ∅ := by
  ext ω
  simp only [pairMomentFailure, pairScheduledLower, pairScheduledUpper,
    Set.mem_ofPred_eq, Set.mem_empty_iff_false]
  exact iff_false_intro (fun h => h (hθ i))

-- The entire common-box probability is derived, with no coordinate failure premise.
example {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hi : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, -1 ≤ Z k i j ω ∧ Z k i j ω ≤ 1)
    (he : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, -(1 / 2 : ℝ) ≤ θ k i ∧ θ k i ≤ 1 / 2)
    (hr : ∀ t, Real.sqrt (2 * Real.log (80 * 3 * (Fintype.card ι : ℝ) * 15) /
      (2 ^ (t.val + 5) : ℕ)) ≤ r t) :
    μ {ω | ¬ ∀ t i,
      (pairScheduledLower (Z 0) r ω t i ≤ θ 0 i ∧
        θ 0 i ≤ pairScheduledUpper (Z 0) r ω t i) ∧
      (pairScheduledLower (Z 1) r ω t i ≤ θ 1 i ∧
        θ 1 i ≤ pairScheduledUpper (Z 1) r ω t i) ∧
      (pairScheduledLower (Z 2) r ω t i ≤ θ 2 i ∧
        θ 2 i ≤ pairScheduledUpper (Z 2) r ω t i)} ≤ (1 / 40 : ℝ≥0∞) :=
  measure_pairScheduledBox_failure_le μ Z θ r hi hm hb he hθ hr

-- Literal original-record RMS, arbitrary adaptive candidate, and the actual sample schedule.
example {Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hi : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, -1 ≤ Z k i j ω ∧ Z k i j ω ≤ 1)
    (he : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, -(1 / 2 : ℝ) ≤ θ k i ∧ θ k i ≤ 1 / 2)
    (hr : ∀ t, Real.sqrt (2 * Real.log (80 * 3 * (Fintype.card ι : ℝ) * 15) /
      (2 ^ (t.val + 5) : ℕ)) ≤ r t)
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (q : Ω → Option (Fin 15) → κ → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (hcert : ∀ ω t k, pick ω = some (t, k) → ∀ aa bb cc : ι → ℝ,
      (∀ i, pairScheduledLower (Z 0) r ω t i ≤ aa i ∧
        aa i ≤ pairScheduledUpper (Z 0) r ω t i) →
      (∀ i, pairScheduledLower (Z 1) r ω t i ≤ bb i ∧
        bb i ≤ pairScheduledUpper (Z 1) r ω t i) →
      (∀ i, pairScheduledLower (Z 2) r ω t i ≤ cc i ∧
        cc i ≤ pairScheduledUpper (Z 2) r ω t i) →
      pairKernelContrast aa bb cc (u ω t k) (v ω t k) (w ω t k) ≤ q ω t k)
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2) :
    μ {ω | ∃ t k, pick ω = some (t, k) ∧
      η < ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) *
        Real.sqrt ((∑ x, (pairRecordProb e (θ 0) (θ 1) (θ 2) x -
          pairRecordProb e (u ω t k) (v ω t k) (w ω t k) x) ^ 2) /
          (Fintype.card X : ℝ))} ≤ (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_sampling μ e Z θ r hi hm hb he hθ hr
    u v w q pick η hη hcert haccept

-- Non-abstaining data-dependent selection with a nonempty block and two different fits.
-- Both choices certify at the zero look at tolerance 1; the true three moments are 1/4.
example {Ω X Y : Type*} [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (Fin 1 → Bool × Bool) × Y)
    (Z : Fin 3 → Fin 1 → ℕ → Ω → ℝ) (r : Fin 15 → ℝ) (choice : Ω → Bool)
    (hi : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, -1 ≤ Z k i j ω ∧ Z k i j ω ≤ 1)
    (he : ∀ k i j, ∫ ω, Z k i j ω ∂μ = (1 / 4 : ℝ))
    (hr : ∀ t, Real.sqrt (2 * Real.log (80 * 3 * 1 * 15) /
      (2 ^ (t.val + 5) : ℕ)) ≤ r t) :
    μ (pairAdaptiveBadReturn (τ := Option (Fin 15)) e
      (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ => 1 / 4)
      (fun _ _ k _ => if k then 1 / 8 else 0)
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun ω => some (none, choice ω)) 1) ≤ (1 / 40 : ℝ≥0∞) := by
  apply measure_pairAdaptiveBadReturn_le_sampling_box μ e Z (fun _ _ => 1 / 4) r
    hi hm hb he (by intro k i; norm_num)
    (by simpa [pairSamplingLogArgument, pairPositiveSampleSize] using hr)
    (fun _ _ k _ => if k then 1 / 8 else 0)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun ω => some (none, choice ω)) 1 (by norm_num)
  intro ω t k hpick
  have ht : t = none := (congrArg Prod.fst (Option.some.inj hpick)).symm
  subst t
  cases k <;>
    norm_num [pairScheduledLower, pairScheduledUpper, pairBoxExpansionBound,
      pairExpansionBound, pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD]

-- The policy union has no finite-family factor; its bound is an outer-measure statement.
example {P Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hi : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, -1 ≤ Z k i j ω ∧ Z k i j ω ≤ 1)
    (he : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, -(1 / 2 : ℝ) ≤ θ k i ∧ θ k i ≤ 1 / 2)
    (hr : ∀ t, Real.sqrt (2 * Real.log (80 * 3 * (Fintype.card ι : ℝ) * 15) /
      (2 ^ (t.val + 5) : ℕ)) ≤ r t)
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (q : Ω → Option (Fin 15) → κ → ℝ)
    (pick : P → Ω → Option (Option (Fin 15) × κ)) (η : P → ℝ) (hη : ∀ p, 0 ≤ η p)
    (hcert : ∀ p ω t k, pick p ω = some (t, k) →
      pairUniformBoxCertificate
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ p ω t k, pick p ω = some (t, k) → q ω t k ≤ (η p) ^ 2) :
    μ (⋃ p, {ω | ∃ t k, pick p ω = some (t, k) ∧
      η p < pairNormalizedRMS e (θ 0) (θ 1) (θ 2)
        (u ω t k) (v ω t k) (w ω t k)}) ≤ (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_family_le_sampling μ e Z θ r hi hm hb he hθ hr
    u v w q pick η hη hcert haccept

#print axioms pairCenteredObservation_subgaussian
#print axioms pairSampleMean_tail
#print axioms pairHoeffdingRadius_bound
#print axioms measure_pairSampleGrid_failure_le
#print axioms measure_pairScheduledBox_failure_le
#print axioms pairSampleMean_tail_of_records
#print axioms measure_pairAdaptiveBadReturn_le_sampling_box
#print axioms measure_pairAdaptiveBadReturn_family_le_sampling

end Qatlib.QuantumParameterGeneration
