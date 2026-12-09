module

public import QuantumMachineLearning.QuantumParameterGeneration.PairPhysicalConfidence
public import QuantumMachineLearning.QuantumParameterGeneration.PairGramCertificate
public import QuantumMachineLearning.QuantumParameterGeneration.PairRecordSampling
public import QuantumMachineLearning.QuantumParameterGeneration.PairParityDecoder

/-!
# Constructed record sampling with the combined physical certificate

This module composes the actual finite record law, its mathematical iid product,
the proved Gram formula and the physical supremum certificate. The final type
uses a concrete parity decoder and every original record bit.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

noncomputable def pairCombinedBound {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) : ℝ :=
  min (pairBoxGramBound la ra lb rb lc rc u v w)
    (min (pairBoxExpansionBound la ra lb rb lc rc u v w)
      (pairPhysicalExpansionBound la ra lb rb lc rc u v w))

theorem pairPhysicalBoxCertificate_combined {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) :
    pairPhysicalBoxCertificate la ra lb rb lc rc u v w
      (pairCombinedBound la ra lb rb lc rc u v w) :=
  pairPhysicalBoxCertificate_safeMin la ra lb rb lc rc u v w _
    (pairUniformBoxCertificate_gram la ra lb rb lc rc u v w)

/-- Sampling and uniform-bound premises are derived from the stated source model. -/
theorem measure_pairRecordIIDBadReturn_le_combined {κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (u v w : (ℕ → X) → Option (Fin 15) → κ → ι → ℝ)
    (pick : (ℕ → X) → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t,k) →
      pairCombinedBound
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 0) r ω t)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 0) r ω t)
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 1) r ω t)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 1) r ω t)
        (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 2) r ω t)
        (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) ≤ η^2) :
    (pairRecordIID e θ hphysical)
      (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w pick η) ≤ (1/40:ℝ≥0∞) := by
  apply measure_pairAdaptiveBadReturn_le_physical (pairRecordIID e θ hphysical) e
    (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 0) r)
    (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 0) r)
    (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 1) r)
    (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 1) r)
    (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 2) r)
    (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 2) r)
    u v w (fun ω t k => pairCombinedBound
      (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 0) r ω t)
      (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 0) r ω t)
      (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 1) r ω t)
      (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 1) r ω t)
      (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 2) r ω t)
      (pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 2) r ω t)
      (u ω t k) (v ω t k) (w ω t k))
    pick η (1/40) hη hphysical
  · intro ω t k _
    exact pairPhysicalBoxCertificate_combined _ _ _ _ _ _ _ _ _
  · exact haccept
  · exact measure_pairRecordIIDBox_failure_le e θ hphysical hθ r hr

/-- Literal original-record RMS for the concrete parity layout and its constructed iid law. -/
theorem measure_pairParityIIDBadReturn_le_combined {κ ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (θ : Fin 3 → ι → ℝ)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (u v w : (ℕ → PairParityRecord ι) → Option (Fin 15) → κ → ι → ℝ)
    (pick : (ℕ → PairParityRecord ι) → Option (Option (Fin 15) × κ))
    (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t,k) →
      pairCombinedBound
        (pairScheduledLower (pairRecordObservations (pairParityRecordEquiv ι) (fun j ω => ω j) 0) r ω t)
        (pairScheduledUpper (pairRecordObservations (pairParityRecordEquiv ι) (fun j ω => ω j) 0) r ω t)
        (pairScheduledLower (pairRecordObservations (pairParityRecordEquiv ι) (fun j ω => ω j) 1) r ω t)
        (pairScheduledUpper (pairRecordObservations (pairParityRecordEquiv ι) (fun j ω => ω j) 1) r ω t)
        (pairScheduledLower (pairRecordObservations (pairParityRecordEquiv ι) (fun j ω => ω j) 2) r ω t)
        (pairScheduledUpper (pairRecordObservations (pairParityRecordEquiv ι) (fun j ω => ω j) 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) ≤ η^2) :
    (pairRecordIID (pairParityRecordEquiv ι) θ hphysical)
      {ω | ∃ t k, pick ω = some (t,k) ∧
        η < (2:ℝ)^(6*Fintype.card ι+2) *
          Real.sqrt ((∑ x : PairParityRecord ι,
            (pairParityProbability (θ 0) (θ 1) (θ 2) x -
              pairParityProbability (u ω t k) (v ω t k) (w ω t k) x)^2) /
            (2:ℝ)^(6*Fintype.card ι+2))} ≤ (1/40:ℝ≥0∞) := by
  have h := measure_pairRecordIIDBadReturn_le_combined (pairParityRecordEquiv ι)
    θ hphysical hθ r hr u v w pick η hη haccept
  simpa only [pairAdaptiveBadReturn, pairNormalizedRMS, pairParityProbability,
    pairParityRecordScale, pairParityRecord_card, Nat.cast_pow, Nat.cast_ofNat] using h

end Qatlib.QuantumParameterGeneration
