import QuantumMachineLearning.QuantumParameterGeneration.PairRecordSampling
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal NNReal
open MeasureTheory ProbabilityTheory

-- The literal observable is the product of two decoded signs, not two separate records.
example {ι X Y : Type*} (e : X ≃ (ι → Bool × Bool) × Y) (i : ι) (x : X) :
    pairRecordMoment e 2 i x =
      kernelSpin (((e x).1 i).1) * kernelSpin (((e x).1 i).2) := by
  simp [pairRecordMoment, pairSpinMoment]

-- Original-record weighted correlation has its declared moment, including nuisance.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) (i : ι) :
    (∑ x, pairRecordProb e (θ 0) (θ 1) (θ 2) x *
      (kernelSpin (((e x).1 i).1) * kernelSpin (((e x).1 i).2))) = θ 2 i := by
  simpa [pairRecordMoment, pairSpinMoment] using pairRecordProb_moment e θ hp 2 i

-- The measure is normalized by construction, with no assumed expectation input.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) :
    pairRecordMeasure e θ hp Set.univ = 1 :=
  measure_univ

-- The iid law is on a stream of complete original records.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i)) :
    iIndepFun (fun (j : ℕ) (ω : ℕ → X) => ω j)
      (Measure.infinitePi (fun _ : ℕ => (pairRecordPMF e θ hp).toMeasure)) :=
  pairRecordIID_independent e θ hp

-- The complete sixteen-look probability type has no tail, expectation or independence premise.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, -(1 / 2 : ℝ) ≤ θ k i ∧ θ k i ≤ 1 / 2)
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (80 * 3 * (Fintype.card ι : ℝ) * 15) /
      (2 ^ (t.val + 5) : ℕ)) ≤ r t) :
    (pairRecordIID e θ hp) {ω | ¬ ∀ t i,
      (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 0) r ω t i ≤ θ 0 i ∧
       θ 0 i ≤ pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 0) r ω t i) ∧
      (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 1) r ω t i ≤ θ 1 i ∧
       θ 1 i ≤ pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 1) r ω t i) ∧
      (pairScheduledLower (pairRecordObservations e (fun j ω => ω j) 2) r ω t i ≤ θ 2 i ∧
       θ 2 i ≤ pairScheduledUpper (pairRecordObservations e (fun j ω => ω j) 2) r ω t i)} ≤
        (1 / 40 : ℝ≥0∞) :=
  measure_pairRecordIIDBox_failure_le e θ hp hθ r hr

-- Literal RMS on the original X appears in the return guarantee.
example {κ ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, -(1 / 2 : ℝ) ≤ θ k i ∧ θ k i ≤ 1 / 2)
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (80 * 3 * (Fintype.card ι : ℝ) * 15) /
      (2 ^ (t.val + 5) : ℕ)) ≤ r t)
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
    (pairRecordIID e θ hp) {ω | ∃ t k, pick ω = some (t, k) ∧
      η < ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) *
        Real.sqrt ((∑ x, (pairRecordProb e (θ 0) (θ 1) (θ 2) x -
          pairRecordProb e (u ω t k) (v ω t k) (w ω t k) x) ^ 2) /
          (Fintype.card X : ℝ))} ≤ (1 / 40 : ℝ≥0∞) :=
  measure_pairRecordIIDBadReturn_le_box e θ hp hθ r hr u v w pick η hη haccept

private abbrev BoundaryRecord := (Fin 1 → Bool × Bool) × Bool
private def boundaryDecode : BoundaryRecord ≃ (Fin 1 → Bool × Bool) × Bool := Equiv.refl _
private noncomputable def boundaryMoments (k : Fin 3) (_i : Fin 1) : ℝ :=
  if k.val = 2 then 0 else 1 / 2

private theorem boundaryPhysical :
    ∀ i, pairSpinAdmissible (boundaryMoments 0 i) (boundaryMoments 1 i)
      (boundaryMoments 2 i) := by
  intro i
  norm_num [pairSpinAdmissible, boundaryMoments]

private theorem boundaryRange :
    ∀ k i, boundaryMoments k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  intro k i
  fin_cases k <;> norm_num [boundaryMoments]

private noncomputable def boundaryRadius (t : Fin 15) : ℝ :=
  Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin 1)) / pairPositiveSampleSize t)

-- A nonempty nuisance alphabet is retained: four pair states times two nuisance states.
example : Fintype.card BoundaryRecord = 8 := by decide

-- A legal zero-mass boundary is represented by the PMF, without deleting its record.
example :
    pairRecordPMF boundaryDecode boundaryMoments boundaryPhysical
      ((fun _ => (true, true)), false) = 0 := by
  norm_num [pairRecordPMF_apply, pairRecordProb, pairProductWeight, pairSpinWeight,
    pairRecordScale, kernelSpin, boundaryDecode, boundaryMoments, ENNReal.ofReal_div_of_pos]

-- The positive pair atom has mass 1/2, split over both retained nuisance values.
example :
    pairRecordPMF boundaryDecode boundaryMoments boundaryPhysical
      ((fun _ => (false, false)), false) = 1 / 4 := by
  norm_num [pairRecordPMF_apply, pairRecordProb, pairProductWeight, pairSpinWeight,
    pairRecordScale, kernelSpin, boundaryDecode, boundaryMoments, ENNReal.ofReal_div_of_pos]

example (s : Fin 1 → Bool × Bool) :
    pairRecordPMF boundaryDecode boundaryMoments boundaryPhysical (s, false) =
      pairRecordPMF boundaryDecode boundaryMoments boundaryPhysical (s, true) := rfl

example :
    (∫ x, kernelSpin ((x.1 0).1)
      ∂pairRecordMeasure boundaryDecode boundaryMoments boundaryPhysical) = (1 / 2 : ℝ) := by
  simpa [pairRecordMoment, pairSpinMoment, boundaryDecode, boundaryMoments] using
    integral_pairRecordMoment boundaryDecode boundaryMoments boundaryPhysical 0 0

example :
    (∫ x, kernelSpin ((x.1 0).2)
      ∂pairRecordMeasure boundaryDecode boundaryMoments boundaryPhysical) = (1 / 2 : ℝ) := by
  simpa [pairRecordMoment, pairSpinMoment, boundaryDecode, boundaryMoments] using
    integral_pairRecordMoment boundaryDecode boundaryMoments boundaryPhysical 1 0

-- Within-record dependence is real: E[st] differs from E[s]E[t].
example :
    (∫ x, pairRecordMoment boundaryDecode 2 0 x
      ∂pairRecordMeasure boundaryDecode boundaryMoments boundaryPhysical) -
    (∫ x, pairRecordMoment boundaryDecode 0 0 x
      ∂pairRecordMeasure boundaryDecode boundaryMoments boundaryPhysical) *
    (∫ x, pairRecordMoment boundaryDecode 1 0 x
      ∂pairRecordMeasure boundaryDecode boundaryMoments boundaryPhysical) = -(1 / 4 : ℝ) := by
  rw [integral_pairRecordMoment, integral_pairRecordMoment, integral_pairRecordMoment]
  norm_num [boundaryMoments]

-- The empty block case still leaves a nontrivial full-record nuisance law.
example (x : (Fin 0 → Bool × Bool) × Bool) :
    pairRecordPMF (Equiv.refl _) (fun _ _ => (0 : ℝ))
      (fun i => Fin.elim0 i) x = 1 / 2 := by
  norm_num [pairRecordPMF_apply, pairRecordProb, pairProductWeight, pairRecordScale,
    ENNReal.ofReal_div_of_pos]

-- This tail consumes the constructed iid record law, not an assumed expectation.
example (r : ℝ) (hr : 0 ≤ r) :
    (pairRecordIID boundaryDecode boundaryMoments boundaryPhysical)
      {ω | r < |(∑ j ∈ Finset.range 32, kernelSpin (((ω j).1 0).1)) / 32 -
        (1 / 2 : ℝ)|} ≤ ENNReal.ofReal (2 * Real.exp (-(32 : ℝ) * r ^ 2 / 2)) := by
  simpa [pairSampleMean, pairRecordObservations, pairRecordMoment, pairSpinMoment,
    boundaryDecode, boundaryMoments] using
    measure_pairRecordMoment_tail
      (pairRecordIID boundaryDecode boundaryMoments boundaryPhysical)
      boundaryDecode boundaryMoments boundaryPhysical (fun j ω => ω j)
      (pairRecordIID_independent boundaryDecode boundaryMoments boundaryPhysical)
      (pairRecordIID_eval_law boundaryDecode boundaryMoments boundaryPhysical)
      0 0 32 (by decide) r hr

-- A concrete non-abstaining learner on a nonuniform source: at N=0 the zero fit
-- has certificate 3/4 <= 1. The tested tolerance is 1, not the experimental tolerance.
example :
    (pairRecordIID boundaryDecode boundaryMoments boundaryPhysical)
      (pairAdaptiveBadReturn (τ := Option (Fin 15)) (κ := Unit) boundaryDecode
        (boundaryMoments 0) (boundaryMoments 1) (boundaryMoments 2)
        (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
        (fun _ => some (none, ())) 1) ≤ (1 / 40 : ℝ≥0∞) := by
  apply measure_pairRecordIIDBadReturn_le_box boundaryDecode boundaryMoments
    boundaryPhysical boundaryRange boundaryRadius (fun _ => le_rfl)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
    (fun _ => some (none, ())) 1 (by norm_num)
  intro ω t k hpick
  have ht : t = none := (congrArg Prod.fst (Option.some.inj hpick)).symm
  subst t
  norm_num [pairScheduledLower, pairScheduledUpper, pairBoxExpansionBound,
    pairExpansionBound, pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD]

#print axioms pairRecordProb_moment
#print axioms pairRecordPMF
#print axioms integral_pairRecordMoment
#print axioms integral_pairRecordMoment_of_law
#print axioms pairRecordIID_independent
#print axioms measure_pairRecordMoment_tail
#print axioms measure_pairRecordIIDBox_failure_le
#print axioms measure_pairRecordIIDBadReturn_le_box

end Qatlib.QuantumParameterGeneration
