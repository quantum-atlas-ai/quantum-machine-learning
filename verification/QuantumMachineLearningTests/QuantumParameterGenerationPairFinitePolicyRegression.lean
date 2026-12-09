import QuantumMachineLearning.QuantumParameterGeneration.PairFinitePolicy

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.QuantumParameterGeneration
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

-- Actual public ordering is look-major, then candidate-position-major.
example (k : Fin 2) :
    pairPolicyCellEquiv 2 (finProdFinEquiv ((0 : Fin 16), k)) = (none,k) :=
  pairPolicyCellEquiv_zero 2 k

example :
    pairLookSampleSize (pairPolicyCellEquiv 2 (finProdFinEquiv ((0 : Fin 15).succ, 0))).1 = 32 := by
  rw [pairPolicyCellEquiv_succ]
  rfl

example : pairFirstHit (fun i : Fin 4 => i.val = 2 ∨ i.val = 3) = some 2 := by
  apply (pairFirstHit_eq_some _ _).mpr
  constructor
  · norm_num
  · intro j hj
    change j.val < 2 at hj
    omega

example : pairFirstHit (fun _ : Fin 4 => False) = none := by
  simp [pairFirstHit]

-- This conclusion is at N_t itself, not merely at N_cap.
example {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (f : (t : Option (Fin 15)) → (Fin (pairLookSampleSize t) → X) →
      Fin m → Fin 3 → ι → ℝ)
    (η : ℝ) (t : Option (Fin 15)) (k : Fin m) (ω ω' : ℕ → X)
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairFinitePick e r f η ω = some (t,k) ↔ pairFinitePick e r f η ω' = some (t,k) :=
  pairFinitePick_prefix e r f η t k h

private abbrev Raw := PairParityRecord (Fin 1)
private def decodeRaw := pairParityRecordEquiv (Fin 1)
private def rawRecord (s t : Bool) : Raw :=
  decodeRaw.symm ((fun _ => (s,t)), ((fun _ => ((false,false),(false,false))), (false,false)))

private noncomputable def toyFits : PairPrefixFits Raw (Fin 1) 2 :=
  fun _ _ j k _ => if k.val = 0 then (if j.val = 0 then 0 else 1/8) else 0

private noncomputable def zeroRadius : Fin 15 → ℝ := fun _ => 0
private noncomputable def exactRadius (t : Fin 15) : ℝ :=
  Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin 1)) / pairPositiveSampleSize t)

private def balancedStream (z : ℕ) : Raw :=
  rawRecord (decide (2 ≤ z % 4)) (decide (z % 2 = 1))

example (v : Fin 0 → Raw) : toyFits none v 0 0 0 ≠ toyFits none v 1 0 0 := by
  norm_num [toyFits]

example : Fintype.card Raw = 256 := by norm_num [pairParityRecord_card]

private theorem zeroLook_positive (ω : ℕ → Raw) (r : Fin 15 → ℝ) (j : Fin 2) :
    0 < pairPrefixCombinedScore decodeRaw r toyFits ω none j := by
  have h := pairPhysicalBoxCertificate_combined
    (fun _ : Fin 1 => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
    (fun _ => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
    (fun _ => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
    (pairPrefixFit toyFits 0 ω none j) (pairPrefixFit toyFits 1 ω none j)
    (pairPrefixFit toyFits 2 ω none j)
    (fun _ => (1/2:ℝ)) (fun _ => (0:ℝ)) (fun _ => (0:ℝ))
    (by intro i; norm_num) (by intro i; norm_num) (by intro i; norm_num)
    (by intro i; norm_num [pairSpinAdmissible])
  change pairKernelContrast (fun _ => (1/2:ℝ)) (fun _ => 0) (fun _ => 0)
    (pairPrefixFit toyFits 0 ω none j) (pairPrefixFit toyFits 1 ω none j)
    (pairPrefixFit toyFits 2 ω none j) ≤
      pairPrefixCombinedScore decodeRaw r toyFits ω none j at h
  fin_cases j
  · change 0 < pairPrefixCombinedScore decodeRaw r toyFits ω none 0
    norm_num [pairKernelContrast, pairProductKernel, pairPrefixFit, toyFits] at h
    linarith
  · change 0 < pairPrefixCombinedScore decodeRaw r toyFits ω none 1
    norm_num [pairKernelContrast, pairProductKernel, pairPrefixFit, toyFits] at h
    linarith

private theorem mean32_zero (k : Fin 3) (i : Fin 1) :
    pairSampleMean (pairRecordObservations decodeRaw (fun z ω => ω z) k i)
      32 balancedStream = 0 := by
  fin_cases k <;>
    norm_num [pairSampleMean, Finset.sum_range_succ, pairRecordObservations,
      pairRecordMoment, balancedStream, rawRecord, Equiv.apply_symm_apply,
      pairSpinMoment, kernelSpin]

private theorem firstPositive_accepts :
    pairPrefixCombinedScore decodeRaw zeroRadius toyFits balancedStream (some 0) 0 ≤ 0^2 := by
  unfold pairPrefixCombinedScore pairCombinedBound
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_left _ _)
  norm_num [pairScheduledLower, pairScheduledUpper, pairPositiveSampleSize, mean32_zero,
    zeroRadius, pairSampleLowerGrid, pairSampleUpperGrid, pairBoxExpansionBound,
    pairExpansionBound, pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi,
    pairBoxD, pairPrefixFit, toyFits]

-- A genuinely early positive look on 32 balanced records, with two distinct fits.
-- Radius zero and eta zero test policy mechanics, not the statistical radius premise.
private theorem balanced_returns :
    pairFinitePick decodeRaw zeroRadius toyFits 0 balancedStream = some (some 0,0) := by
  rw [pairFinitePick_eq_some]
  have hc : (pairPolicyCellEquiv 2).symm (some 0,0) = (2 : Fin 32) := by
    apply (pairPolicyCellEquiv 2).injective
    rw [Equiv.apply_symm_apply]
    exact (pairPolicyCellEquiv_succ 2 (0 : Fin 15) (0 : Fin 2)).symm
  rw [hc]
  apply (pairFirstHit_eq_some _ _).mpr
  constructor
  · exact firstPositive_accepts
  · intro i hi
    have hv : i.val = 0 ∨ i.val = 1 := by change i.val < 2 at hi; omega
    rcases hv with h0 | h1
    · have he : i = (0 : Fin 32) := Fin.ext h0
      subst i
      rw [show pairPolicyCellEquiv 2 (0 : Fin 32) = (none,0) from
        pairPolicyCellEquiv_zero 2 (0 : Fin 2)]
      simpa using not_le_of_gt (zeroLook_positive balancedStream zeroRadius 0)
    · have he : i = (1 : Fin 32) := Fin.ext h1
      subst i
      rw [show pairPolicyCellEquiv 2 (1 : Fin 32) = (none,1) from
        pairPolicyCellEquiv_zero 2 (1 : Fin 2)]
      simpa using not_le_of_gt (zeroLook_positive balancedStream zeroRadius 1)

example :
    pairFinitePick decodeRaw zeroRadius toyFits 0 balancedStream = some (some 0,0) :=
  balanced_returns

private def changedFuture (z : ℕ) : Raw :=
  if z < 32 then balancedStream z else rawRecord true true

example : balancedStream 32 ≠ changedFuture 32 := by
  intro h
  have he := congrArg (fun x => ((decodeRaw x).1 0).1) h
  norm_num [changedFuture, balancedStream, rawRecord, Equiv.apply_symm_apply] at he

example :
    pairFinitePick decodeRaw zeroRadius toyFits 0 changedFuture = some (some 0,0) := by
  apply (pairFinitePick_prefix decodeRaw zeroRadius toyFits 0 (some 0) 0
    (ω := balancedStream) (ω' := changedFuture) ?_).mp balanced_returns
  intro z hz
  change z < 32 at hz
  simp [changedFuture, hz]

example :
    MeasurableSet {ω : ℕ → Raw |
      pairFinitePick decodeRaw zeroRadius toyFits 0 ω = some (some 0,0)} :=
  measurableSet_pairFinitePick_eq_some _ _ _ _ _ _

private noncomputable def sourceMoments : Fin 3 → Fin 1 → ℝ :=
  fun k _ => if k.val = 2 then 0 else 1/2
private theorem sourcePhysical (i : Fin 1) :
    pairSpinAdmissible (sourceMoments 0 i) (sourceMoments 1 i) (sourceMoments 2 i) := by
  norm_num [sourceMoments, pairSpinAdmissible]
private theorem sourceRange (k : Fin 3) (i : Fin 1) :
    sourceMoments k i ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
  fin_cases k <;> norm_num [sourceMoments]

-- Literal complete-record RMS, actual iid law, actual policy, and no haccept input.
example :
    (pairRecordIID decodeRaw sourceMoments sourcePhysical)
      {ω | ∃ t k, pairFinitePick decodeRaw exactRadius toyFits 1 ω = some (t,k) ∧
        (1:ℝ) < 256 * Real.sqrt ((∑ x : Raw,
          (pairParityProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) x -
            pairParityProbability (pairPrefixFit toyFits 0 ω t k)
              (pairPrefixFit toyFits 1 ω t k) (pairPrefixFit toyFits 2 ω t k) x)^2) / 256)} ≤
        (1/40:ℝ≥0∞) := by
  simpa only [pairAdaptiveBadReturn, pairNormalizedRMS, pairParityProbability, decodeRaw,
    pairParityRecordScale, pairParityRecord_card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^(6*1+2)=256 by norm_num] using
    measure_pairFiniteBadReturn_le decodeRaw sourceMoments sourcePhysical sourceRange
      exactRadius (fun _ => le_rfl) toyFits 1 (by norm_num)

example :
    MeasurableSet (pairAdaptiveBadReturn decodeRaw (sourceMoments 0) (sourceMoments 1)
      (sourceMoments 2) (pairPrefixFit toyFits 0) (pairPrefixFit toyFits 1)
      (pairPrefixFit toyFits 2) (pairFinitePick decodeRaw exactRadius toyFits 1) 1) :=
  measurableSet_pairFiniteBadReturn _ _ _ _ _ _ _

-- The statistical consumer also really returns, for every complete record stream.
example (ω : ℕ → Raw) :
    pairFinitePick decodeRaw exactRadius toyFits 1 ω = some (none,0) := by
  rw [pairFinitePick_eq_some]
  have hc : (pairPolicyCellEquiv 2).symm (none,0) = (0 : Fin 32) := by
    apply (pairPolicyCellEquiv 2).injective
    rw [Equiv.apply_symm_apply]
    exact (pairPolicyCellEquiv_zero 2 (0 : Fin 2)).symm
  rw [hc]
  apply (pairFirstHit_eq_some _ _).mpr
  constructor
  · rw [show pairPolicyCellEquiv 2 (0 : Fin 32) = (none,0) from
      pairPolicyCellEquiv_zero 2 (0 : Fin 2)]
    unfold pairPrefixCombinedScore pairCombinedBound
    apply le_trans (min_le_right _ _)
    apply le_trans (min_le_left _ _)
    norm_num [pairScheduledLower, pairScheduledUpper, pairBoxExpansionBound,
      pairExpansionBound, pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi,
      pairBoxD, pairPrefixFit, toyFits]
  · intro i hi
    exact (not_lt_of_ge (Fin.zero_le i) hi).elim

private noncomputable def wideRadius : Fin 15 → ℝ := fun _ => 2
private noncomputable def distantFits : PairPrefixFits Raw (Fin 1) 2 :=
  fun _ _ j k _ => if k.val = 0 then (if j.val = 0 then 1 else -1) else 0
private def onesStream : ℕ → Raw := fun _ => rawRecord false false

private theorem ones_mean (k : Fin 3) (i : Fin 1) (t : Fin 15) :
    pairSampleMean (pairRecordObservations decodeRaw (fun z ω => ω z) k i)
      (pairPositiveSampleSize t) onesStream = 1 := by
  have hconst (z : ℕ) :
      pairRecordObservations decodeRaw (fun z ω => ω z) k i z onesStream = 1 := by
    fin_cases k <;> norm_num [pairRecordObservations, pairRecordMoment, onesStream,
      rawRecord, Equiv.apply_symm_apply, pairSpinMoment, kernelSpin]
  have hn : (pairPositiveSampleSize t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (pairPositiveSampleSize_pos t))
  simp [pairSampleMean, hconst, hn]

private theorem ones_lower (k : Fin 3) (t : Option (Fin 15)) :
    pairScheduledLower (pairRecordObservations decodeRaw (fun z ω => ω z) k)
      wideRadius onesStream t = fun _ => -(1/2:ℝ) := by
  funext i
  cases t with
  | none => rfl
  | some t => norm_num [pairScheduledLower, ones_mean, wideRadius, pairSampleLowerGrid]

private theorem ones_upper (k : Fin 3) (t : Option (Fin 15)) :
    pairScheduledUpper (pairRecordObservations decodeRaw (fun z ω => ω z) k)
      wideRadius onesStream t = fun _ => (1/2:ℝ) := by
  funext i
  cases t with
  | none => rfl
  | some t => norm_num [pairScheduledUpper, ones_mean, wideRadius, pairSampleUpperGrid]

private theorem distant_score (t : Option (Fin 15)) (j : Fin 2) :
    1 ≤ pairPrefixCombinedScore decodeRaw wideRadius distantFits onesStream t j := by
  have h := pairPhysicalBoxCertificate_combined
    (fun _ : Fin 1 => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
    (fun _ => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
    (fun _ => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
    (pairPrefixFit distantFits 0 onesStream t j) (pairPrefixFit distantFits 1 onesStream t j)
    (pairPrefixFit distantFits 2 onesStream t j)
    (fun _ => (0:ℝ)) (fun _ => (0:ℝ)) (fun _ => (0:ℝ))
    (by intro i; norm_num) (by intro i; norm_num) (by intro i; norm_num)
    (by intro i; norm_num [pairSpinAdmissible])
  unfold pairPrefixCombinedScore
  rw [ones_lower, ones_upper, ones_lower, ones_upper, ones_lower, ones_upper]
  fin_cases j <;>
    norm_num [pairKernelContrast, pairProductKernel, pairPrefixFit, distantFits] at h ⊢ <;>
    exact h

-- Two different legal out-of-source-range fits and a nonempty source block;
-- every one of the sixteen looks fails eta=0, so this is actual policy abstention.
example : pairFinitePick decodeRaw wideRadius distantFits 0 onesStream = none := by
  apply (pairFinitePick_eq_none _ _ _ _ _).mpr
  intro t k
  have h := distant_score t k
  norm_num
  linarith

example (v : Fin 0 → Raw) :
    pairSpinAdmissible (distantFits none v 0 0 0)
      (distantFits none v 0 1 0) (distantFits none v 0 2 0) ∧
    pairSpinAdmissible (distantFits none v 1 0 0)
      (distantFits none v 1 1 0) (distantFits none v 1 2 0) := by
  norm_num [distantFits, pairSpinAdmissible]

#print axioms pairFinitePick_accepts
#print axioms pairFinitePick_first
#print axioms pairFinitePick_eq_none
#print axioms pairFinitePick_prefix
#print axioms measurableSet_pairFinitePick_eq_some
#print axioms measurableSet_pairFiniteBadReturn
#print axioms measure_pairFiniteBadReturn_le

end Qatlib.QuantumParameterGeneration
