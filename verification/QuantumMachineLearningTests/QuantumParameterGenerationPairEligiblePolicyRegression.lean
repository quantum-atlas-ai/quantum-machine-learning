import QuantumMachineLearning.QuantumParameterGeneration.PairEligiblePolicy
import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.QuantumParameterGeneration
open scoped ENNReal
open MeasureTheory ProbabilityTheory

private abbrev Word := PairIntegerRecord 1
local instance r23EligibleSpace (n : ℕ) : MeasurableSpace (BitVec n) := ⊤
local instance r23EligibleSingleton (n : ℕ) : MeasurableSingletonClass (BitVec n) := ⟨fun _ => trivial⟩
private def integerDecode := pairIntegerDecodeEquiv 1

private noncomputable def halfLower : Fin 3 → Fin 1 → ℝ := fun _ _ => -(1/2:ℝ)
private noncomputable def halfUpper : Fin 3 → Fin 1 → ℝ := fun _ _ => (1/2:ℝ)

private theorem half_bounds : pairEligibleBoxBounds halfLower halfUpper := by
  intro k i
  norm_num [halfLower, halfUpper]

private theorem half_physical : pairEligiblePhysical halfLower halfUpper := by
  intro i
  refine ⟨(0,0,0),?_⟩
  norm_num [pairPhysicalBox, halfLower, halfUpper, pairSpinAdmissible]

example :
    pairCheckedCombined halfLower halfUpper (fun _ _ => 0) =
      some (pairCombinedBound (fun _ : Fin 1 => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
        (fun _ => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
        (fun _ => -(1/2:ℝ)) (fun _ => (1/2:ℝ))
        (fun _ => 0) (fun _ => 0) (fun _ => 0)) :=
  (pairCheckedCombined_eq_some _ _ _ _).mpr ⟨half_bounds,half_physical,rfl⟩

-- Ordered endpoint bounds and physical feasibility are distinct guards.
example :
    pairCheckedCombined (fun (_ : Fin 3) (_ : Fin 1) => (1/2:ℝ))
      (fun _ _ => -(1/2:ℝ)) (fun _ _ => 0) = none :=
  pairCheckedCombined_none_of_inverted _ _ _ 0 0 (by norm_num)

private noncomputable def badPoint : Fin 3 → Fin 1 → ℝ :=
  fun k _ => if k.val = 2 then -(1/2:ℝ) else 1/2

private theorem badPoint_bounds : pairEligibleBoxBounds badPoint badPoint := by
  intro k i
  fin_cases k <;> norm_num [badPoint]

private theorem badPoint_empty :
    ¬(pairPhysicalBox (badPoint 0 0) (badPoint 0 0) (badPoint 1 0) (badPoint 1 0)
      (badPoint 2 0) (badPoint 2 0)).Nonempty := by
  rintro ⟨x,ha,hb,hc,hp⟩
  have hp4 := hp.2.2.2
  norm_num [badPoint] at ha hb hc
  linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

example : pairEligibleBoxBounds badPoint badPoint := badPoint_bounds

example : pairCheckedCombined badPoint badPoint (fun _ _ => 0) = none :=
  pairCheckedCombined_none_of_empty _ _ _ 0 badPoint_empty

-- A genuine raw inversion is hidden by outward grid rounding.
-- This is a low-level rational boundary test, not an asserted reachable stream.
example :
    pairUnroundedUpper ((1/2:ℝ)+1/131072) 0 <
      pairUnroundedLower ((1/2:ℝ)+1/131072) 0 ∧
    pairSampleLowerGrid ((1/2:ℝ)+1/131072) 0 = 1/2 ∧
    pairSampleUpperGrid ((1/2:ℝ)+1/131072) 0 = 1/2 := by
  norm_num [pairUnroundedLower, pairUnroundedUpper, pairSampleLowerGrid, pairSampleUpperGrid]

private def uniformRow : PairDyadicRow := ⟨1024,1024,1024,1024,by decide⟩
private def boundaryRow : PairDyadicRow := ⟨2048,1024,1024,0,by decide⟩

-- Position zero is absent; positions one and two are distinct legal rows.
private def candidates : PairOptionalPrefixRows Word (Fin 1) 3 :=
  fun _ _ j =>
    if j.val = 0 then none
    else if j.val = 1 then some (fun _ => uniformRow)
    else some (fun _ => boundaryRow)

example (v : Fin 0 → Word) : candidates none v 1 ≠ candidates none v 2 := by
  intro h
  have h0 := congrArg (fun q : Option (Fin 1 → PairDyadicRow) => q.map (fun f => (f 0).q0)) h
  norm_num [candidates, uniformRow, boundaryRow] at h0

example (r : Fin 15 → ℝ) (ω : ℕ → Word) (t : Option (Fin 15)) :
    pairEligibleCertificate integerDecode r candidates ω t 0 = none :=
  pairEligibleCertificate_none_of_missing _ _ _ _ _ _ rfl

private theorem zero_raw (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligibleRawValid integerDecode r ω none := by
  intro k i
  norm_num [pairEligibleRawLower, pairEligibleRawUpper]

private theorem zero_bounds (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligibleBoxBounds (pairEligibleGridLower integerDecode r ω none)
      (pairEligibleGridUpper integerDecode r ω none) := by
  intro k i
  norm_num [pairEligibleGridLower, pairEligibleGridUpper, pairScheduledLower, pairScheduledUpper]

private theorem zero_physical (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligiblePhysical (pairEligibleGridLower integerDecode r ω none)
      (pairEligibleGridUpper integerDecode r ω none) := by
  intro i
  refine ⟨(0,0,0),?_⟩
  norm_num [pairEligibleGridLower, pairEligibleGridUpper, pairScheduledLower, pairScheduledUpper,
    pairPhysicalBox, pairSpinAdmissible]

private theorem middle_fit (ω : ℕ → Word) (t : Option (Fin 15)) (k : Fin 3) :
    pairPrefixFit (pairEligibleFits candidates) k ω t 1 = fun _ => 0 := by
  funext i
  change pairDyadicMoment uniformRow k = 0
  fin_cases k <;> norm_num [pairDyadicMoment, uniformRow]

private theorem zero_score (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairPrefixCombinedScore integerDecode r (pairEligibleFits candidates) ω none 1 ≤ (1:ℝ)^2 := by
  unfold pairPrefixCombinedScore pairCombinedBound
  rw [middle_fit ω none 0,middle_fit ω none 1,middle_fit ω none 2]
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_left _ _)
  norm_num [pairScheduledLower, pairScheduledUpper, pairBoxExpansionBound, pairExpansionBound,
    pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD]

private theorem middle_eligible (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligibleAt integerDecode r candidates 1 ω none 1 := by
  refine ⟨_,(pairEligibleCertificate_eq_some _ _ _ _ _ _ _).mpr
    ⟨zero_raw r ω,?_,zero_bounds r ω,zero_physical r ω,rfl⟩,zero_score r ω⟩
  rfl

private theorem actual_return (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligiblePick integerDecode r candidates 1 ω = some (none,1) := by
  rw [pairEligiblePick_eq_some]
  have hc : (pairPolicyCellEquiv 3).symm (none,1) = (1 : Fin 48) := by
    apply (pairPolicyCellEquiv 3).injective
    rw [Equiv.apply_symm_apply]
    exact (pairPolicyCellEquiv_zero 3 (1 : Fin 3)).symm
  rw [hc]
  apply (pairFirstHit_eq_some _ _).mpr
  constructor
  · exact middle_eligible r ω
  · intro k hk
    have hk0 : k = (0 : Fin 48) := by
      apply Fin.ext
      change k.val = 0
      change k.val < 1 at hk
      omega
    subst k
    change ¬pairEligibleAt integerDecode r candidates 1 ω none 0
    rintro ⟨q,hq,_⟩
    rw [pairEligibleCertificate_none_of_missing integerDecode r candidates ω none 0 rfl] at hq
    cases hq

-- An absent first candidate does not abort the search.
example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligiblePick integerDecode r candidates 1 ω = some (none,1) :=
  actual_return r ω

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    ∃ q, pairEligibleRowsAt candidates ω none 1 = some q ∧
      (∀ i, pairDyadicDecode (pairDyadicEncode (q i)) = some (q i)) ∧
      (∀ z : BitVec 8, 0 ≤ pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) ∧
      (∑ z : BitVec 8, pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) = 1 :=
  pairEligiblePick_payload_law integerDecode r candidates 1 ω none 1 (actual_return r ω)

private def absent : PairOptionalPrefixRows Word (Fin 1) 2 := fun _ _ _ => none

example (r : Fin 15 → ℝ) (η : ℝ) (ω : ℕ → Word) :
    pairEligiblePick integerDecode r absent η ω = none := by
  apply (pairEligiblePick_eq_none _ _ _ _ _).mpr
  intro t j
  rintro ⟨q,hq,_⟩
  rw [pairEligibleCertificate_none_of_missing integerDecode r absent ω t j rfl] at hq
  cases hq

-- Availability itself can inspect a current complete-word prefix.
private def observedRows : PairOptionalPrefixRows Word (Fin 1) 1 :=
  fun t v _ =>
    match t with
    | none => none
    | some t =>
      if (v ⟨0,pairPositiveSampleSize_pos t⟩).getLsbD 0 then none
      else some (fun _ => uniformRow)

example : observedRows (some 0) (fun _ => (0#8)) 0 = some (fun _ => uniformRow) := rfl

example : observedRows (some 0) (fun _ => (1#8)) 0 = none := rfl

example (r : Fin 15 → ℝ) :
    pairEligibleCertificate integerDecode r observedRows (fun _ => (1#8)) (some 0) 0 = none :=
  pairEligibleCertificate_none_of_missing _ _ _ _ _ _ rfl

private def onesStream : ℕ → Word := fun _ => 0#8
private noncomputable def zeroRadius : Fin 15 → ℝ := fun _ => 0

private theorem ones_mean (k : Fin 3) (i : Fin 1) (t : Fin 15) :
    pairSampleMean (pairRecordObservations integerDecode (fun z ω => ω z) k i)
      (pairPositiveSampleSize t) onesStream = 1 := by
  have hconst (z : ℕ) :
      pairRecordObservations integerDecode (fun z ω => ω z) k i z onesStream = 1 := by
    fin_cases k <;> norm_num [pairRecordObservations, pairRecordMoment, integerDecode,
      pairIntegerDecodeEquiv_informative, onesStream, pairSpinMoment, kernelSpin,
      pairIntegerParity, pairIntegerCellBase]
  have hn : (pairPositiveSampleSize t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (pairPositiveSampleSize_pos t))
  simp [pairSampleMean, hconst, hn]

-- A real complete-word stream gives invalid positive-look clipped intervals.
example (t : Fin 15) :
    pairEligibleCertificate integerDecode zeroRadius candidates onesStream (some t) 1 = none := by
  apply pairEligibleCertificate_none_of_rawInverted _ _ _ _ _ _ 0 0
  norm_num [pairEligibleRawLower, pairEligibleRawUpper, pairUnroundedLower,
    pairUnroundedUpper, ones_mean, zeroRadius]

example (r : Fin 15 → ℝ) (η : ℝ) (t : Option (Fin 15)) (j : Fin 3)
    (ω ω' : ℕ → Word) (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairEligiblePick integerDecode r candidates η ω = some (t,j) ↔
      pairEligiblePick integerDecode r candidates η ω' = some (t,j) :=
  pairEligiblePick_prefix integerDecode r candidates η t j h

private def changedFuture (z : ℕ) : Word := if z < 32 then 0#8 else 9#8

example : onesStream 32 ≠ changedFuture 32 := by decide

example (r : Fin 15 → ℝ) (η : ℝ) (j : Fin 3) :
    pairEligiblePick integerDecode r candidates η onesStream = some (some 0,j) ↔
      pairEligiblePick integerDecode r candidates η changedFuture = some (some 0,j) := by
  apply pairEligiblePick_prefix
  intro z hz
  change z < 32 at hz
  simp [changedFuture, onesStream, hz]

example (r : Fin 15 → ℝ) (η : ℝ) (t : Option (Fin 15)) (j : Fin 3) :
    MeasurableSet {ω : ℕ → Word |
      pairEligiblePick integerDecode r candidates η ω = some (t,j)} :=
  measurableSet_pairEligiblePick_eq_some _ _ _ _ _ _

private noncomputable def sourceMoments : Fin 3 → Fin 1 → ℝ :=
  fun k _ => if k.val = 2 then 0 else 1/2

private theorem sourcePhysical (i : Fin 1) :
    pairSpinAdmissible (sourceMoments 0 i) (sourceMoments 1 i) (sourceMoments 2 i) := by
  norm_num [sourceMoments, pairSpinAdmissible]

private theorem sourceRange (k : Fin 3) (i : Fin 1) :
    sourceMoments k i ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
  fin_cases k <;> norm_num [sourceMoments]

private noncomputable def exactRadius (t : Fin 15) : ℝ :=
  Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin 1)) / pairPositiveSampleSize t)

-- Actual integer iid law, all 256 original words, no caller haccept or hvalid.
example :
    (pairRecordIID integerDecode sourceMoments sourcePhysical)
      {ω : ℕ → BitVec 8 | ∃ t j,
        pairEligiblePick integerDecode exactRadius candidates 1 ω = some (t,j) ∧
        (1:ℝ) < 256 * Real.sqrt ((∑ z : BitVec 8,
          (pairIntegerProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) z -
            pairIntegerProbability
              (pairPrefixFit (pairEligibleFits candidates) 0 ω t j)
              (pairPrefixFit (pairEligibleFits candidates) 1 ω t j)
              (pairPrefixFit (pairEligibleFits candidates) 2 ω t j) z)^2) / 256)} ≤
        (1/40:ℝ≥0∞) := by
  simpa only [pairEligibleBadReturn, pairAdaptiveBadReturn, pairNormalizedRMS,
    pairIntegerProbability, integerDecode, pairIntegerRecord_card,
    pairParityRecordScale, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    show (2:ℝ)^(6*1+2) = 256 by norm_num] using
      measure_pairEligibleBadReturn_le integerDecode sourceMoments sourcePhysical sourceRange
        exactRadius (fun _ => le_rfl) candidates 1 (by norm_num)

example :
    MeasurableSet (pairEligibleBadReturn integerDecode sourceMoments exactRadius candidates 1) :=
  measurableSet_pairEligibleBadReturn _ _ _ _ _

example (ω : ℕ → Word) :
    pairEligiblePick integerDecode exactRadius candidates 1 ω = some (none,1) :=
  actual_return exactRadius ω

-- Explicit single-look errors propagate; ordinary missing rows remain ok none.
example (ω : ℕ → Word) :
    pairEligibleEvaluate integerDecode exactRadius (.error "certificate-evaluation") ω (some 0) =
      .error "certificate-evaluation" := rfl

example (ω : ℕ → Word) :
    pairEligibleEvaluate (ε := String) integerDecode exactRadius (.ok none) ω (some 0) =
      .ok none := rfl

example (ω : ℕ → Word) :
    pairEligibleEvaluate (ε := String) integerDecode exactRadius (.ok none) ω (some 0) ≠
      .error "certificate-evaluation" := by
  intro h
  cases h

example (ω : ℕ → Word) (t : Option (Fin 15)) :
    pairEligibleEvaluate (ε := String) integerDecode exactRadius
      (.ok (some (fun _ => uniformRow))) ω t =
        .ok (pairEligibleCertificate integerDecode exactRadius candidates ω t 1) :=
  pairEligibleEvaluate_some_of_rows _ _ _ _ _ _ _ rfl

example (t : Fin 15) :
    pairEligibleEvaluate (ε := String) integerDecode zeroRadius
      (.ok (some (fun _ => uniformRow))) onesStream (some t) = .ok none := by
  rw [pairEligibleEvaluate_some_of_rows integerDecode zeroRadius candidates
    onesStream (some t) 1 (fun _ => uniformRow) rfl]
  congr 1
  apply pairEligibleCertificate_none_of_rawInverted _ _ _ _ _ _ 0 0
  norm_num [pairEligibleRawLower, pairEligibleRawUpper, pairUnroundedLower,
    pairUnroundedUpper, ones_mean, zeroRadius]

#print axioms pairCheckedCombined_eq_some
#print axioms pairEligibleCertificate_eq_none
#print axioms pairEligiblePick_accepts
#print axioms pairEligiblePick_rows
#print axioms pairEligiblePick_payload_law
#print axioms pairEligiblePick_prefix
#print axioms measurableSet_pairEligibleBadReturn
#print axioms measure_pairEligibleBadReturn_le
#print axioms pairEligibleEvaluate_some_of_rows

end Qatlib.QuantumParameterGeneration
