import QuantumMachineLearning.QuantumParameterGeneration.PairCheckedPipeline

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.QuantumParameterGeneration
open scoped ENNReal
open MeasureTheory ProbabilityTheory

private abbrev Word := PairIntegerRecord 1
local instance r23CheckedPipelineBitVecMeasurableSpace (n : ℕ) : MeasurableSpace (BitVec n) := ⊤
local instance r23CheckedPipelineBitVecMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (BitVec n) := ⟨fun _ => trivial⟩
private def integerDecode := pairIntegerDecodeEquiv 1
private def uniformRow : PairDyadicRow := ⟨1024,1024,1024,1024,by decide⟩
private def boundaryRow : PairDyadicRow := ⟨2048,1024,1024,0,by decide⟩
private def batch16 : PairAcquisitionBatch := ⟨16, by decide, by decide⟩

private def candidates : PairOptionalPrefixRows Word (Fin 1) 3 :=
  fun _ _ j => if j.val = 0 then none
    else if j.val = 1 then some (fun _ => uniformRow)
    else some (fun _ => boundaryRow)

private theorem middle_fit (ω : ℕ → Word) (k : Fin 3) :
    pairPrefixFit (pairEligibleFits candidates) k ω none 1 = fun _ => 0 := by
  funext i
  change pairDyadicMoment uniformRow k = 0
  fin_cases k <;> norm_num [pairDyadicMoment, uniformRow]

private theorem middle_eligible (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligibleAt integerDecode r candidates 1 ω none 1 := by
  refine ⟨pairPrefixCombinedScore integerDecode r (pairEligibleFits candidates) ω none 1,
    (pairEligibleCertificate_eq_some _ _ _ _ _ _ _).mpr ?_, ?_⟩
  · refine ⟨?_, rfl, ?_, ?_, rfl⟩
    · intro k i
      norm_num [pairEligibleRawLower, pairEligibleRawUpper]
    · intro k i
      norm_num [pairEligibleGridLower, pairEligibleGridUpper, pairScheduledLower, pairScheduledUpper]
    · intro i
      refine ⟨(0,0,0), ?_⟩
      norm_num [pairEligibleGridLower, pairEligibleGridUpper, pairScheduledLower, pairScheduledUpper,
        pairPhysicalBox, pairSpinAdmissible]
  · unfold pairPrefixCombinedScore pairCombinedBound
    rw [middle_fit ω 0, middle_fit ω 1, middle_fit ω 2]
    apply le_trans (min_le_right _ _)
    apply le_trans (min_le_left _ _)
    norm_num [pairScheduledLower, pairScheduledUpper, pairBoxExpansionBound, pairExpansionBound,
      pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD]

private theorem middle_index (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairCheckedLookIndex r candidates 1 ω none = some 1 := by
  apply (pairFirstHit_eq_some _ _).mpr
  constructor
  · simpa only [pairEligibleAt, pairWitnessCertificate_eq, integerDecode] using middle_eligible r ω
  · intro j hj
    have hj0 : j = (0 : Fin 3) := by apply Fin.ext; change j.val = 0; change j.val < 1 at hj; omega
    subst j
    rintro ⟨score, hs, _⟩
    rw [pairWitnessCertificate_eq,
      pairEligibleCertificate_none_of_missing (pairIntegerDecodeEquiv 1) r candidates ω none 0 rfl] at hs
    cases hs

private def uniformRaw : List PairPayloadByte := [0,4,128,0,16]
private def actualPacket : PairCheckedPacket 3 := ⟨1, uniformRaw⟩

private theorem uniform_bytes : pairPayloadBytes [uniformRow] = uniformRaw := by
  apply (pairPayloadBytes_eq_iff _ _).mpr
  constructor <;> decide

private theorem zero_tester (r : Fin 15 → ℝ) (v : Fin 0 → Word) :
    pairCheckedTester r candidates 1 none v = .returned actualPacket := by
  norm_num [pairCheckedTester, middle_index, candidates, List.ofFn_succ,
    uniform_bytes, actualPacket]

private theorem actual_zero_run (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairCheckedRun r candidates 1 batch16 0 ω =
      ⟨.returned none actualPacket, 0, 0, 0, [], [none]⟩ := by
  change pairAcquisitionRunFrom 1 batch16 0 (pairCheckedTester r candidates 1) ω
    (none :: (List.finRange 15).map some) 0 = _
  rw [pairAcquisitionRunFrom]
  simp [pairLookSampleSize]
  have hr : pairAcquisitionReadMore 1 batch16 0 0 0 =
      ⟨0, 0, 0, [], true⟩ := by rw [pairAcquisitionReadMore]; rfl
  rw [hr]
  simp [zero_tester, pairAcquisitionFinish]

-- Missing position zero is skipped; the actual returned packet stores five literal bytes.
example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    (pairCheckedRun r candidates 1 batch16 0 ω).outcome =
      .returned none ⟨1, [0,4,128,0,16]⟩ := by
  rw [actual_zero_run]
  rfl

example : pairPayloadDecode 1 [0,4,128,0,16] = some [uniformRow] := by decide

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    let run := pairCheckedRun r candidates 1 batch16 0 ω
    run.recordCharge = 0 ∧ run.wordCharge = 0 ∧ run.draws = [] ∧ run.completedLooks = [none] := by
  rw [actual_zero_run]
  exact ⟨rfl, rfl, rfl, rfl⟩

-- The explicit physical check really replaces the existential guard.
example (l u f : Fin 3 → Fin 10 → ℝ) :
    pairWitnessCheckedCombined l u f = pairCheckedCombined l u f :=
  pairWitnessCheckedCombined_eq l u f

example (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord 0) (Fin 0) 1)
    (v : Fin 0 → PairIntegerRecord 0) :
    pairCheckedTester r rows 1 none v = .error := by
  simp [pairCheckedTester]

example (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord 11) (Fin 11) 1)
    (v : Fin 0 → PairIntegerRecord 11) :
    pairCheckedTester r rows 1 none v = .error := by
  simp [pairCheckedTester]

private theorem read_zero (b : ℕ) (batch : PairAcquisitionBatch) (a s : ℕ) :
    pairAcquisitionReadMore b batch a s 0 = ⟨s,0,0,[],true⟩ := by
  rw [pairAcquisitionReadMore]
  rfl

private theorem read_one (b : ℕ) (batch : PairAcquisitionBatch) (a s n : ℕ)
    (hn : 0 < n) (hb : n ≤ batch.size) (ha : s+n ≤ a) :
    pairAcquisitionReadMore b batch a s n =
      ⟨s+n,n,(b+1)*n,[⟨s,n,n⟩],true⟩ := by
  have hz : ¬n = 0 := by omega
  have hg : n ≤ a-s := by omega
  rw [pairAcquisitionReadMore]
  simp only [hz, ↓reduceDIte, min_eq_left hb, min_eq_left hg, lt_self_iff_false,
    ↓reduceIte, Nat.sub_self, read_zero, pairAcquisitionReadPrepend, Nat.add_zero]

private theorem read_step (b : ℕ) (batch : PairAcquisitionBatch) (a s n : ℕ)
    (hb : batch.size < n) (ha : s+batch.size ≤ a) :
    pairAcquisitionReadMore b batch a s n =
      pairAcquisitionReadPrepend b ⟨s,batch.size,batch.size⟩
        (pairAcquisitionReadMore b batch a (s+batch.size) (n-batch.size)) := by
  have hz : ¬n = 0 := by omega
  have hg : batch.size ≤ a-s := by omega
  rw [pairAcquisitionReadMore]
  simp only [hz, ↓reduceDIte, min_eq_right hb.le, min_eq_left hg, lt_self_iff_false,
    ↓reduceIte]

private theorem read_short (b : ℕ) (batch : PairAcquisitionBatch) (a s n : ℕ)
    (hn : 0 < n) (hs : s ≤ a) (ha : a-s < min n batch.size) :
    pairAcquisitionReadMore b batch a s n =
      ⟨a,a-s,(b+1)*(a-s),[⟨s,min n batch.size,a-s⟩],false⟩ := by
  have hz : ¬n = 0 := by omega
  rw [pairAcquisitionReadMore]
  simp only [hz, ↓reduceDIte, min_eq_right ha.le, ha, ↓reduceIte, Nat.add_sub_of_le hs]

private def absent : PairOptionalPrefixRows Word (Fin 1) 1 := fun _ _ _ => none

private theorem absent_index (r : Fin 15 → ℝ) (η : ℝ) (ω : ℕ → Word) (t : Option (Fin 15)) :
    pairCheckedLookIndex r absent η ω t = none := by
  apply (pairFirstHit_eq_none _).mpr
  intro j
  rintro ⟨score, hs, _⟩
  rw [pairWitnessCertificate_eq,
    pairEligibleCertificate_none_of_missing (pairIntegerDecodeEquiv 1) r absent ω t j rfl] at hs
  cases hs

private theorem absent_tester (r : Fin 15 → ℝ) (η : ℝ) (t : Option (Fin 15))
    (v : Fin (pairLookSampleSize t) → Word) :
    pairCheckedTester r absent η t v = .next := by
  simp [pairCheckedTester, absent_index]

-- No eligible candidate is not a tester error. EOF retains the paid partial prefix.
example (r : Fin 15 → ℝ) (η : ℝ) (ω : ℕ → Word) :
    let run := pairCheckedRun r absent η batch16 40 ω
    run.outcome = .error .read (some 1) ∧ run.recordCharge = 40 ∧
    run.wordCharge = 80 ∧ run.completedLooks = [none, some 0] := by
  have hl : pairAcquisitionLooks = [none, some 0, some 1, some 2, some 3, some 4,
      some 5, some 6, some 7, some 8, some 9, some 10, some 11, some 12, some 13, some 14] := by decide
  dsimp only
  unfold pairCheckedRun pairAcquisitionRun
  rw [hl]
  norm_num [pairAcquisitionRunFrom, read_zero, read_one, read_step, read_short,
    pairAcquisitionReadPrepend, pairAcquisitionMerge, pairAcquisitionFinish,
    pairLookSampleSize, pairPositiveSampleSize, batch16, absent_tester]

example (r : Fin 15 → ℝ) (η : ℝ) (ω ω' : ℕ → Word)
    (h : ∀ z < 32, ω z = ω' z) (packet : PairCheckedPacket 3) :
    (pairCheckedRun r candidates η batch16 40 ω).outcome = .returned (some 0) packet ↔
      (pairCheckedRun r candidates η batch16 40 ω').outcome = .returned (some 0) packet :=
  pairCheckedRun_returned_prefix r candidates η batch16 40 (some 0) packet ω ω' h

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

-- The event decodes the returned bytes and measures all 256 original integer words.
example (η : ℝ) (hη : 0 ≤ η) (available : ℕ) :
    (pairRecordIID integerDecode sourceMoments sourcePhysical)
      {ω : ℕ → BitVec 8 | ∃ (t : Option (Fin 15)) (packet : PairCheckedPacket 3)
        (q : Fin 1 → PairDyadicRow),
        (pairCheckedRun exactRadius candidates η batch16 available ω).outcome = .returned t packet ∧
        pairPayloadDecode 1 packet.payload = some (List.ofFn q) ∧
        η < 256 * Real.sqrt ((∑ z : BitVec 8,
          (pairIntegerProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) z -
            pairIntegerProbability (fun i => pairDyadicMoment (q i) 0)
              (fun i => pairDyadicMoment (q i) 1) (fun i => pairDyadicMoment (q i) 2) z)^2)/256)} ≤
      (1/40:ℝ≥0∞) := by
  simpa only [pairCheckedBytesBadReturn, pairNormalizedRMS, pairIntegerProbability,
    integerDecode, pairIntegerRecord_card, pairParityRecordScale, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^(6*1+2) = 256 by norm_num] using
      measure_pairCheckedBytesBadReturn_le sourceMoments sourcePhysical sourceRange
        exactRadius (fun _ => le_rfl) candidates η hη batch16 available

example (η : ℝ) (available : ℕ) :
    MeasurableSet (pairCheckedBytesBadReturn sourceMoments exactRadius candidates η batch16 available) :=
  measurableSet_pairCheckedBytesBadReturn _ _ _ _ _ _

example (available : ℕ) (packet : PairCheckedPacket 3) (t : Option (Fin 15)) :
    MeasurableSet {ω : ℕ → Word |
      (pairCheckedRun exactRadius candidates 1 batch16 available ω).outcome = .returned t packet} :=
  measurableSet_pairCheckedRun_returned _ _ _ _ _ _ _

example (ω : ℕ → Word) :
    (pairCheckedRun exactRadius candidates 1 batch16 0 ω).outcome = .returned none actualPacket := by
  rw [actual_zero_run]

#print axioms pairEligiblePhysical_iff_witness
#print axioms pairWitnessCheckedCombined_eq
#print axioms pairCheckedTester_returned
#print axioms pairCheckedRun_returned
#print axioms pairCheckedRun_payload_law
#print axioms pairCheckedBytesBadReturn_eq
#print axioms measure_pairCheckedBytesBadReturn_le
#print axioms pairCheckedRun_returned_prefix
#print axioms measurableSet_pairCheckedBytesBadReturn

end Qatlib.QuantumParameterGeneration
