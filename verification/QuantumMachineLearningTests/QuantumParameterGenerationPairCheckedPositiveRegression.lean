import QuantumMachineLearning.QuantumParameterGeneration.PairCheckedPipeline
import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerPayloadPolicy

/-!
Positive-look mechanism consumers. The radius is zero solely to test the checked
pipeline on a realized balanced prefix. It does not satisfy the statistical
radius premise, so these examples make no probability or sample-efficiency claim.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.QuantumParameterGeneration

private abbrev Word := PairIntegerRecord 1
private def uniformRow : PairDyadicRow := ⟨1024,1024,1024,1024,by decide⟩
private def batch32 : PairAcquisitionBatch := ⟨32,by decide,by decide⟩

-- These actual full words decode to (++,+-,-+,--) in the public cell order.
private def balanced (z : ℕ) : Word :=
  if z % 4 = 0 then 0#8 else if z % 4 = 1 then 1#8
  else if z % 4 = 2 then 8#8 else 9#8

private def words32 : Fin 32 → Word := pairRecordPrefix 32 balanced

private theorem counts32 :
    pairIntegerPrefixCounts words32 (0 : Fin 1) = ![8,8,8,8] := by
  funext k
  fin_cases k <;> decide

private theorem rounded32_counts :
    pairDyadicCounts (pairIntegerEmpiricalRow words32 (0 : Fin 1)) =
      ![1024,1024,1024,1024] := by
  rw [pairIntegerEmpiricalRow_counts, counts32]
  funext k
  fin_cases k <;> decide

private theorem rounded32 :
    pairIntegerEmpiricalRow words32 = fun _ : Fin 1 => uniformRow := by
  funext i
  fin_cases i
  apply PairDyadicRow.ext
  · exact congrFun rounded32_counts 0
  · exact congrFun rounded32_counts 1
  · exact congrFun rounded32_counts 2
  · exact congrFun rounded32_counts 3

-- The actual empirical fit is unavailable at zero and is computed from v later.
private def candidates : PairOptionalPrefixRows Word (Fin 1) 1 :=
  fun t v _ => match t with
  | none => none
  | some _ => some (pairIntegerEmpiricalRow v)

private theorem rows32 :
    pairEligibleRowsAt candidates balanced (some 0) 0 =
      some (fun _ => uniformRow) := by
  change some (pairIntegerEmpiricalRow words32) = _
  rw [rounded32]

private theorem mean32 (k : Fin 3) (i : Fin 1) :
    pairSampleMean
      (pairRecordObservations (pairIntegerDecodeEquiv 1) (fun z ω => ω z) k i)
      (pairPositiveSampleSize 0) balanced = 0 := by
  fin_cases i
  have h0 : (pairIntegerDecodeEquiv 1 (0#8)).1 (0 : Fin 1) = (false,false) := rfl
  have h1 : (pairIntegerDecodeEquiv 1 (1#8)).1 (0 : Fin 1) = (false,true) := rfl
  have h8 : (pairIntegerDecodeEquiv 1 (8#8)).1 (0 : Fin 1) = (true,false) := rfl
  have h9 : (pairIntegerDecodeEquiv 1 (9#8)).1 (0 : Fin 1) = (true,true) := rfl
  fin_cases k <;>
    norm_num [pairSampleMean, pairPositiveSampleSize, Finset.sum_range_succ,
      pairRecordObservations, pairRecordMoment, h0, h1, h8, h9,
      pairSpinMoment, kernelSpin, balanced]

private theorem lower32 :
    pairEligibleGridLower (pairIntegerDecodeEquiv 1) (fun _ => 0) balanced (some 0) =
      fun _ _ => 0 := by
  funext k i
  norm_num [pairEligibleGridLower, pairScheduledLower, mean32, pairSampleLowerGrid]

private theorem upper32 :
    pairEligibleGridUpper (pairIntegerDecodeEquiv 1) (fun _ => 0) balanced (some 0) =
      fun _ _ => 0 := by
  funext k i
  norm_num [pairEligibleGridUpper, pairScheduledUpper, mean32, pairSampleUpperGrid]

private theorem fit32 (k : Fin 3) :
    pairPrefixFit (pairEligibleFits candidates) k balanced (some 0) 0 = fun _ => 0 := by
  funext i
  rw [pairEligibleFits_of_some candidates balanced (some 0) 0 _ rows32]
  fin_cases k <;> norm_num [pairDyadicMoment, uniformRow]

private theorem eligible32 :
    pairEligibleAt (pairIntegerDecodeEquiv 1) (fun _ => 0) candidates 0
      balanced (some 0) 0 := by
  refine ⟨pairPrefixCombinedScore (pairIntegerDecodeEquiv 1) (fun _ => 0)
    (pairEligibleFits candidates) balanced (some 0) 0,
    (pairEligibleCertificate_eq_some _ _ _ _ _ _ _).mpr ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · intro k i
      norm_num [pairEligibleRawLower, pairEligibleRawUpper, mean32,
        pairUnroundedLower, pairUnroundedUpper]
    · rw [rows32]
      rfl
    · rw [lower32, upper32]
      intro k i
      norm_num
    · rw [lower32, upper32]
      intro i
      refine ⟨(0,0,0), ?_⟩
      norm_num [pairPhysicalBox, pairSpinAdmissible]
  · unfold pairPrefixCombinedScore pairCombinedBound
    rw [fit32 0, fit32 1, fit32 2]
    apply le_trans (min_le_right _ _)
    apply le_trans (min_le_left _ _)
    norm_num [pairScheduledLower, pairScheduledUpper, mean32,
      pairSampleLowerGrid, pairSampleUpperGrid, pairBoxExpansionBound, pairExpansionBound,
      pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD]

private theorem zero_index (ω : ℕ → Word) :
    pairCheckedLookIndex (fun _ => 0) candidates 0 ω none = none := by
  apply (pairFirstHit_eq_none _).mpr
  intro j
  rintro ⟨score, hs, _⟩
  rw [pairWitnessCertificate_eq,
    pairEligibleCertificate_none_of_missing (pairIntegerDecodeEquiv 1)
      (fun _ => 0) candidates ω none j rfl] at hs
  cases hs

private theorem index32 :
    pairCheckedLookIndex (fun _ => 0) candidates 0
      (pairCheckedPrefixStream (pairRecordPrefix (pairLookSampleSize (some 0)) balanced))
      (some 0) = some 0 := by
  apply (pairFirstHit_eq_some _ _).mpr
  constructor
  · have hc := pairEligibleCertificate_congr (pairIntegerDecodeEquiv 1) (fun _ => 0)
      candidates (some 0) 0 (pairCheckedPrefixStream_agrees balanced)
    have he : pairEligibleAt (pairIntegerDecodeEquiv 1) (fun _ => 0) candidates 0
        (pairCheckedPrefixStream (pairRecordPrefix (pairLookSampleSize (some 0)) balanced))
        (some 0) 0 := by
      unfold pairEligibleAt
      rw [hc]
      simpa [pairEligibleAt] using eligible32
    simpa [pairEligibleAt, pairWitnessCertificate_eq] using he
  · intro j hj
    exact (not_lt_of_ge (Fin.zero_le j) hj).elim

private def raw : List PairPayloadByte := [0,4,128,0,16]
private def packet : PairCheckedPacket 1 := ⟨0,raw⟩

private theorem uniform_bytes : pairPayloadBytes [uniformRow] = raw := by
  apply (pairPayloadBytes_eq_iff _ _).mpr
  constructor <;> decide

private theorem zero_tester (v : Fin 0 → Word) :
    pairCheckedTester (fun _ => 0) candidates 0 none v = .next := by
  simp [pairCheckedTester, zero_index]

private theorem tester32 :
    pairCheckedTester (fun _ => 0) candidates 0 (some 0)
      (pairRecordPrefix (pairLookSampleSize (some 0)) balanced) = .returned packet := by
  have hc : candidates (some 0)
      (pairRecordPrefix (pairLookSampleSize (some 0)) balanced) 0 =
      some (fun _ => uniformRow) := rows32
  simp [pairCheckedTester, index32, hc, List.ofFn_succ, uniform_bytes, packet]

private theorem tester32_explicit :
    pairCheckedTester (fun _ => 0) candidates 0 (some 0)
      (pairRecordPrefix 32 balanced) = .returned packet := by
  simpa [pairLookSampleSize, pairPositiveSampleSize] using tester32

private theorem looks_explicit : pairAcquisitionLooks =
    [none, some 0, some 1, some 2, some 3, some 4, some 5, some 6,
      some 7, some 8, some 9, some 10, some 11, some 12, some 13, some 14] := by
  decide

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

private theorem run32 :
    pairCheckedRun (fun _ => 0) candidates 0 batch32 64 balanced =
      ⟨.returned (some 0) packet,32,32,64,[⟨0,32,32⟩],[none,some 0]⟩ := by
  unfold pairCheckedRun pairAcquisitionRun
  rw [looks_explicit]
  simp [pairAcquisitionRunFrom, read_zero, read_one, zero_tester, tester32_explicit,
    pairAcquisitionMerge, pairAcquisitionFinish, pairLookSampleSize, pairPositiveSampleSize,
    batch32]

example : pairIntegerPrefixCounts words32 (0 : Fin 1) = ![8,8,8,8] := counts32

example : pairIntegerEmpiricalRow words32 = fun _ : Fin 1 => uniformRow := rounded32

example (k : Fin 3) (i : Fin 1) :
    pairSampleMean
      (pairRecordObservations (pairIntegerDecodeEquiv 1) (fun z ω => ω z) k i)
      32 balanced = 0 := mean32 k i

example (v : Fin 0 → Word) : candidates none v 0 = none := rfl

example :
    candidates (some 0) words32 0 = some (fun _ => uniformRow) := rows32

-- One run returns literal bytes after exactly one positive read, not an assumed accept.
example :
    (pairCheckedRun (fun _ => 0) candidates 0 batch32 64 balanced).outcome =
      .returned (some 0) ⟨0,[0,4,128,0,16]⟩ := by
  rw [run32]
  rfl

example : pairPayloadDecode 1 [0,4,128,0,16] = some [uniformRow] := by decide

example :
    let run := pairCheckedRun (fun _ => 0) candidates 0 batch32 64 balanced
    run.readPrefix = 32 ∧ run.recordCharge = 32 ∧ run.wordCharge = 64 ∧
      run.draws = [⟨0,32,32⟩] ∧ run.completedLooks = [none,some 0] := by
  rw [run32]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- Sixty-four records are available. A different future starts at index 32,
-- inside that available range, immediately after the returned prefix.
private def futureChanged (z : ℕ) : Word := if z < 32 then balanced z else 255#8

example : balanced 32 ≠ futureChanged 32 := by decide

private theorem run32_future :
    pairCheckedRun (fun _ => 0) candidates 0 batch32 64 balanced =
      pairCheckedRun (fun _ => 0) candidates 0 batch32 64 futureChanged := by
  apply pairAcquisitionRun_prefix_congr
  intro z hz
  change z < (pairCheckedRun (fun _ => 0) candidates 0 batch32 64 balanced).readPrefix at hz
  rw [run32] at hz
  simp [futureChanged, hz]

example :
    pairCheckedRun (fun _ => 0) candidates 0 batch32 64 futureChanged =
      ⟨.returned (some 0) packet,32,32,64,[⟨0,32,32⟩],[none,some 0]⟩ :=
  run32_future.symm.trans run32

-- The decoded fit is a law on all 256 original words, not just four cell labels.
example :
    ∃ q : Fin 1 → PairDyadicRow,
      pairPayloadDecode 1 packet.payload = some (List.ofFn q) ∧
      (∀ z : Word, 0 ≤ pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) ∧
      (∑ z : Word, pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) = 1 := by
  exact pairCheckedRun_payload_law (fun _ => 0) candidates 0 batch32 64 balanced
    (some 0) packet (by rw [run32])

#print axioms counts32
#print axioms rounded32
#print axioms mean32
#print axioms eligible32
#print axioms run32
#print axioms run32_future

end Qatlib.QuantumParameterGeneration
