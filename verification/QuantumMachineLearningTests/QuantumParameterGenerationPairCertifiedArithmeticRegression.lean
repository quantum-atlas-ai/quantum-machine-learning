import QuantumMachineLearning.QuantumParameterGeneration.PairCertifiedArithmetic

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Qatlib.QuantumParameterGeneration
open scoped ENNReal
open MeasureTheory ProbabilityTheory

private abbrev Word := PairIntegerRecord 1
local instance r25CertifiedArithmeticBitVecMeasurableSpace (n : ℕ) :
    MeasurableSpace (BitVec n) := ⊤
local instance r25CertifiedArithmeticBitVecMeasurableSingleton (n : ℕ) :
    MeasurableSingletonClass (BitVec n) := ⟨fun _ => trivial⟩
private def uniformRow : PairDyadicRow := ⟨1024,1024,1024,1024,by decide⟩
private def batch32 : PairAcquisitionBatch := ⟨32,by decide,by decide⟩
private def uniformRaw : List PairPayloadByte := [0,4,128,0,16]
private def actualPacket : PairCheckedPacket 3 := ⟨1,uniformRaw⟩
private def onlyMiddle (j : Fin 3) : Bool := decide (j.val = 1)

-- The N32 test uses the proved production radius, which is strictly positive.
private theorem actual_radius_half : (1/2 : ℚ) ≤ pairCertifiedRadius 1 0 := by
  have hlog2 : (2/3 : ℝ) ≤ Real.log 2 := by
    have h := (pairAtanhLogBounds 2 (by norm_num) 1).1
    norm_num [pairAtanhLogLower] at h
    exact h
  have hlog : (4 : ℝ) ≤ Real.log 3600 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^8)
      (by norm_num : (2:ℝ)^8 ≤ 3600)
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hs := Real.sq_sqrt (show 0 ≤ 2 * Real.log 3600 / 32 by linarith)
  have hn := Real.sqrt_nonneg (2 * Real.log 3600 / 32)
  have hh : (1/2 : ℝ) ≤ Real.sqrt (2 * Real.log 3600 / 32) := by nlinarith
  have hr := pairCertifiedRadius_dominates 1 (by decide) 0
  have ha : pairSamplingLogArgument (Fin 1) = 3600 := by
    norm_num [pairSamplingLogArgument]
  rw [ha] at hr
  change Real.sqrt (2 * Real.log 3600 / 32) ≤ pairCertifiedRealRadius 1 0 at hr
  have hc := hh.trans hr
  change (1/2 : ℝ) ≤ (pairCertifiedRadius 1 0 : ℝ) at hc
  apply (Rat.cast_le (K := ℝ)).mp
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hc

private def uniformTape (j : ℕ) : Word :=
  if j % 4 = 0 then 0 else if j % 4 = 1 then 1 else if j % 4 = 2 then 8 else 9

private theorem uniform_counts :
    pairIntegerPrefixMomentCount (pairRecordPrefix 32 uniformTape) =
      fun (_ : Fin 3) (_ : Fin 1) => 0 := by
  funext k i
  fin_cases i
  fin_cases k <;> decide

private theorem first_box (ω : ℕ → Word)
    (hω : pairRecordPrefix 32 ω = pairRecordPrefix 32 uniformTape) :
    pairIntegerPrefixBox (pairCertifiedRadius 1) ω (some 0) =
      some (pairIntegerZeroBox 1) := by
  change pairIntegerMomentBox (pairIntegerPrefixMomentCount
    (pairRecordPrefix 32 ω)) 32 (pairCertifiedRadius 1 0) = _
  rw [hω,uniform_counts]
  have hl : pairRationalRawLower 0 (pairCertifiedRadius 1 0) = -(1/2:ℚ) := by
    unfold pairRationalRawLower
    exact max_eq_left (by linarith [actual_radius_half])
  have hu : pairRationalRawUpper 0 (pairCertifiedRadius 1 0) = (1/2:ℚ) := by
    simpa only [pairRationalRawUpper,zero_add] using min_eq_left actual_radius_half
  norm_num [pairIntegerMomentBox,pairIntegerRawBoxValid,hl,hu]
  funext k i
  norm_num [pairIntegerRoundedBox,pairIntegerRoundedInterval,pairIntegerLowerEndpoint,
    pairIntegerUpperEndpoint,hl,hu,pairIntegerZeroBox]

-- false delays all candidate rows until a positive look; true permits an N0 return.
private def candidates (atZero : Bool) : PairOptionalPrefixRows Word (Fin 1) 3 :=
  fun t _ j => if j.val = 1 ∧ (atZero = true ∨ t.isSome = true)
    then some (fun _ => uniformRow) else none
private def evaluated (atZero : Bool) : PairEvaluatedPrefixRows Word (Fin 1) 3 ℕ :=
  fun t v => .ok (candidates atZero t v)

private theorem uniform_bytes : pairPayloadBytes [uniformRow] = uniformRaw := by
  apply (pairPayloadBytes_eq_iff _ _).mpr
  constructor <;> decide

private theorem middle_eligible (atZero : Bool) (ω : ℕ → Word) (t : Option (Fin 15))
    (ht : atZero = true ∨ t.isSome = true)
    (hbox : pairIntegerPrefixBox (pairCertifiedRadius 1) ω t =
      some (pairIntegerZeroBox 1)) :
    pairEligibleAt (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1)
      (candidates atZero) 1 ω t 1 := by
  have hc := pairIntegerPrefixBox_cast (pairCertifiedRadius 1) ω t _ hbox
  have hl (k : Fin 3) :
      pairEligibleGridLower (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t k =
        fun _ => -(1/2:ℝ) := by
    unfold pairCertifiedRealRadius
    rw [← hc.2.1]
    funext i
    norm_num [pairIntegerBoxLower,pairIntegerZeroBox]
  have hu (k : Fin 3) :
      pairEligibleGridUpper (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t k =
        fun _ => (1/2:ℝ) := by
    unfold pairCertifiedRealRadius
    rw [← hc.2.2]
    funext i
    norm_num [pairIntegerBoxUpper,pairIntegerZeroBox]
  have hrow : pairEligibleRowsAt (candidates atZero) ω t 1 =
      some (fun _ => uniformRow) := by
    simp [pairEligibleRowsAt,candidates,ht]
  have hf (k : Fin 3) :
      pairPrefixFit (pairEligibleFits (candidates atZero)) k ω t 1 = fun _ => 0 := by
    funext i
    rw [pairEligibleFits_of_some _ _ _ _ _ hrow]
    fin_cases k <;> norm_num [pairDyadicMoment,uniformRow]
  refine ⟨pairPrefixCombinedScore (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1)
    (pairEligibleFits (candidates atZero)) ω t 1,
    (pairEligibleCertificate_eq_some _ _ _ _ _ _ _).mpr ?_,?_⟩
  · refine ⟨hc.1,?_,?_,?_,rfl⟩
    · simp [hrow]
    · intro k i
      rw [hl,hu]
      norm_num
    · intro i
      refine ⟨(0,0,0),?_⟩
      rw [hl,hl,hl,hu,hu,hu]
      norm_num [pairPhysicalBox,pairSpinAdmissible]
  · change pairCombinedBound
      (pairEligibleGridLower (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t 0)
      (pairEligibleGridUpper (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t 0)
      (pairEligibleGridLower (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t 1)
      (pairEligibleGridUpper (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t 1)
      (pairEligibleGridLower (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t 2)
      (pairEligibleGridUpper (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1) ω t 2)
      _ _ _ ≤ 1^2
    rw [hl,hu,hl,hu,hl,hu,hf,hf,hf]
    unfold pairCombinedBound
    apply le_trans (min_le_right _ _)
    apply le_trans (min_le_left _ _)
    norm_num [pairBoxExpansionBound,pairExpansionBound,pairFitEnergy,pairBoxH,
      pairBoxLinearLo,pairBoxLinearHi,pairBoxD]

private theorem middle_ranked (atZero : Bool) (ω : ℕ → Word) (t : Option (Fin 15))
    (ht : atZero = true ∨ t.isSome = true)
    (hbox : pairIntegerPrefixBox (pairCertifiedRadius 1) ω t =
      some (pairIntegerZeroBox 1)) :
    ∃ score, pairRankedLookChoose (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1)
      (candidates atZero) onlyMiddle 1 ω t = some ⟨1,score,uniformRaw,1⟩ := by
  rcases middle_eligible atZero ω t ht hbox with ⟨score,hs,hcut⟩
  have hi : pairRankedLookItems (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1)
      (candidates atZero) onlyMiddle ω t = [⟨1,score,uniformRaw,1⟩] := by
    unfold pairRankedLookItems pairRankedItems
    have hf : List.finRange 3 = [0,1,2] := by decide
    rw [hf]
    simp [List.filterMap,onlyMiddle,pairRankedRowsItem,pairEligibleRowsAt,candidates,ht,hs,
      List.ofFn_succ,uniform_bytes]
  refine ⟨score,?_⟩
  unfold pairRankedLookChoose
  rw [hi]
  norm_num only [one_pow] at hcut
  simp [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,hcut]

private theorem zero_tester (v : Fin 0 → Word) :
    pairRankedTester (pairCertifiedRealRadius 1) (evaluated true) onlyMiddle 1 none v =
      .ok (some actualPacket) := by
  unfold pairRankedTester
  simp [(by decide : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 10), (by norm_num : (0 : ℝ) < 1)]
  rw [show evaluated true none v = .ok (candidates true none v) from rfl]
  rw [show pairEvaluatedRows (evaluated true) = candidates true from rfl]
  dsimp only [pairLookSampleSize]
  obtain ⟨score,hs⟩ := middle_ranked true (pairCheckedPrefixStream v) none
    (by simp) rfl
  rw [hs]
  rfl

private theorem zero_next_tester (v : Fin 0 → Word) :
    pairRankedTester (pairCertifiedRealRadius 1) (evaluated false) onlyMiddle 1 none v =
      .ok none := by
  simp [pairRankedTester,evaluated,candidates,pairRankedLookChoose,pairRankedLookItems,
    pairRankedItems,pairRankedRowsItem,pairEligibleRowsAt,pairEvaluatedRows,
    pairRankedChoose,pairRankedBest]

private theorem zero_next_tester_explicit :
    pairRankedTester (pairCertifiedRealRadius 1) (evaluated false) onlyMiddle 1 none
      (pairRecordPrefix 0 uniformTape) = .ok none := by
  simpa [pairLookSampleSize] using
    (zero_next_tester (pairRecordPrefix 0 uniformTape))

private theorem zero_next_tester_look :
    pairRankedTester (pairCertifiedRealRadius 1) (evaluated false) onlyMiddle 1 none
      (pairRecordPrefix (pairLookSampleSize none) uniformTape) = .ok none := by
  change pairRankedTester (pairCertifiedRealRadius 1) (evaluated false) onlyMiddle 1 none
    (pairRecordPrefix 0 uniformTape) = .ok none
  exact zero_next_tester_explicit

private theorem first_tester :
    pairRankedTester (pairCertifiedRealRadius 1) (evaluated false) onlyMiddle 1 (some 0)
      (pairRecordPrefix (pairLookSampleSize (some 0)) uniformTape) =
        .ok (some actualPacket) := by
  change pairRankedTester (pairCertifiedRealRadius 1) (evaluated false) onlyMiddle 1 (some 0)
    (pairRecordPrefix 32 uniformTape) = _
  unfold pairRankedTester
  simp [(by decide : 1 ≤ (1 : ℕ) ∧ (1 : ℕ) ≤ 10), (by norm_num : (0 : ℝ) < 1)]
  rw [show evaluated false (some 0) (pairRecordPrefix 32 uniformTape) =
    .ok (candidates false (some 0) (pairRecordPrefix 32 uniformTape)) from rfl]
  rw [show pairEvaluatedRows (evaluated false) = candidates false from rfl]
  dsimp only [pairLookSampleSize]
  have hp : pairRecordPrefix 32
      (pairCheckedPrefixStream (n := pairPositiveSampleSize (0 : Fin 15))
        (pairRecordPrefix 32 uniformTape)) = pairRecordPrefix 32 uniformTape := by
    funext i
    have hi : i.val < pairPositiveSampleSize (0 : Fin 15) := by
      simp [pairPositiveSampleSize]
    simp [pairRecordPrefix,pairCheckedPrefixStream,hi]
  obtain ⟨score,hs⟩ := middle_ranked false
    (pairCheckedPrefixStream (n := pairPositiveSampleSize (0 : Fin 15))
      (pairRecordPrefix 32 uniformTape)) (some 0) (by simp) (first_box _ hp)
  rw [hs]
  rfl

private theorem read_zero {X ε : Type*} (b s : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) :
    pairFallibleReadMore b batch actions ω s 0 = ⟨⟨s,s,0,0,[]⟩,none⟩ := by
  rw [pairFallibleReadMore]
  rfl

private theorem actual_zero_run (actions : PairFallibleActions Word ℕ) (ω : ℕ → Word) :
    pairCertifiedRankedRun (evaluated true) onlyMiddle 1 batch32 actions ω =
      ⟨⟨0,0,0,0,[]⟩,.returned none actualPacket,[none]⟩ := by
  change pairFallibleRunFrom 1 batch32 (pairRankedSourceActions actions)
    (pairRankedTester (pairCertifiedRealRadius 1) (evaluated true) onlyMiddle 1) ω
    (none :: (List.finRange 15).map some) 0 = _
  rw [pairFallibleRunFrom]
  simp [pairLookSampleSize]
  simp only [read_zero,zero_tester,pairFallibleFinish]

private theorem read_one {X ε : Type*} (b s n : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (ω : ℕ → X)
    (hn : 0 < n) (hb : n ≤ batch.size)
    (hf : (pairFallibleStep b actions ω s n).failure = none) :
    pairFallibleReadMore b batch actions ω s n =
      ⟨pairFalliblePhaseState b s n .complete,none⟩ := by
  have hp := pairFallibleStep_complete b actions ω s n hf
  have hfull : pairFallibleStep b actions ω s n =
      ⟨pairFalliblePhaseState b s n .complete,none⟩ := by
    calc
      pairFallibleStep b actions ω s n =
          ⟨(pairFallibleStep b actions ω s n).toPairFallibleState,
            (pairFallibleStep b actions ω s n).failure⟩ := rfl
      _ = _ := by rw [hp,hf]
  rw [pairFallibleReadMore]
  simp only [Nat.ne_of_gt hn,↓reduceDIte,min_eq_left hb,hfull,Nat.sub_self,read_zero]
  simp [pairFallibleReadMerge,pairFallibleMergeState,pairFalliblePhaseState,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated]

private theorem looks_explicit : pairAcquisitionLooks =
    [none,some 0,some 1,some 2,some 3,some 4,some 5,some 6,
      some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14] := by decide

private theorem actual_first_run :
    let run := pairCertifiedRankedRun (evaluated false) onlyMiddle 1 batch32
      pairFallibleNoFault uniformTape
    run.outcome = .returned (some 0) actualPacket ∧ run.readPrefix = 32 ∧
      run.deliveredPrefix = 32 ∧ run.recordCharge = 32 ∧ run.wordCharge = 64 ∧
      run.completedLooks = [none,some 0] := by
  dsimp only
  unfold pairCertifiedRankedRun pairRankedRun pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,pairFallibleStep,pairFallibleNoFault,
    pairRankedSourceActions,pairRankedLiftSource,zero_next_tester_look,first_tester,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,batch32]

-- Actual N0 and N32 runs preserve original candidate index 1 and the same five-byte payload.
example (actions : PairFallibleActions Word ℕ) (ω : ℕ → Word) :
    let run := pairCertifiedRankedRun (evaluated true) onlyMiddle 1 batch32 actions ω
    run.outcome = .returned none ⟨1,[0,4,128,0,16]⟩ ∧
      run.readPrefix = 0 ∧ run.deliveredPrefix = 0 ∧ run.recordCharge = 0 ∧
      run.wordCharge = 0 ∧ run.draws = [] ∧ run.completedLooks = [none] := by
  rw [actual_zero_run]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    let run := pairCertifiedRankedRun (evaluated false) onlyMiddle 1 batch32
      pairFallibleNoFault uniformTape
    run.outcome = .returned (some 0) ⟨1,[0,4,128,0,16]⟩ ∧
      run.readPrefix = 32 ∧ run.deliveredPrefix = 32 ∧ run.recordCharge = 32 ∧
      run.wordCharge = 64 ∧ run.completedLooks = [none,some 0] :=
  actual_first_run

example : pairPayloadDecode 1 [0,4,128,0,16] = some [uniformRow] := by decide

example :
    pairIntegerPrefixBox (pairCertifiedRadius 1) uniformTape (some 0) =
      some (fun _ _ => ⟨-32768,32768⟩) := first_box _ rfl

-- This consumes the combined successful-return theorem, including its actual integer box.
example :
    ∃ (B : PairIntegerBox 1) (score : ℝ),
      pairIntegerPrefixBox (pairCertifiedRadius 1) uniformTape (some 0) = some B ∧
      (∀ k i, (B k i).lower = -32768 ∧ (B k i).upper = 32768) ∧
      pairWitnessPhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) ∧
      pairEligibleCertificate (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1)
        (pairEvaluatedRows (evaluated false)) uniformTape (some 0) actualPacket.index =
          some score ∧ score ≤ 1 ∧
      (pairCertifiedRankedRun (evaluated false) onlyMiddle 1 batch32 pairFallibleNoFault
        uniformTape).wordCharge = 64 := by
  rcases pairCertifiedRankedRun_returned (evaluated false) onlyMiddle 1 batch32
    pairFallibleNoFault uniformTape (some 0) actualPacket actual_first_run.1 with
      ⟨_,_,q,B,score,_,_,_,hB,_,_,_,hphys,hscore,hcut,_,_,_,hwords⟩
  have he : B = pairIntegerZeroBox 1 :=
    Option.some.inj (hB.symm.trans (first_box _ rfl))
  subst B
  refine ⟨_,score,hB,?_,hphys,hscore,?_,?_⟩
  · intro k i
    exact ⟨rfl,rfl⟩
  · simpa using hcut
  · simpa [pairLookSampleSize,pairPositiveSampleSize] using hwords

-- Minimality concerns the original index and the key of candidates at the returned N32 look.
example :
    ∃ item : PairRankedItem ℝ (Fin 3), actualPacket = ⟨item.index,item.payload⟩ ∧
      ∀ other ∈ pairRankedLookItems (pairIntegerDecodeEquiv 1) (pairCertifiedRealRadius 1)
        (pairEvaluatedRows (evaluated false)) onlyMiddle uniformTape (some 0),
        pairRankedKey item ≤ pairRankedKey other :=
  pairCertifiedRankedRun_minimal (evaluated false) onlyMiddle 1 batch32
    pairFallibleNoFault uniformTape (some 0) actualPacket actual_first_run.1

private noncomputable def sourceMoments : Fin 3 → Fin 1 → ℝ :=
  fun k _ => if k.val = 2 then 0 else 1/2
private theorem sourcePhysical (i : Fin 1) :
    pairSpinAdmissible (sourceMoments 0 i) (sourceMoments 1 i) (sourceMoments 2 i) := by
  norm_num [sourceMoments,pairSpinAdmissible]
private theorem sourceRange (k : Fin 3) (i : Fin 1) :
    sourceMoments k i ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
  fin_cases k <;> norm_num [sourceMoments]

-- All 256 integer words and the returned decoded bytes; no radius-domination premise is supplied.
example (η : ℝ) (hη : 0 ≤ η) (actions : PairFallibleActions Word ℕ) :
    (pairRecordIID (pairIntegerDecodeEquiv 1) sourceMoments sourcePhysical)
      {ω : ℕ → BitVec 8 | ∃ (t : Option (Fin 15)) (packet : PairCheckedPacket 3)
        (q : Fin 1 → PairDyadicRow),
        (pairCertifiedRankedRun (evaluated false) onlyMiddle η batch32 actions ω).outcome =
          .returned t packet ∧
        pairPayloadDecode 1 packet.payload = some (List.ofFn q) ∧
        η < 256 * Real.sqrt ((∑ z : BitVec 8,
          (pairIntegerProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) z -
            pairIntegerProbability (fun i => pairDyadicMoment (q i) 0)
              (fun i => pairDyadicMoment (q i) 1) (fun i => pairDyadicMoment (q i) 2) z)^2)/256)} ≤
      (1/40:ℝ≥0∞) := by
  simpa only [pairCertifiedBytesBadReturn,pairCertifiedRankedRun,pairRankedBytesBadReturn,
    pairNormalizedRMS,pairIntegerProbability,pairIntegerRecord_card,pairParityRecordScale,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^(6*1+2) = 256 by norm_num] using
      measure_pairCertifiedBytesBadReturn_le (by decide) sourceMoments sourcePhysical sourceRange
        (evaluated false) onlyMiddle η hη batch32 actions

example (η : ℝ) (actions : PairFallibleActions Word ℕ) :
    MeasurableSet (pairCertifiedBytesBadReturn sourceMoments
      (evaluated false) onlyMiddle η batch32 actions) :=
  measurableSet_pairCertifiedBytesBadReturn _ _ _ _ _ _

#print axioms pairCertifiedRadius_dominates
#print axioms pairCertifiedRadius_hoeffding
#print axioms pairCertifiedCertificate_integerBox
#print axioms pairCertifiedRankedRun_returned
#print axioms pairCertifiedRankedRun_minimal
#print axioms measurableSet_pairCertifiedBytesBadReturn
#print axioms measure_pairCertifiedBytesBadReturn_le
#print axioms actual_radius_half
#print axioms actual_zero_run
#print axioms actual_first_run

end Qatlib.QuantumParameterGeneration
