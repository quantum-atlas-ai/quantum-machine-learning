import QuantumMachineLearning.QuantumParameterGeneration.PairRankedAcquisition

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Qatlib.QuantumParameterGeneration
open scoped ENNReal
open MeasureTheory ProbabilityTheory

private abbrev Word := PairIntegerRecord 1
local instance r24RankedAcquisitionBitVecMeasurableSpace (n : ℕ) : MeasurableSpace (BitVec n) := ⊤
local instance r24RankedAcquisitionBitVecMeasurableSingleton (n : ℕ) : MeasurableSingletonClass (BitVec n) := ⟨fun _ => trivial⟩
private def integerDecode := pairIntegerDecodeEquiv 1
private def uniformRow : PairDyadicRow := ⟨1024,1024,1024,1024,by decide⟩
private def boundaryRow : PairDyadicRow := ⟨2048,1024,1024,0,by decide⟩
private def batch32 : PairAcquisitionBatch := ⟨32,by decide,by decide⟩
private def batch65536 : PairAcquisitionBatch := ⟨65536,by decide,by decide⟩

private def candidates : PairOptionalPrefixRows Word (Fin 1) 3 :=
  fun _ _ j => if j.val = 0 then none
    else if j.val = 1 then some (fun _ => uniformRow)
    else some (fun _ => boundaryRow)
private def evaluated : PairEvaluatedPrefixRows Word (Fin 1) 3 ℕ :=
  fun t v => .ok (candidates t v)
private def onlyMiddle (j : Fin 3) : Bool := decide (j.val = 1)

private theorem middle_fit (ω : ℕ → Word) (k : Fin 3) :
    pairPrefixFit (pairEligibleFits candidates) k ω none 1 = fun _ => 0 := by
  funext i
  change pairDyadicMoment uniformRow k = 0
  fin_cases k <;> norm_num [pairDyadicMoment,uniformRow]

private theorem middle_eligible (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    pairEligibleAt integerDecode r candidates 1 ω none 1 := by
  refine ⟨pairPrefixCombinedScore integerDecode r (pairEligibleFits candidates) ω none 1,
    (pairEligibleCertificate_eq_some _ _ _ _ _ _ _).mpr ?_,?_⟩
  · refine ⟨?_,rfl,?_,?_,rfl⟩
    · intro k i
      norm_num [pairEligibleRawLower,pairEligibleRawUpper]
    · intro k i
      norm_num [pairEligibleGridLower,pairEligibleGridUpper,pairScheduledLower,pairScheduledUpper]
    · intro i
      refine ⟨(0,0,0),?_⟩
      norm_num [pairEligibleGridLower,pairEligibleGridUpper,pairScheduledLower,pairScheduledUpper,
        pairPhysicalBox,pairSpinAdmissible]
  · unfold pairPrefixCombinedScore pairCombinedBound
    rw [middle_fit ω 0,middle_fit ω 1,middle_fit ω 2]
    apply le_trans (min_le_right _ _)
    apply le_trans (min_le_left _ _)
    norm_num [pairScheduledLower,pairScheduledUpper,pairBoxExpansionBound,pairExpansionBound,
      pairFitEnergy,pairBoxH,pairBoxLinearLo,pairBoxLinearHi,pairBoxD]

private def uniformRaw : List PairPayloadByte := [0,4,128,0,16]
private def actualPacket : PairCheckedPacket 3 := ⟨1,uniformRaw⟩
private theorem uniform_bytes : pairPayloadBytes [uniformRow] = uniformRaw := by
  apply (pairPayloadBytes_eq_iff _ _).mpr
  constructor <;> decide

private theorem middle_ranked (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    ∃ score, pairRankedLookChoose integerDecode r candidates onlyMiddle 1 ω none =
      some ⟨1,score,uniformRaw,1⟩ := by
  rcases middle_eligible r ω with ⟨score,hs,hcut⟩
  have hi : pairRankedLookItems integerDecode r candidates onlyMiddle ω none =
      [⟨1,score,uniformRaw,1⟩] := by
    unfold pairRankedLookItems pairRankedItems
    have hf : List.finRange 3 = [0,1,2] := by decide
    rw [hf]
    simp [List.filterMap,onlyMiddle,pairRankedRowsItem,pairEligibleRowsAt,candidates,hs,
      List.ofFn_succ,uniform_bytes]
  refine ⟨score,?_⟩
  unfold pairRankedLookChoose
  rw [hi]
  norm_num only [one_pow] at hcut
  simp [pairRankedChoose,pairRankedBest,List.argmin,List.argAux,hcut]

private theorem zero_tester (r : Fin 15 → ℝ) (v : Fin 0 → Word) :
    pairRankedTester r evaluated onlyMiddle 1 none v = .ok (some actualPacket) := by
  have hb : 1 ≤ (1:ℕ) ∧ 1 ≤ (10:ℕ) := by decide
  have hη : 0 < (1:ℝ) := by norm_num
  unfold pairRankedTester
  simp [hb, hη]
  rw [show evaluated none v = .ok (candidates none v) from rfl]
  rw [show pairEvaluatedRows evaluated = candidates from rfl]
  dsimp only [pairLookSampleSize]
  obtain ⟨score,hs⟩ := middle_ranked r (pairCheckedPrefixStream v)
  dsimp only [integerDecode] at hs
  rw [hs]
  rfl

private theorem read_zero {X ε : Type*} (b s : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) :
    pairFallibleReadMore b batch actions ω s 0 = ⟨⟨s,s,0,0,[]⟩,none⟩ := by
  rw [pairFallibleReadMore]
  rfl

private theorem actual_zero_run (r : Fin 15 → ℝ) (actions : PairFallibleActions Word ℕ)
    (ω : ℕ → Word) :
    pairRankedRun r evaluated onlyMiddle 1 batch32 actions ω =
      ⟨⟨0,0,0,0,[]⟩,.returned none actualPacket,[none]⟩ := by
  change pairFallibleRunFrom 1 batch32 (pairRankedSourceActions actions)
    (pairRankedTester r evaluated onlyMiddle 1) ω (none :: (List.finRange 15).map some) 0 = _
  rw [pairFallibleRunFrom]
  simp [pairLookSampleSize]
  simp only [read_zero,zero_tester,pairFallibleFinish]

-- The original Fin 3 index 1 survives a singleton allowed-policy restriction.
example (r : Fin 15 → ℝ) (actions : PairFallibleActions Word ℕ) (ω : ℕ → Word) :
    (pairRankedRun r evaluated onlyMiddle 1 batch32 actions ω).outcome =
      .returned none ⟨1,[0,4,128,0,16]⟩ := by
  rw [actual_zero_run]
  rfl

example : pairPayloadDecode 1 [0,4,128,0,16] = some [uniformRow] := by decide

example (r : Fin 15 → ℝ) (actions : PairFallibleActions Word ℕ) (ω : ℕ → Word) :
    let run := pairRankedRun r evaluated onlyMiddle 1 batch32 actions ω
    run.readPrefix = 0 ∧ run.deliveredPrefix = 0 ∧ run.recordCharge = 0 ∧
      run.wordCharge = 0 ∧ run.draws = [] ∧ run.completedLooks = [none] := by
  rw [actual_zero_run]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem zero_error {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (err : PairRankedError ε)
    (h : pairRankedTester r rows allowed η none (pairRecordPrefix 0 ω) = .error err) :
    pairRankedRun r rows allowed η batch actions ω =
      ⟨⟨0,0,0,0,[]⟩,.testError none err,[]⟩ := by
  change pairFallibleRunFrom b batch (pairRankedSourceActions actions)
    (pairRankedTester r rows allowed η) ω (none :: (List.finRange 15).map some) 0 = _
  rw [pairFallibleRunFrom]
  simp [pairLookSampleSize]
  simp only [read_zero,h,pairFallibleFinish]

example (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord 0) (Fin 0) 1 ℕ)
    (ω : ℕ → PairIntegerRecord 0) :
    (pairRankedRun r rows (fun _ => true) 1 batch32 pairFallibleNoFault ω).outcome =
      .testError none .invalidBlocks := by
  rw [zero_error r rows (fun _ => true) 1 batch32 pairFallibleNoFault ω .invalidBlocks
    (pairRankedTester_invalidBlocks r rows (fun _ => true) 1 (by decide) none _)]

example (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord 11) (Fin 11) 1 ℕ)
    (ω : ℕ → PairIntegerRecord 11) :
    (pairRankedRun r rows (fun _ => true) 1 batch32 pairFallibleNoFault ω).outcome =
      .testError none .invalidBlocks := by
  rw [zero_error r rows (fun _ => true) 1 batch32 pairFallibleNoFault ω .invalidBlocks
    (pairRankedTester_invalidBlocks r rows (fun _ => true) 1 (by decide) none _)]

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    (pairRankedRun r evaluated onlyMiddle 0 batch32 pairFallibleNoFault ω).outcome =
      .testError none .invalidTolerance := by
  rw [zero_error r evaluated onlyMiddle 0 batch32 pairFallibleNoFault ω .invalidTolerance
    (pairRankedTester_invalidTolerance r evaluated onlyMiddle 0 (by decide) (by norm_num) none _)]

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    (pairRankedRun r evaluated onlyMiddle (-1) batch32 pairFallibleNoFault ω).outcome =
      .testError none .invalidTolerance := by
  rw [zero_error r evaluated onlyMiddle (-1) batch32 pairFallibleNoFault ω .invalidTolerance
    (pairRankedTester_invalidTolerance r evaluated onlyMiddle (-1) (by decide) (by norm_num) none _)]

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    let rows : PairEvaluatedPrefixRows Word (Fin 1) 3 ℕ := fun _ _ => .error 811
    let run := pairRankedRun r rows onlyMiddle 1 batch32 pairFallibleNoFault ω
    run.outcome = .testError none (.evaluationFailure 811) ∧
      run.recordCharge = 0 ∧ run.wordCharge = 0 := by
  dsimp only
  rw [zero_error r (fun _ _ => .error 811) onlyMiddle 1 batch32 pairFallibleNoFault ω
    (.evaluationFailure 811)
    (pairRankedTester_evaluation_error r (fun _ _ => .error 811) onlyMiddle 1
      (by decide) (by norm_num) none _ 811 rfl)]
  exact ⟨rfl,rfl,rfl⟩

private def absent : PairEvaluatedPrefixRows Word (Fin 1) 3 ℕ :=
  fun _ _ => .ok (fun _ => none)
private theorem absent_tester (r : Fin 15 → ℝ) (t : Option (Fin 15))
    (v : Fin (pairLookSampleSize t) → Word) :
    pairRankedTester r absent onlyMiddle 1 t v = .ok none := by
  simp [pairRankedTester,absent,pairRankedLookChoose,pairRankedLookItems,pairRankedItems,
    pairRankedRowsItem,pairEligibleRowsAt,pairEvaluatedRows,pairRankedChoose,pairRankedBest]

-- Successful evaluation of missing rows is continuation, not an evaluation error.
example (r : Fin 15 → ℝ) (v : Fin 0 → Word) :
    pairRankedTester r absent onlyMiddle 1 none v = .ok none :=
  absent_tester r none v

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    let run := pairRankedRun r absent onlyMiddle 1 batch65536 pairFallibleNoFault ω
    run.outcome = .abstained ∧ run.readPrefix = 524288 ∧ run.deliveredPrefix = 524288 ∧
      run.recordCharge = 524288 ∧ run.wordCharge = 1048576 ∧
      run.completedLooks = pairAcquisitionLooks := by
  have ht : pairRankedTester r absent onlyMiddle 1 =
      fun _ _ => .ok (none : Option (PairCheckedPacket 3)) := by
    funext t v
    exact absent_tester r t v
  have ha : pairRankedSourceActions (pairFallibleNoFault : PairFallibleActions Word ℕ) =
      pairFallibleNoFault := rfl
  simpa [pairRankedRun,ha,ht] using
    pairFallibleRun_noFault_next (X := Word) (ε := PairRankedError ℕ)
      (A := PairCheckedPacket 3) 1 batch65536 ω

private theorem looks_explicit : pairAcquisitionLooks =
    [none,some 0,some 1,some 2,some 3,some 4,some 5,some 6,
      some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14] := by decide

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

private theorem read_fault {X ε : Type*} (b s n : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (ω : ℕ → X)
    (hn : 0 < n) (hb : n ≤ batch.size)
    (hf : (pairFallibleStep b actions ω s n).failure ≠ none) :
    pairFallibleReadMore b batch actions ω s n = pairFallibleStep b actions ω s n := by
  rw [pairFallibleReadMore]
  simp only [Nat.ne_of_gt hn,↓reduceDIte,min_eq_left hb]
  cases he : (pairFallibleStep b actions ω s n).failure with
  | none => exact False.elim (hf he)
  | some _ => rfl

private def lateEvaluation : PairEvaluatedPrefixRows Word (Fin 1) 3 ℕ :=
  fun t _ => if pairLookSampleSize t = 64 then .error 919 else .ok (fun _ => none)
private theorem late_tester (r : Fin 15 → ℝ) (t : Option (Fin 15))
    (v : Fin (pairLookSampleSize t) → Word) :
    pairRankedTester r lateEvaluation onlyMiddle 1 t v =
      if pairLookSampleSize t = 64 then .error (.evaluationFailure 919) else .ok none := by
  by_cases h : pairLookSampleSize t = 64
  · simp [pairRankedTester,lateEvaluation,h]
  · simp [pairRankedTester,lateEvaluation,h,pairRankedLookChoose,pairRankedLookItems,
      pairRankedItems,pairRankedRowsItem,pairEligibleRowsAt,pairEvaluatedRows,
      pairRankedChoose,pairRankedBest]

-- Two actual batches completed before the candidate evaluator raised its original error.
example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    let run := pairRankedRun r lateEvaluation onlyMiddle 1 batch32 pairFallibleNoFault ω
    run.outcome = .testError (some 1) (.evaluationFailure 919) ∧
      run.readPrefix = 64 ∧ run.deliveredPrefix = 64 ∧ run.recordCharge = 64 ∧
      run.wordCharge = 128 ∧ run.completedLooks = [none,some 0] := by
  dsimp only
  unfold pairRankedRun pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,pairFallibleStep,pairFallibleNoFault,
    pairRankedSourceActions,pairRankedLiftSource,late_tester,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,batch32]

private def stageFault (stage : PairFallibleReadStage) : PairFallibleActions Word ℕ :=
  { beforeCharge := fun s _ => if s = 32 ∧ stage = .beforeCharge then .error 501 else .ok ()
    encode := fun s _ _ => if s = 32 ∧ stage = .afterCharge then .error 502 else .ok ()
    incorporate := fun s _ _ => if s = 32 ∧ stage = .afterDelivery then .error 503 else .ok () }
private theorem lifted_fault_read (stage : PairFallibleReadStage) (ω : ℕ → Word) :
    pairFallibleReadMore 1 batch32 (pairRankedSourceActions (stageFault stage)) ω 32 32 =
      pairFallibleStep 1 (pairRankedSourceActions (stageFault stage)) ω 32 32 := by
  apply read_fault _ _ _ _ _ _ (by decide) (by decide)
  cases stage <;> simp [pairFallibleStep,stageFault,pairRankedSourceActions,pairRankedLiftSource]

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    let run := pairRankedRun r absent onlyMiddle 1 batch32 (stageFault .beforeCharge) ω
    run.outcome = .drawError .beforeCharge (some 1) (.sourceFailure 501) ∧
      run.readPrefix = 32 ∧ run.deliveredPrefix = 32 ∧ run.recordCharge = 32 ∧
      run.wordCharge = 64 ∧ run.completedLooks = [none,some 0] := by
  have hr := lifted_fault_read .beforeCharge ω
  norm_num [pairFallibleStep,stageFault,batch32,pairRankedSourceActions,pairRankedLiftSource] at hr
  dsimp only
  unfold pairRankedRun pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,hr,pairFallibleStep,
    pairRankedSourceActions,pairRankedLiftSource,absent_tester,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,batch32,stageFault]

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    let run := pairRankedRun r absent onlyMiddle 1 batch32 (stageFault .afterCharge) ω
    run.outcome = .drawError .afterCharge (some 1) (.sourceFailure 502) ∧
      run.readPrefix = 32 ∧ run.deliveredPrefix = 32 ∧ run.recordCharge = 64 ∧
      run.wordCharge = 128 ∧ run.completedLooks = [none,some 0] := by
  have hr := lifted_fault_read .afterCharge ω
  norm_num [pairFallibleStep,stageFault,batch32,pairRankedSourceActions,pairRankedLiftSource] at hr
  dsimp only
  unfold pairRankedRun pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,hr,pairFallibleStep,
    pairRankedSourceActions,pairRankedLiftSource,absent_tester,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,batch32,stageFault]

example (r : Fin 15 → ℝ) (ω : ℕ → Word) :
    let run := pairRankedRun r absent onlyMiddle 1 batch32 (stageFault .afterDelivery) ω
    run.outcome = .drawError .afterDelivery (some 1) (.sourceFailure 503) ∧
      run.readPrefix = 32 ∧ run.deliveredPrefix = 64 ∧ run.recordCharge = 64 ∧
      run.wordCharge = 128 ∧ run.completedLooks = [none,some 0] := by
  have hr := lifted_fault_read .afterDelivery ω
  norm_num [pairFallibleStep,stageFault,batch32,pairRankedSourceActions,pairRankedLiftSource] at hr
  dsimp only
  unfold pairRankedRun pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,hr,pairFallibleStep,
    pairRankedSourceActions,pairRankedLiftSource,absent_tester,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,batch32,stageFault]

private noncomputable def sourceMoments : Fin 3 → Fin 1 → ℝ :=
  fun k _ => if k.val = 2 then 0 else 1/2
private theorem sourcePhysical (i : Fin 1) :
    pairSpinAdmissible (sourceMoments 0 i) (sourceMoments 1 i) (sourceMoments 2 i) := by
  norm_num [sourceMoments,pairSpinAdmissible]
private theorem sourceRange (k : Fin 3) (i : Fin 1) :
    sourceMoments k i ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
  fin_cases k <;> norm_num [sourceMoments]
private noncomputable def exactRadius (t : Fin 15) : ℝ :=
  Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin 1)) / pairPositiveSampleSize t)

-- Actual decoded bytes; the source has one physical block and all 256 integer words.
example (η : ℝ) (hη : 0 ≤ η) (actions : PairFallibleActions Word ℕ) :
    (pairRecordIID integerDecode sourceMoments sourcePhysical)
      {ω : ℕ → BitVec 8 | ∃ (t : Option (Fin 15)) (packet : PairCheckedPacket 3)
        (q : Fin 1 → PairDyadicRow),
        (pairRankedRun exactRadius evaluated onlyMiddle η batch32 actions ω).outcome = .returned t packet ∧
        pairPayloadDecode 1 packet.payload = some (List.ofFn q) ∧
        η < 256 * Real.sqrt ((∑ z : BitVec 8,
          (pairIntegerProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) z -
            pairIntegerProbability (fun i => pairDyadicMoment (q i) 0)
              (fun i => pairDyadicMoment (q i) 1) (fun i => pairDyadicMoment (q i) 2) z)^2)/256)} ≤
      (1/40:ℝ≥0∞) := by
  simpa only [pairRankedBytesBadReturn,pairNormalizedRMS,pairIntegerProbability,
    integerDecode,pairIntegerRecord_card,pairParityRecordScale,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^(6*1+2) = 256 by norm_num] using
      measure_pairRankedBytesBadReturn_le sourceMoments sourcePhysical sourceRange
        exactRadius (fun _ => le_rfl) evaluated onlyMiddle η hη batch32 actions

example (η : ℝ) (actions : PairFallibleActions Word ℕ) :
    MeasurableSet (pairRankedBytesBadReturn sourceMoments exactRadius evaluated onlyMiddle η batch32 actions) :=
  measurableSet_pairRankedBytesBadReturn _ _ _ _ _ _ _

example (actions : PairFallibleActions Word ℕ) (packet : PairCheckedPacket 3) (t : Option (Fin 15)) :
    MeasurableSet {ω : ℕ → Word |
      (pairRankedRun exactRadius evaluated onlyMiddle 1 batch32 actions ω).outcome = .returned t packet} :=
  measurableSet_pairRankedRun_returned _ _ _ _ _ _ _ _

example (η : ℝ) (actions : PairFallibleActions Word ℕ) (ω ω' : ℕ → Word)
    (h : ∀ z < 32, ω z = ω' z) (packet : PairCheckedPacket 3) :
    (pairRankedRun exactRadius evaluated onlyMiddle η batch32 actions ω).outcome = .returned (some 0) packet ↔
      (pairRankedRun exactRadius evaluated onlyMiddle η batch32 actions ω').outcome = .returned (some 0) packet :=
  pairRankedRun_returned_prefix _ _ _ _ _ _ (some 0) packet ω ω' h

-- N0's actual byte return is independent of all source records, even with failing actions.
example (actions : PairFallibleActions Word ℕ) (ω : ℕ → Word) :
    (pairRankedRun exactRadius evaluated onlyMiddle 1 batch32 actions ω).outcome =
      .returned none actualPacket := by
  rw [actual_zero_run]

example (η : ℝ) (actions : PairFallibleActions Word ℕ) (ω : ℕ → Word)
    (t : Option (Fin 15)) (packet : PairCheckedPacket 3)
    (h : (pairRankedRun exactRadius evaluated onlyMiddle η batch32 actions ω).outcome = .returned t packet) :
    ∃ item : PairRankedItem ℝ (Fin 3), packet = ⟨item.index,item.payload⟩ ∧
      ∀ other ∈ pairRankedLookItems integerDecode exactRadius (pairEvaluatedRows evaluated)
        onlyMiddle ω t, pairRankedKey item ≤ pairRankedKey other :=
  pairRankedRun_minimal _ _ _ _ _ _ _ _ _ h

example (η : ℝ) (actions : PairFallibleActions Word ℕ) (ω : ℕ → Word)
    (t : Option (Fin 15)) (packet : PairCheckedPacket 3)
    (h : (pairRankedRun exactRadius evaluated onlyMiddle η batch32 actions ω).outcome = .returned t packet) :
    ∃ q : Fin 1 → PairDyadicRow,
      pairPayloadDecode 1 packet.payload = some (List.ofFn q) ∧
      (∀ z : Word, 0 ≤ pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) ∧
      (∑ z : Word, pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) = 1 :=
  pairRankedRun_payload_law _ _ _ _ _ _ _ _ _ h

#print axioms pairRankedTester_evaluation_error
#print axioms pairRankedRun_selected
#print axioms pairRankedRun_returned
#print axioms pairRankedRun_minimal
#print axioms pairRankedRun_payload_law
#print axioms pairRankedBytesBadReturn_eq
#print axioms measure_pairRankedBytesBadReturn_le
#print axioms pairRankedRun_returned_prefix
#print axioms measurableSet_pairRankedRun_returned
#print axioms measurableSet_pairRankedBytesBadReturn

end Qatlib.QuantumParameterGeneration
