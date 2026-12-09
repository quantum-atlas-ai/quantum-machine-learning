import QuantumMachineLearning.QuantumParameterGeneration.PairFallibleAcquisition
import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Qatlib.QuantumParameterGeneration

private abbrev Word := PairIntegerRecord 1
private def batch32 : PairAcquisitionBatch := ⟨32,by decide,by decide⟩
private def batch65536 : PairAcquisitionBatch := ⟨65536,by decide,by decide⟩

private theorem looks_explicit : pairAcquisitionLooks =
    [none,some 0,some 1,some 2,some 3,some 4,some 5,some 6,
      some 7,some 8,some 9,some 10,some 11,some 12,some 13,some 14] := by decide

private theorem read_zero {X ε : Type*} (b s : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) :
    pairFallibleReadMore b batch actions ω s 0 = ⟨⟨s,s,0,0,[]⟩,none⟩ := by
  rw [pairFallibleReadMore]
  rfl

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

private def stageFault (stage : PairFallibleReadStage) : PairFallibleActions Word ℕ :=
  { beforeCharge := fun s _ => if s = 32 ∧ stage = .beforeCharge then .error 501 else .ok ()
    encode := fun s _ _ => if s = 32 ∧ stage = .afterCharge then .error 502 else .ok ()
    incorporate := fun s _ _ => if s = 32 ∧ stage = .afterDelivery then .error 503 else .ok () }

private def firstWord : PairFallibleTester Word ℕ ℕ :=
  fun t v => if h : 0 < pairLookSampleSize t then
    if v ⟨0,h⟩ = 1#8 then .ok (some 37) else .error 61
  else .ok none

private def at64 : PairFallibleTester Word ℕ ℕ :=
  fun t _ => if pairLookSampleSize t = 64 then .ok (some 64) else .ok none

private def testError64 : PairFallibleTester Word ℕ ℕ :=
  fun t _ => if pairLookSampleSize t = 64 then .error 909 else .ok none

private def dataError : PairFallibleActions Word ℕ :=
  { beforeCharge := fun _ _ => .ok ()
    encode := fun s n v => if h : 0 < s+n then
      if v ⟨0,h⟩ = 0#8 then .error 701 else .error 702
      else .error 703
    incorporate := fun _ _ _ => .ok () }


private theorem stage_fault_read (stage : PairFallibleReadStage) (ω : ℕ → Word) :
    pairFallibleReadMore 1 batch32 (stageFault stage) ω 32 32 =
      pairFallibleStep 1 (stageFault stage) ω 32 32 := by
  apply read_fault _ _ _ _ _ _ (by decide) (by decide)
  cases stage <;> simp [pairFallibleStep,stageFault]

private theorem data_read (ω : ℕ → Word) :
    pairFallibleReadMore 1 batch32 dataError ω 0 32 = pairFallibleStep 1 dataError ω 0 32 := by
  apply read_fault _ _ _ _ _ _ (by decide) (by decide)
  by_cases hw : ω 0 = 0#8 <;> simp [pairFallibleStep,dataError,pairRecordPrefix,hw]

private theorem early_actual :
    let r := pairFallibleRun 1 batch32 (stageFault .afterCharge) firstWord (fun _ => 1#8)
    r.outcome = .returned (some 0) 37 ∧ r.readPrefix = 32 ∧ r.deliveredPrefix = 32 ∧
      r.recordCharge = 32 ∧ r.wordCharge = 64 ∧
      r.draws = [⟨0,32,.complete⟩] ∧ r.completedLooks = [none,some 0] := by
  dsimp only
  unfold pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,read_fault,stage_fault_read,data_read,pairFallibleStep,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,pairRecordPrefix,batch32,stageFault,firstWord]

-- The potential failure at start=32 is never reached after this actual early return.
example :
    let r := pairFallibleRun 1 batch32 (stageFault .afterCharge) firstWord (fun _ => 1#8)
    r.outcome = .returned (some 0) 37 ∧ r.recordCharge = 32 ∧ r.wordCharge = 64 := by
  exact ⟨early_actual.1,early_actual.2.2.2.1,early_actual.2.2.2.2.1⟩

-- Failed before the charge point: the second 32-record batch is not billed.
example :
    let r := pairFallibleRun 1 batch32 (stageFault .beforeCharge) at64 (fun _ => 1#8)
    r.outcome = .drawError .beforeCharge (some 1) 501 ∧
      r.readPrefix = 32 ∧ r.deliveredPrefix = 32 ∧ r.recordCharge = 32 ∧ r.wordCharge = 64 ∧
      r.draws = [⟨0,32,.complete⟩,⟨32,32,.beforeCharge⟩] ∧ r.completedLooks = [none,some 0] := by
  have hr := stage_fault_read .beforeCharge (fun _ => 1#8)
  norm_num [pairFallibleStep,stageFault,batch32] at hr
  dsimp only
  unfold pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,hr,pairFallibleStep,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,pairRecordPrefix,batch32,stageFault,at64]

-- Charged, then encoding failed: neither delivery nor incorporation reaches 64.
example :
    let r := pairFallibleRun 1 batch32 (stageFault .afterCharge) at64 (fun _ => 1#8)
    r.outcome = .drawError .afterCharge (some 1) 502 ∧
      r.readPrefix = 32 ∧ r.deliveredPrefix = 32 ∧ r.recordCharge = 64 ∧ r.wordCharge = 128 ∧
      r.draws = [⟨0,32,.complete⟩,⟨32,32,.afterCharge⟩] ∧ r.completedLooks = [none,some 0] := by
  have hr := stage_fault_read .afterCharge (fun _ => 1#8)
  norm_num [pairFallibleStep,stageFault,batch32] at hr
  dsimp only
  unfold pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,hr,pairFallibleStep,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,pairRecordPrefix,batch32,stageFault,at64]

-- Complete records were delivered; the learner update failed before committing the batch.
example :
    let r := pairFallibleRun 1 batch32 (stageFault .afterDelivery) at64 (fun _ => 1#8)
    r.outcome = .drawError .afterDelivery (some 1) 503 ∧
      r.readPrefix = 32 ∧ r.deliveredPrefix = 64 ∧ r.recordCharge = 64 ∧ r.wordCharge = 128 ∧
      r.draws = [⟨0,32,.complete⟩,⟨32,32,.afterDelivery⟩] ∧ r.completedLooks = [none,some 0] := by
  have hr := stage_fault_read .afterDelivery (fun _ => 1#8)
  norm_num [pairFallibleStep,stageFault,batch32] at hr
  dsimp only
  unfold pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,hr,pairFallibleStep,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,pairRecordPrefix,batch32,stageFault,at64]

-- Except.error preserves its value and does not become ok none / cap abstention.
example :
    let r := pairFallibleRun 1 batch32 pairFallibleNoFault testError64 (fun _ => 1#8)
    r.outcome = .testError (some 1) 909 ∧ r.readPrefix = 64 ∧ r.deliveredPrefix = 64 ∧
      r.recordCharge = 64 ∧ r.wordCharge = 128 ∧ r.completedLooks = [none,some 0] := by
  dsimp only
  unfold pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,read_one,read_fault,stage_fault_read,data_read,pairFallibleStep,pairFallibleNoFault,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,pairRecordPrefix,batch32,testError64]

private theorem data_error_actual (word : Word) :
    let r := pairFallibleRun 1 batch32 dataError at64 (fun _ => word)
    r.outcome = .drawError .afterCharge (some 0) (if word = 0#8 then 701 else 702) ∧
      r.readPrefix = 0 ∧ r.deliveredPrefix = 0 ∧ r.recordCharge = 32 ∧ r.wordCharge = 64 := by
  have hr : pairFallibleReadMore 1 batch32 dataError (fun _ => word) 0 32 =
      ⟨pairFalliblePhaseState 1 0 32 .afterCharge,
        some (.afterCharge, if word = 0#8 then 701 else 702)⟩ := by
    rw [data_read]
    by_cases hw : word = 0#8 <;> simp [pairFallibleStep,dataError,pairRecordPrefix,hw]
  dsimp only
  unfold pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,hr,
    pairFalliblePhaseState,pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinish,
    PairFallibleDraw.paid,PairFallibleDraw.delivered,PairFallibleDraw.incorporated,
    pairLookSampleSize,pairPositiveSampleSize,at64]

-- Both have incorporated prefix zero, yet inspection of paid-but-undelivered data differs.
example :
    (pairFallibleRun 1 batch32 dataError at64 (fun _ => 0#8)).readPrefix = 0 ∧
    (pairFallibleRun 1 batch32 dataError at64 (fun _ => 1#8)).readPrefix = 0 ∧
    (pairFallibleRun 1 batch32 dataError at64 (fun _ => 0#8)).outcome ≠
      (pairFallibleRun 1 batch32 dataError at64 (fun _ => 1#8)).outcome := by
  refine ⟨(data_error_actual (0#8)).2.1,(data_error_actual (1#8)).2.1,?_⟩
  rw [(data_error_actual (0#8)).1,(data_error_actual (1#8)).1]
  decide

-- Agreement only on an incorporated prefix is therefore not a valid causality condition.
example : (∀ z < (pairFallibleRun 1 batch32 dataError at64 (fun _ => 0#8)).readPrefix,
    (0#8 : Word) = 1#8) := by
  rw [(data_error_actual (0#8)).2.1]
  simp

-- Changing records after the actual charged prefix leaves all state and traces unchanged.
example :
    pairFallibleRun 1 batch32 (stageFault .afterCharge) firstWord
      (fun z => if z < 32 then 1#8 else 255#8) =
    pairFallibleRun 1 batch32 (stageFault .afterCharge) firstWord (fun _ => 1#8) := by
  symm
  apply pairFallibleRun_prefix_congr
  intro z hz
  rw [early_actual.2.2.2.1] at hz
  simp [hz]

example :
    let r := pairFallibleRun 10 batch65536 (pairFallibleNoFault : PairFallibleActions (BitVec 62) ℕ)
      (fun _ _ => .ok (none : Option ℕ)) (fun _ => 0#62)
    r.outcome = .abstained ∧ r.readPrefix = 524288 ∧ r.deliveredPrefix = 524288 ∧
      r.recordCharge = 524288 ∧ r.wordCharge = 5767168 ∧ r.completedLooks = pairAcquisitionLooks := by
  exact pairFallibleRun_noFault_next 10 batch65536 (fun _ => 0#62)

-- The maximum draw size requires two real loop iterations to complete this request.
example (ω : ℕ → BitVec 62) :
    (pairFallibleReadMore 10 batch65536 (pairFallibleNoFault : PairFallibleActions (BitVec 62) ℕ)
      ω 0 131072).recordCharge = 131072 :=
  (pairFallibleReadMore_noFault_counters 10 0 131072 batch65536 ω).2.2

-- N0 returns before calling even a before-charge action that would always fail.
example :
    let actions : PairFallibleActions Word ℕ :=
      ⟨fun _ _ => .error 999,fun _ _ _ => .error 998,fun _ _ _ => .error 997⟩
    let r := pairFallibleRun 1 batch32 actions (fun _ _ => .ok (some (7:ℕ))) (fun _ => 0#8)
    r.outcome = .returned none 7 ∧ r.recordCharge = 0 ∧ r.wordCharge = 0 ∧ r.draws = [] := by
  dsimp only
  unfold pairFallibleRun
  rw [looks_explicit]
  norm_num [pairFallibleRunFrom,read_zero,pairFallibleFinish,pairLookSampleSize]

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).wordCharge =
      (blocks+1)*(pairFallibleRun blocks batch actions tester ω).recordCharge :=
  pairFallibleRun_words _ _ _ _ _

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).readPrefix ≤
        (pairFallibleRun blocks batch actions tester ω).deliveredPrefix ∧
      (pairFallibleRun blocks batch actions tester ω).deliveredPrefix ≤
        (pairFallibleRun blocks batch actions tester ω).recordCharge :=
  ⟨(pairFallibleRun_prefix_bounds _ _ _ _ _).1,(pairFallibleRun_prefix_bounds _ _ _ _ _).2.1⟩

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).recordCharge -
        (pairFallibleRun blocks batch actions tester ω).readPrefix ≤ batch.size ∧ batch.size ≤ 65536 :=
  pairFallibleRun_one_batch_gap _ _ _ _ _

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) (value : A)
    (h : (pairFallibleRun blocks batch actions tester ω).outcome = .returned t value) :
    tester t (pairRecordPrefix (pairLookSampleSize t) ω) = .ok (some value) ∧
      (pairFallibleRun blocks batch actions tester ω).readPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).deliveredPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).recordCharge = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).wordCharge = (blocks+1)*pairLookSampleSize t :=
  pairFallibleRun_returned _ _ _ _ _ _ _ h

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) (err : ε)
    (h : (pairFallibleRun blocks batch actions tester ω).outcome = .testError t err) :
    tester t (pairRecordPrefix (pairLookSampleSize t) ω) = .error err ∧
      (pairFallibleRun blocks batch actions tester ω).readPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).deliveredPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).recordCharge = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).wordCharge = (blocks+1)*pairLookSampleSize t :=
  pairFallibleRun_testError _ _ _ _ _ _ _ h

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) (value : A)
    (h : (pairFallibleRun blocks batch actions tester ω).outcome = .returned t value) :
    ∃ before after, pairAcquisitionLooks = before ++ t::after ∧
      (pairFallibleRun blocks batch actions tester ω).completedLooks = before ++ [t] ∧
      ∀ u ∈ before, tester u (pairRecordPrefix (pairLookSampleSize u) ω) = .ok none :=
  pairFallibleRun_first _ _ _ _ _ _ _ h

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A)
    (ω ω' : ℕ → X)
    (h : ∀ z < (pairFallibleRun blocks batch actions tester ω).recordCharge, ω z = ω' z) :
    pairFallibleRun blocks batch actions tester ω = pairFallibleRun blocks batch actions tester ω' :=
  pairFallibleRun_prefix_congr _ _ _ _ _ _ h

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).recordCharge ≤ 524288 :=
  pairFallibleRun_cap _ _ _ _ _

example {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) :
    (pairFallibleRun blocks batch actions tester ω).outcome ≠ .scheduleError t :=
  pairFallibleRun_no_schedule_error _ _ _ _ _ _

#print axioms pairFallibleRun_ledger
#print axioms pairFallibleRun_one_batch_gap
#print axioms pairFallibleRun_returned
#print axioms pairFallibleRun_testError
#print axioms pairFallibleRun_first
#print axioms pairFallibleRun_prefix_congr
#print axioms pairFallibleRun_congr_cap
#print axioms pairFallibleRun_cap
#print axioms pairFallibleRun_no_schedule_error
#print axioms pairFallibleRun_noFault_next

end Qatlib.QuantumParameterGeneration
