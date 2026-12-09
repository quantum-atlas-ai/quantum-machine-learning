import QuantumMachineLearning.QuantumParameterGeneration.PairAcquisitionTrace
import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Qatlib.QuantumParameterGeneration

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

private def batch16 : PairAcquisitionBatch := ⟨16, by decide, by decide⟩
private def batch65536 : PairAcquisitionBatch := ⟨65536, by decide, by decide⟩

private def never {X : Type*} : PairAcquisitionTester X ℕ := fun _ _ => .next
private def immediate {X : Type*} : PairAcquisitionTester X ℕ := fun _ _ => .returned 7

private def firstWord : PairAcquisitionTester (BitVec 8) ℕ :=
  fun t v => if h : 0 < pairLookSampleSize t then
    if v ⟨0,h⟩ = 1#8 then .returned 37 else .next
  else .next

private def testError64 {X : Type*} : PairAcquisitionTester X ℕ :=
  fun t _ => if pairLookSampleSize t = 64 then .error else .next

private def at131072 {X : Type*} : PairAcquisitionTester X ℕ :=
  fun t _ => if pairLookSampleSize t = 131072 then .returned 9 else .next

-- A concrete complete 8-bit record is exposed; the positive-look tester reads it.
private theorem early_actual :
    let r := pairAcquisitionRun 1 batch16 (2^19) firstWord (fun _ => 1#8)
    r.outcome = .returned (some 0) 37 ∧ r.readPrefix = 32 ∧
    r.recordCharge = 32 ∧ r.wordCharge = 64 ∧
    r.draws = [⟨0,16,16⟩, ⟨16,16,16⟩] ∧ r.completedLooks = [none,some 0] := by
  dsimp only
  unfold pairAcquisitionRun
  rw [looks_explicit]
  norm_num [pairAcquisitionRunFrom, read_zero, read_one, read_step, read_short,
    pairAcquisitionReadPrepend, pairAcquisitionMerge, pairAcquisitionFinish,
    PairAcquisitionBill.totalWords, pairLookSampleSize, pairPositiveSampleSize,
    pairRecordPrefix, batch16, batch65536, firstWord, never, immediate, testError64, at131072]

-- EOF after paying for eight more complete records does not complete the 64-look.
example :
    let r := pairAcquisitionRun 1 batch16 40 never (fun _ => 0#8)
    r.outcome = .error .read (some 1) ∧ r.readPrefix = 40 ∧
    r.recordCharge = 40 ∧ r.wordCharge = 80 ∧
    r.draws = [⟨0,16,16⟩, ⟨16,16,16⟩, ⟨32,16,8⟩] ∧
    r.completedLooks = [none,some 0] := by
  dsimp only
  unfold pairAcquisitionRun
  rw [looks_explicit]
  norm_num [pairAcquisitionRunFrom, read_zero, read_one, read_step, read_short,
    pairAcquisitionReadPrepend, pairAcquisitionMerge, pairAcquisitionFinish,
    PairAcquisitionBill.totalWords, pairLookSampleSize, pairPositiveSampleSize,
    pairRecordPrefix, batch16, batch65536, firstWord, never, immediate, testError64, at131072]

-- The failing tester's full prefix is paid, but that look is not marked completed.
example :
    let r := pairAcquisitionRun 1 batch16 64 testError64 (fun _ => 0#8)
    r.outcome = .error .test (some 1) ∧ r.readPrefix = 64 ∧
    r.recordCharge = 64 ∧ r.wordCharge = 128 ∧ r.completedLooks = [none,some 0] := by
  dsimp only
  unfold pairAcquisitionRun
  rw [looks_explicit]
  norm_num [pairAcquisitionRunFrom, read_zero, read_one, read_step, read_short,
    pairAcquisitionReadPrepend, pairAcquisitionMerge, pairAcquisitionFinish,
    PairAcquisitionBill.totalWords, pairLookSampleSize, pairPositiveSampleSize,
    pairRecordPrefix, batch16, batch65536, firstWord, never, immediate, testError64, at131072]

-- Literal block count 10 and full 62-bit records, crossing the maximum draw size.
example :
    let r := pairAcquisitionRun 10 batch65536 (2^19) at131072 (fun _ => 0#62)
    r.outcome = .returned (some 12) 9 ∧ r.recordCharge = 131072 ∧
    r.wordCharge = 1441792 ∧
    r.draws.getLast? = some ⟨65536,65536,65536⟩ := by
  dsimp only
  unfold pairAcquisitionRun
  rw [looks_explicit]
  norm_num [pairAcquisitionRunFrom, read_zero, read_one, read_step, read_short,
    pairAcquisitionReadPrepend, pairAcquisitionMerge, pairAcquisitionFinish,
    PairAcquisitionBill.totalWords, pairLookSampleSize, pairPositiveSampleSize,
    pairRecordPrefix, batch16, batch65536, firstWord, never, immediate, testError64, at131072]

-- All sixteen fixed looks are visited; cap abstention has its full nonzero bill.
example :
    let r := pairAcquisitionRun 10 batch65536 (2^19) never (fun _ => 0#62)
    r.outcome = .abstained ∧ r.readPrefix = 524288 ∧
    r.recordCharge = 524288 ∧ r.wordCharge = 5767168 ∧
    r.completedLooks = pairAcquisitionLooks := by
  dsimp only
  unfold pairAcquisitionRun
  rw [looks_explicit]
  norm_num [pairAcquisitionRunFrom, read_zero, read_one, read_step, read_short,
    pairAcquisitionReadPrepend, pairAcquisitionMerge, pairAcquisitionFinish,
    PairAcquisitionBill.totalWords, pairLookSampleSize, pairPositiveSampleSize,
    pairRecordPrefix, batch16, batch65536, firstWord, never, immediate, testError64, at131072]

-- N=0 can stop before any sample exposure; setup words remain a separate charge.
example :
    let r := pairAcquisitionRun 10 batch65536 0 immediate (fun _ => 0#62)
    r.outcome = .returned none 7 ∧ r.recordCharge = 0 ∧
    r.wordCharge = 0 ∧ r.draws = [] ∧
    (PairAcquisitionBill.mk r 20).totalWords = 20 := by
  dsimp only
  unfold pairAcquisitionRun
  rw [looks_explicit]
  norm_num [pairAcquisitionRunFrom, read_zero, read_one, read_step, read_short,
    pairAcquisitionReadPrepend, pairAcquisitionMerge, pairAcquisitionFinish,
    PairAcquisitionBill.totalWords, pairLookSampleSize, pairPositiveSampleSize,
    pairRecordPrefix, batch16, batch65536, firstWord, never, immediate, testError64, at131072]

example {X A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch) (available : ℕ)
    (tester : PairAcquisitionTester X A) (ω : ℕ → X) :
    (pairAcquisitionRun blocks batch available tester ω).recordCharge =
      (pairAcquisitionRun blocks batch available tester ω).readPrefix ∧
    (pairAcquisitionRun blocks batch available tester ω).wordCharge =
      (blocks+1)*(pairAcquisitionRun blocks batch available tester ω).readPrefix :=
  ⟨pairAcquisitionRun_records _ _ _ _ _, pairAcquisitionRun_words _ _ _ _ _⟩

example {X A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch) (available : ℕ)
    (tester : PairAcquisitionTester X A) (ω : ℕ → X) :
    ∀ d ∈ (pairAcquisitionRun blocks batch available tester ω).draws,
      0 < d.requested ∧ d.requested ≤ 65536 ∧ d.received ≤ d.requested :=
  (pairAcquisitionRun_ledger _ _ _ _ _).draw_bounds


example :
    (pairAcquisitionRun 1 batch16 (2^19) firstWord (fun _ => 1#8)).outcome =
      .returned (some 0) 37 ∧
    (pairAcquisitionRun 1 batch16 (2^19) firstWord (fun _ => 1#8)).recordCharge = 32 :=
  ⟨early_actual.1, early_actual.2.2.1⟩

private def changedFuture (z : ℕ) : BitVec 8 := if z < 32 then 1#8 else 0#8

example : (1#8) ≠ changedFuture 32 := by decide

-- Equality covers the whole generated trace and bill, not just a return event.
example :
    pairAcquisitionRun 1 batch16 (2^19) firstWord (fun _ => 1#8) =
      pairAcquisitionRun 1 batch16 (2^19) firstWord changedFuture := by
  apply pairAcquisitionRun_prefix_congr
  intro z hz
  rw [early_actual.2.1] at hz
  simp [changedFuture, hz]

example {X A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch) (available : ℕ)
    (tester : PairAcquisitionTester X A) (ω : ℕ → X) (t : Option (Fin 15)) (value : A)
    (h : (pairAcquisitionRun blocks batch available tester ω).outcome = .returned t value) :
    tester t (pairRecordPrefix (pairLookSampleSize t) ω) = .returned value ∧
    (pairAcquisitionRun blocks batch available tester ω).recordCharge = pairLookSampleSize t ∧
    (pairAcquisitionRun blocks batch available tester ω).wordCharge =
      (blocks+1)*pairLookSampleSize t := by
  have ht := pairAcquisitionRun_returned blocks batch available tester ω t value h
  refine ⟨ht.1, (pairAcquisitionRun_records _ _ _ _ _).trans ht.2, ?_⟩
  rw [pairAcquisitionRun_words, ht.2]

example {X A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch) (available : ℕ)
    (tester : PairAcquisitionTester X A) (ω : ℕ → X)
    (h : (pairAcquisitionRun blocks batch available tester ω).outcome = .abstained) :
    (pairAcquisitionRun blocks batch available tester ω).recordCharge = 2^19 ∧
    (pairAcquisitionRun blocks batch available tester ω).completedLooks = pairAcquisitionLooks := by
  have ha := pairAcquisitionRun_abstained blocks batch available tester ω h
  exact ⟨(pairAcquisitionRun_records _ _ _ _ _).trans ha.2.1, ha.1⟩

example {X A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch) (available : ℕ)
    (tester : PairAcquisitionTester X A) (ω : ℕ → X) (t : Option (Fin 15)) :
    (pairAcquisitionRun blocks batch available tester ω).outcome ≠ .error .schedule t :=
  pairAcquisitionRun_no_schedule_error _ _ _ _ _ _

example :
    (PairAcquisitionBill.mk
      (pairAcquisitionRun 1 batch16 (2^19) firstWord (fun _ => 1#8)) 2).totalWords = 66 := by
  change 2 + (pairAcquisitionRun 1 batch16 (2^19) firstWord (fun _ => 1#8)).wordCharge = 66
  rw [early_actual.2.2.2.1]

#print axioms pairAcquisitionReadMore_charges
#print axioms pairAcquisitionRun_ledger
#print axioms pairAcquisitionRun_first
#print axioms pairAcquisitionRun_returned
#print axioms pairAcquisitionRun_abstained
#print axioms pairAcquisitionRun_prefix_congr
#print axioms pairAcquisitionRun_no_schedule_error
#print axioms pairAcquisitionRun_totalWords

end Qatlib.QuantumParameterGeneration
