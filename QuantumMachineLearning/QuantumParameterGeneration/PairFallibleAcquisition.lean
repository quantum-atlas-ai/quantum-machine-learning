module

public import QuantumMachineLearning.QuantumParameterGeneration.PairAcquisitionTrace

/-!
# Fallible acquisition with paid, delivered and incorporated prefixes

The two teacher counters are updated before encoding. These stages model faults
before that joint charge point, after it, and after delivery. They do not model
an asynchronous interruption between the two Python counter assignments, or
unrecorded RNG consumption before the charge point.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

inductive PairFallibleReadStage
  | beforeCharge | afterCharge | afterDelivery
  deriving DecidableEq, Repr

inductive PairFallibleDrawPhase
  | beforeCharge | afterCharge | afterDelivery | complete
  deriving DecidableEq, Repr

structure PairFallibleActions (X ε : Type*) where
  beforeCharge : ℕ → ℕ → Except ε Unit
  encode : (start count : ℕ) → (Fin (start+count) → X) → Except ε Unit
  incorporate : (start count : ℕ) → (Fin (start+count) → X) → Except ε Unit

def pairFallibleNoFault {X ε : Type*} : PairFallibleActions X ε :=
  ⟨fun _ _ => .ok (), fun _ _ _ => .ok (), fun _ _ _ => .ok ()⟩

structure PairFallibleDraw where
  start : ℕ
  requested : ℕ
  phase : PairFallibleDrawPhase
  deriving DecidableEq, Repr

def PairFallibleDraw.paid (d : PairFallibleDraw) : ℕ :=
  match d.phase with
  | .beforeCharge => 0
  | _ => d.requested

def PairFallibleDraw.delivered (d : PairFallibleDraw) : ℕ :=
  match d.phase with
  | .afterDelivery | .complete => d.requested
  | _ => 0

def PairFallibleDraw.incorporated (d : PairFallibleDraw) : ℕ :=
  match d.phase with
  | .complete => d.requested
  | _ => 0

structure PairFallibleState where
  readPrefix : ℕ
  deliveredPrefix : ℕ
  recordCharge : ℕ
  wordCharge : ℕ
  draws : List PairFallibleDraw
  deriving DecidableEq, Repr

structure PairFallibleRead (ε : Type*) extends PairFallibleState where
  failure : Option (PairFallibleReadStage × ε)
  deriving DecidableEq, Repr

def pairFalliblePhaseState (blocks start count : ℕ) (phase : PairFallibleDrawPhase) :
    PairFallibleState :=
  let d : PairFallibleDraw := ⟨start, count, phase⟩
  { readPrefix := start+d.incorporated
    deliveredPrefix := start+d.delivered
    recordCharge := d.paid
    wordCharge := match phase with
      | .beforeCharge => 0
      | _ => (blocks+1)*count
    draws := [d] }

/-- The actions are evaluated in order; later actions are not evaluated after an error. -/
def pairFallibleStep {X ε : Type*} (blocks : ℕ) (actions : PairFallibleActions X ε)
    (ω : ℕ → X) (start count : ℕ) : PairFallibleRead ε :=
  match actions.beforeCharge start count with
  | .error err =>
    ⟨pairFalliblePhaseState blocks start count .beforeCharge, some (.beforeCharge, err)⟩
  | .ok _ =>
    match actions.encode start count (pairRecordPrefix (start+count) ω) with
    | .error err =>
      ⟨pairFalliblePhaseState blocks start count .afterCharge, some (.afterCharge, err)⟩
    | .ok _ =>
      match actions.incorporate start count (pairRecordPrefix (start+count) ω) with
      | .error err =>
        ⟨pairFalliblePhaseState blocks start count .afterDelivery, some (.afterDelivery, err)⟩
      | .ok _ => ⟨pairFalliblePhaseState blocks start count .complete, none⟩

theorem pairFallibleStep_phase {X ε : Type*} (blocks : ℕ)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) (start count : ℕ) :
    ∃ phase, (pairFallibleStep blocks actions ω start count).toPairFallibleState =
        pairFalliblePhaseState blocks start count phase ∧
      ((pairFallibleStep blocks actions ω start count).failure = none ↔ phase = .complete) := by
  unfold pairFallibleStep
  cases actions.beforeCharge start count with
  | error err => exact ⟨.beforeCharge, rfl, by simp⟩
  | ok _ =>
    cases actions.encode start count (pairRecordPrefix (start+count) ω) with
    | error err => exact ⟨.afterCharge, rfl, by simp⟩
    | ok _ =>
      cases actions.incorporate start count (pairRecordPrefix (start+count) ω) with
      | error err => exact ⟨.afterDelivery, rfl, by simp⟩
      | ok _ => exact ⟨.complete, rfl, by simp⟩

theorem pairFallibleStep_complete {X ε : Type*} (blocks : ℕ)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) (start count : ℕ)
    (h : (pairFallibleStep blocks actions ω start count).failure = none) :
    (pairFallibleStep blocks actions ω start count).toPairFallibleState =
      pairFalliblePhaseState blocks start count .complete := by
  obtain ⟨phase, hs, hp⟩ := pairFallibleStep_phase blocks actions ω start count
  exact (hp.mp h) ▸ hs

def pairFallibleMergeState (first tail : PairFallibleState) : PairFallibleState :=
  { tail with recordCharge := first.recordCharge + tail.recordCharge
              wordCharge := first.wordCharge + tail.wordCharge
              draws := first.draws ++ tail.draws }

def pairFallibleReadMerge {ε : Type*} (first tail : PairFallibleRead ε) : PairFallibleRead ε :=
  ⟨pairFallibleMergeState first.toPairFallibleState tail.toPairFallibleState, tail.failure⟩

/-- The production while-loop request is min(remaining,batch). -/
def pairFallibleReadMore {X ε : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) (start need : ℕ) : PairFallibleRead ε :=
  if _h : need = 0 then
    ⟨⟨start, start, 0, 0, []⟩, none⟩
  else
    let count := min need batch.size
    let step := pairFallibleStep blocks actions ω start count
    match step.failure with
    | some _ => step
    | none => pairFallibleReadMerge step
        (pairFallibleReadMore blocks batch actions ω (start+count) (need-count))
termination_by need
decreasing_by
  exact Nat.sub_lt (Nat.pos_of_ne_zero _h)
    (lt_min (Nat.pos_of_ne_zero _h) batch.positive)

def pairFallibleDrawChain : ℕ → List PairFallibleDraw → ℕ → Prop
  | start, [], finish => start = finish
  | start, d::ds, finish =>
    d.start = start ∧ pairFallibleDrawChain (start+d.incorporated) ds finish

structure PairFallibleLedger (blocks : ℕ) (batch : PairAcquisitionBatch)
    (start : ℕ) (s : PairFallibleState) : Prop where
  words : s.wordCharge = (blocks+1)*s.recordCharge
  lower : start ≤ s.readPrefix
  delivered : s.readPrefix ≤ s.deliveredPrefix
  paid : s.deliveredPrefix ≤ start+s.recordCharge
  overhang : start+s.recordCharge ≤ s.readPrefix+batch.size
  record_sum : s.recordCharge = (s.draws.map PairFallibleDraw.paid).sum
  chain : pairFallibleDrawChain start s.draws s.readPrefix
  draw_bounds : ∀ d ∈ s.draws, 0 < d.requested ∧ d.requested ≤ batch.size

theorem pairFalliblePhaseState_ledger (blocks start count : ℕ)
    (batch : PairAcquisitionBatch) (phase : PairFallibleDrawPhase)
    (hp : 0 < count) (hb : count ≤ batch.size) :
    PairFallibleLedger blocks batch start (pairFalliblePhaseState blocks start count phase) := by
  cases phase <;> constructor <;>
    simp_all [pairFalliblePhaseState, PairFallibleDraw.paid, PairFallibleDraw.delivered,
      PairFallibleDraw.incorporated, pairFallibleDrawChain]

theorem pairFallibleStep_ledger {X ε : Type*} (blocks start count : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε) (ω : ℕ → X)
    (hp : 0 < count) (hb : count ≤ batch.size) :
    PairFallibleLedger blocks batch start
      (pairFallibleStep blocks actions ω start count).toPairFallibleState := by
  obtain ⟨phase, hs, _⟩ := pairFallibleStep_phase blocks actions ω start count
  rw [hs]
  exact pairFalliblePhaseState_ledger _ _ _ _ _ hp hb

theorem pairFallibleStep_charge_le {X ε : Type*} (blocks start count : ℕ)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) :
    (pairFallibleStep blocks actions ω start count).recordCharge ≤ count := by
  obtain ⟨phase, hs, _⟩ := pairFallibleStep_phase blocks actions ω start count
  rw [hs]
  cases phase <;> simp [pairFalliblePhaseState, PairFallibleDraw.paid]

theorem pairFallibleMerge_complete_ledger (blocks start count : ℕ)
    (batch : PairAcquisitionBatch) (tail : PairFallibleState)
    (hp : 0 < count) (hb : count ≤ batch.size)
    (h : PairFallibleLedger blocks batch (start+count) tail) :
    PairFallibleLedger blocks batch start
      (pairFallibleMergeState (pairFalliblePhaseState blocks start count .complete) tail) := by
  constructor
  · simpa [pairFallibleMergeState, pairFalliblePhaseState, PairFallibleDraw.paid,
      Nat.mul_add] using congrArg (fun z => (blocks+1)*count+z) h.words
  · exact (Nat.le_add_right start count).trans h.lower
  · exact h.delivered
  · simpa [pairFallibleMergeState, pairFalliblePhaseState, PairFallibleDraw.paid,
      Nat.add_assoc] using h.paid
  · simpa [pairFallibleMergeState, pairFalliblePhaseState, PairFallibleDraw.paid,
      Nat.add_assoc] using h.overhang
  · simpa [pairFallibleMergeState, pairFalliblePhaseState, PairFallibleDraw.paid,
      List.map_cons, List.sum_cons] using congrArg (count+·) h.record_sum
  · simpa [pairFallibleMergeState, pairFalliblePhaseState, PairFallibleDraw.incorporated,
      pairFallibleDrawChain] using h.chain
  · intro d hd
    simp only [pairFallibleMergeState, pairFalliblePhaseState, List.singleton_append,
      List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ⟨hp,hb⟩
    · exact h.draw_bounds d hd

/-- Both the total fee and the unpaid-information gap are derived from execution. -/
theorem pairFallibleReadMore_spec {X ε : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε) (ω : ℕ → X)
    (start need : ℕ) :
    PairFallibleLedger blocks batch start
      (pairFallibleReadMore blocks batch actions ω start need).toPairFallibleState ∧
    (pairFallibleReadMore blocks batch actions ω start need).recordCharge ≤ need ∧
    ((pairFallibleReadMore blocks batch actions ω start need).failure = none →
      (pairFallibleReadMore blocks batch actions ω start need).readPrefix = start+need) := by
  induction need using Nat.strong_induction_on generalizing start with
  | h need ih =>
    by_cases hn : need = 0
    · subst need
      simp only [pairFallibleReadMore, ↓reduceDIte]
      refine ⟨?_, by simp, by simp⟩
      constructor <;> simp [pairFallibleDrawChain]
    · have hp : 0 < min need batch.size :=
        lt_min (Nat.pos_of_ne_zero hn) batch.positive
      have hb : min need batch.size ≤ batch.size := min_le_right _ _
      have hnq : min need batch.size ≤ need := min_le_left _ _
      have hd : need-min need batch.size < need := Nat.sub_lt (Nat.pos_of_ne_zero hn) hp
      have ht := ih _ hd (start+min need batch.size)
      rw [pairFallibleReadMore]
      simp only [hn, ↓reduceDIte]
      cases hf : (pairFallibleStep blocks actions ω start (min need batch.size)).failure with
      | some err =>
        refine ⟨pairFallibleStep_ledger _ _ _ _ _ _ hp hb, ?_, ?_⟩
        · exact (pairFallibleStep_charge_le _ _ _ _ _).trans hnq
        · simp [hf]
      | none =>
        have hs := pairFallibleStep_complete blocks actions ω start (min need batch.size) hf
        refine ⟨?_, ?_, ?_⟩
        · change PairFallibleLedger blocks batch start
            (pairFallibleMergeState
              (pairFallibleStep blocks actions ω start (min need batch.size)).toPairFallibleState _)
          rw [hs]
          exact pairFallibleMerge_complete_ledger _ _ _ _ _ hp hb ht.1
        · change (pairFallibleStep blocks actions ω start (min need batch.size)).toPairFallibleState.recordCharge + _ ≤ need
          rw [hs]
          simp only [pairFalliblePhaseState, PairFallibleDraw.paid]
          omega
        · intro he
          have hh := ht.2.2 he
          change (pairFallibleReadMore blocks batch actions ω
            (start+min need batch.size) (need-min need batch.size)).readPrefix = start+need
          omega

theorem pairFallibleReadMore_complete {X ε : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε) (ω : ℕ → X)
    (start need : ℕ)
    (h : (pairFallibleReadMore blocks batch actions ω start need).failure = none) :
    (pairFallibleReadMore blocks batch actions ω start need).readPrefix = start+need ∧
    (pairFallibleReadMore blocks batch actions ω start need).deliveredPrefix = start+need ∧
    (pairFallibleReadMore blocks batch actions ω start need).recordCharge = need := by
  obtain ⟨hl,hp,hc⟩ := pairFallibleReadMore_spec blocks batch actions ω start need
  have hh := hc h
  have ha := hl.delivered
  have hb := hl.paid
  exact ⟨hh, by omega, by omega⟩

inductive PairFallibleOutcome (ε A : Type*)
  | returned (look : Option (Fin 15)) (value : A)
  | abstained
  | drawError (stage : PairFallibleReadStage) (look : Option (Fin 15)) (error : ε)
  | testError (look : Option (Fin 15)) (error : ε)
  | scheduleError (look : Option (Fin 15))
  deriving DecidableEq, Repr

structure PairFallibleResult (ε A : Type*) extends PairFallibleState where
  outcome : PairFallibleOutcome ε A
  completedLooks : List (Option (Fin 15))
  deriving DecidableEq, Repr

abbrev PairFallibleTester (X ε A : Type*) :=
  (t : Option (Fin 15)) → (Fin (pairLookSampleSize t) → X) → Except ε (Option A)

def pairFallibleFinish {ε A : Type*} (r : PairFallibleRead ε)
    (outcome : PairFallibleOutcome ε A) (completed : List (Option (Fin 15))) :
    PairFallibleResult ε A :=
  ⟨r.toPairFallibleState, outcome, completed⟩

def pairFallibleRunMerge {ε A : Type*} (r : PairFallibleRead ε)
    (t : Option (Fin 15)) (tail : PairFallibleResult ε A) : PairFallibleResult ε A :=
  ⟨pairFallibleMergeState r.toPairFallibleState tail.toPairFallibleState,
    tail.outcome, t::tail.completedLooks⟩

def pairFallibleRunFrom {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    List (Option (Fin 15)) → ℕ → PairFallibleResult ε A
  | [], start => ⟨⟨start,start,0,0,[]⟩,.abstained,[]⟩
  | t::ts, start =>
    if start ≤ pairLookSampleSize t then
      let r := pairFallibleReadMore blocks batch actions ω start (pairLookSampleSize t-start)
      match r.failure with
      | some (stage,err) => pairFallibleFinish r (.drawError stage t err) []
      | none =>
        match tester t (pairRecordPrefix (pairLookSampleSize t) ω) with
        | .error err => pairFallibleFinish r (.testError t err) []
        | .ok none => pairFallibleRunMerge r t
            (pairFallibleRunFrom blocks batch actions tester ω ts r.readPrefix)
        | .ok (some value) => pairFallibleFinish r (.returned t value) [t]
    else ⟨⟨start,start,0,0,[]⟩,.scheduleError t,[]⟩

def pairFallibleRun {X ε A : Type*} (blocks : ℕ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions X ε) (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    PairFallibleResult ε A :=
  pairFallibleRunFrom blocks batch actions tester ω pairAcquisitionLooks 0


theorem pairFallibleDrawChain_append {start middle finish : ℕ}
    {xs ys : List PairFallibleDraw}
    (hx : pairFallibleDrawChain start xs middle)
    (hy : pairFallibleDrawChain middle ys finish) :
    pairFallibleDrawChain start (xs++ys) finish := by
  induction xs generalizing start with
  | nil => simpa [pairFallibleDrawChain] using hx ▸ hy
  | cons d ds ih => exact ⟨hx.1, ih hx.2⟩

theorem pairFallibleEmpty_ledger (blocks start : ℕ) (batch : PairAcquisitionBatch) :
    PairFallibleLedger blocks batch start ⟨start,start,0,0,[]⟩ := by
  constructor <;> simp [pairFallibleDrawChain]

theorem pairFallibleMerge_ledger (blocks start : ℕ) (batch : PairAcquisitionBatch)
    (first tail : PairFallibleState)
    (hf : PairFallibleLedger blocks batch start first)
    (hc : first.readPrefix = start+first.recordCharge)
    (ht : PairFallibleLedger blocks batch first.readPrefix tail) :
    PairFallibleLedger blocks batch start (pairFallibleMergeState first tail) := by
  constructor
  · dsimp only [pairFallibleMergeState]
    rw [hf.words, ht.words, Nat.mul_add]
  · exact hf.lower.trans ht.lower
  · exact ht.delivered
  · dsimp only [pairFallibleMergeState]
    have h := ht.paid
    omega
  · dsimp only [pairFallibleMergeState]
    have h := ht.overhang
    omega
  · dsimp only [pairFallibleMergeState]
    rw [List.map_append, List.sum_append, ←hf.record_sum, ←ht.record_sum]
  · exact pairFallibleDrawChain_append hf.chain ht.chain
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hf.draw_bounds d hd
    · exact ht.draw_bounds d hd

theorem pairFallibleRunFrom_ledger {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (looks : List (Option (Fin 15))) (start : ℕ) :
    PairFallibleLedger blocks batch start
      (pairFallibleRunFrom blocks batch actions tester ω looks start).toPairFallibleState := by
  induction looks generalizing start with
  | nil => exact pairFallibleEmpty_ledger _ _ _
  | cons t ts ih =>
    rw [pairFallibleRunFrom]
    split_ifs with hs
    · dsimp only
      have hr := pairFallibleReadMore_spec blocks batch actions ω start (pairLookSampleSize t-start)
      cases he : (pairFallibleReadMore blocks batch actions ω start
          (pairLookSampleSize t-start)).failure with
      | some err =>
        rcases err with ⟨stage,err⟩
        exact hr.1
      | none =>
        have hc := pairFallibleReadMore_complete blocks batch actions ω start
          (pairLookSampleSize t-start) he
        cases tester t (pairRecordPrefix (pairLookSampleSize t) ω) with
        | error err => exact hr.1
        | ok value =>
          cases value with
          | some value => exact hr.1
          | none =>
            apply pairFallibleMerge_ledger _ _ _ _ _ hr.1 _ (ih _)
            omega
    · exact pairFallibleEmpty_ledger _ _ _

theorem pairFallibleRun_ledger {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    PairFallibleLedger blocks batch 0
      (pairFallibleRun blocks batch actions tester ω).toPairFallibleState :=
  pairFallibleRunFrom_ledger _ _ _ _ _ _ _

/-- These are the recorded teacher counters, not unknown pre-charge RNG use. -/
theorem pairFallibleRun_words {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).wordCharge =
      (blocks+1)*(pairFallibleRun blocks batch actions tester ω).recordCharge :=
  (pairFallibleRun_ledger blocks batch actions tester ω).words

theorem pairFallibleRun_prefix_bounds {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).readPrefix ≤
        (pairFallibleRun blocks batch actions tester ω).deliveredPrefix ∧
      (pairFallibleRun blocks batch actions tester ω).deliveredPrefix ≤
        (pairFallibleRun blocks batch actions tester ω).recordCharge ∧
      (pairFallibleRun blocks batch actions tester ω).recordCharge ≤
        (pairFallibleRun blocks batch actions tester ω).readPrefix+batch.size := by
  have h := pairFallibleRun_ledger blocks batch actions tester ω
  exact ⟨h.delivered, by simpa using h.paid, by simpa using h.overhang⟩

theorem pairFallibleRun_one_batch_gap {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).recordCharge -
        (pairFallibleRun blocks batch actions tester ω).readPrefix ≤ batch.size ∧
      batch.size ≤ 65536 := by
  have h := (pairFallibleRun_prefix_bounds blocks batch actions tester ω).2.2
  exact ⟨by omega,batch.bounded⟩

theorem pairFallibleRunFrom_budget {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (looks : List (Option (Fin 15))) (start bound : ℕ)
    (hsb : start ≤ bound) (hl : ∀ t ∈ looks, pairLookSampleSize t ≤ bound) :
    start+(pairFallibleRunFrom blocks batch actions tester ω looks start).recordCharge ≤ bound := by
  induction looks generalizing start with
  | nil => simpa [pairFallibleRunFrom] using hsb
  | cons t ts ih =>
    have htb := hl t (by simp)
    have htail : ∀ u ∈ ts, pairLookSampleSize u ≤ bound := fun u hu => hl u (by simp [hu])
    rw [pairFallibleRunFrom]
    split_ifs with hs
    · dsimp only
      have hr := pairFallibleReadMore_spec blocks batch actions ω start (pairLookSampleSize t-start)
      cases he : (pairFallibleReadMore blocks batch actions ω start
          (pairLookSampleSize t-start)).failure with
      | some err =>
        rcases err with ⟨stage,err⟩
        change start+(pairFallibleReadMore blocks batch actions ω start
          (pairLookSampleSize t-start)).recordCharge ≤ bound
        omega
      | none =>
        have hc := pairFallibleReadMore_complete blocks batch actions ω start
          (pairLookSampleSize t-start) he
        have hp : (pairFallibleReadMore blocks batch actions ω start
            (pairLookSampleSize t-start)).readPrefix ≤ bound := by omega
        cases tester t (pairRecordPrefix (pairLookSampleSize t) ω) with
        | error err =>
          change start+(pairFallibleReadMore blocks batch actions ω start
            (pairLookSampleSize t-start)).recordCharge ≤ bound
          omega
        | ok value =>
          cases value with
          | some value =>
            change start+(pairFallibleReadMore blocks batch actions ω start
              (pairLookSampleSize t-start)).recordCharge ≤ bound
            omega
          | none =>
            have hi := ih _ hp htail
            dsimp only [pairFallibleRunMerge, pairFallibleMergeState]
            omega
    · simpa using hsb

theorem pairFallibleRun_cap {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X) :
    (pairFallibleRun blocks batch actions tester ω).recordCharge ≤ 2^19 := by
  simpa [pairFallibleRun] using
    pairFallibleRunFrom_budget blocks batch actions tester ω pairAcquisitionLooks 0 (2^19)
      (by omega) (fun t _ => pairLookSampleSize_le_cap t)

/-- The first returned value is tested only after its complete prefix is incorporated. -/
theorem pairFallibleRunFrom_returned {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (looks : List (Option (Fin 15))) (start : ℕ) (t : Option (Fin 15)) (value : A)
    (h : (pairFallibleRunFrom blocks batch actions tester ω looks start).outcome = .returned t value) :
    tester t (pairRecordPrefix (pairLookSampleSize t) ω) = .ok (some value) ∧
      (pairFallibleRunFrom blocks batch actions tester ω looks start).readPrefix = pairLookSampleSize t ∧
      (pairFallibleRunFrom blocks batch actions tester ω looks start).deliveredPrefix = pairLookSampleSize t ∧
      start+(pairFallibleRunFrom blocks batch actions tester ω looks start).recordCharge = pairLookSampleSize t := by
  induction looks generalizing start with
  | nil => cases h
  | cons u us ih =>
    rw [pairFallibleRunFrom] at h ⊢
    split_ifs at h ⊢ with hs
    · dsimp only at h ⊢
      cases hf : (pairFallibleReadMore blocks batch actions ω start
          (pairLookSampleSize u-start)).failure with
      | some err =>
        rcases err with ⟨stage,err⟩
        simp only [hf] at h
        cases h
      | none =>
        simp only [hf] at h ⊢
        have hc := pairFallibleReadMore_complete blocks batch actions ω start
          (pairLookSampleSize u-start) hf
        cases he : tester u (pairRecordPrefix (pairLookSampleSize u) ω) with
        | error err => simp only [he] at h; cases h
        | ok candidate =>
          cases candidate with
          | none =>
            simp only [he] at h ⊢
            have hi := ih _ h
            refine ⟨hi.1,hi.2.1,hi.2.2.1,?_⟩
            dsimp only [pairFallibleRunMerge, pairFallibleMergeState]
            omega
          | some actual =>
            simp only [he, pairFallibleFinish, PairFallibleOutcome.returned.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            simp only [he, pairFallibleFinish]
            exact ⟨trivial,by omega,by omega,by omega⟩

theorem pairFallibleRun_returned {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) (value : A)
    (h : (pairFallibleRun blocks batch actions tester ω).outcome = .returned t value) :
    tester t (pairRecordPrefix (pairLookSampleSize t) ω) = .ok (some value) ∧
      (pairFallibleRun blocks batch actions tester ω).readPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).deliveredPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).recordCharge = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).wordCharge = (blocks+1)*pairLookSampleSize t := by
  have hr := pairFallibleRunFrom_returned blocks batch actions tester ω pairAcquisitionLooks 0 t value h
  have hp : (pairFallibleRun blocks batch actions tester ω).recordCharge = pairLookSampleSize t := by
    simpa [pairFallibleRun] using hr.2.2.2
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hp,by rw [pairFallibleRun_words,hp]⟩

theorem pairFallibleRunFrom_testError {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (looks : List (Option (Fin 15))) (start : ℕ) (t : Option (Fin 15)) (err : ε)
    (h : (pairFallibleRunFrom blocks batch actions tester ω looks start).outcome = .testError t err) :
    tester t (pairRecordPrefix (pairLookSampleSize t) ω) = .error err ∧
      (pairFallibleRunFrom blocks batch actions tester ω looks start).readPrefix = pairLookSampleSize t ∧
      (pairFallibleRunFrom blocks batch actions tester ω looks start).deliveredPrefix = pairLookSampleSize t ∧
      start+(pairFallibleRunFrom blocks batch actions tester ω looks start).recordCharge = pairLookSampleSize t := by
  induction looks generalizing start with
  | nil => cases h
  | cons u us ih =>
    rw [pairFallibleRunFrom] at h ⊢
    split_ifs at h ⊢ with hs
    · dsimp only at h ⊢
      cases hf : (pairFallibleReadMore blocks batch actions ω start
          (pairLookSampleSize u-start)).failure with
      | some failure =>
        rcases failure with ⟨stage,failure⟩
        simp only [hf] at h
        cases h
      | none =>
        simp only [hf] at h ⊢
        have hc := pairFallibleReadMore_complete blocks batch actions ω start
          (pairLookSampleSize u-start) hf
        cases he : tester u (pairRecordPrefix (pairLookSampleSize u) ω) with
        | error actual =>
          simp only [he,pairFallibleFinish,PairFallibleOutcome.testError.injEq] at h
          rcases h with ⟨rfl,rfl⟩
          simp only [he,pairFallibleFinish]
          exact ⟨trivial,by omega,by omega,by omega⟩
        | ok candidate =>
          cases candidate with
          | none =>
            simp only [he] at h ⊢
            have hi := ih _ h
            refine ⟨hi.1,hi.2.1,hi.2.2.1,?_⟩
            dsimp only [pairFallibleRunMerge,pairFallibleMergeState]
            omega
          | some actual => simp only [he] at h; cases h

theorem pairFallibleRun_testError {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) (err : ε)
    (h : (pairFallibleRun blocks batch actions tester ω).outcome = .testError t err) :
    tester t (pairRecordPrefix (pairLookSampleSize t) ω) = .error err ∧
      (pairFallibleRun blocks batch actions tester ω).readPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).deliveredPrefix = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).recordCharge = pairLookSampleSize t ∧
      (pairFallibleRun blocks batch actions tester ω).wordCharge = (blocks+1)*pairLookSampleSize t := by
  have hr := pairFallibleRunFrom_testError blocks batch actions tester ω pairAcquisitionLooks 0 t err h
  have hp : (pairFallibleRun blocks batch actions tester ω).recordCharge = pairLookSampleSize t := by
    simpa [pairFallibleRun] using hr.2.2.2
  exact ⟨hr.1,hr.2.1,hr.2.2.1,hp,by rw [pairFallibleRun_words,hp]⟩


theorem pairFallibleStep_paid_of_started {X ε : Type*} (blocks start count : ℕ)
    (actions : PairFallibleActions X ε) (ω : ℕ → X) (u : Unit)
    (h : actions.beforeCharge start count = .ok u) :
    (pairFallibleStep blocks actions ω start count).recordCharge = count := by
  unfold pairFallibleStep
  rw [h]
  cases actions.encode start count (pairRecordPrefix (start+count) ω) with
  | error _ => rfl
  | ok _ =>
    cases actions.incorporate start count (pairRecordPrefix (start+count) ω) <;> rfl

/-- Encoding and incorporation may inspect the full paid prefix, but not its future. -/
theorem pairFallibleStep_prefix_congr {X ε : Type*} (blocks start count : ℕ)
    (actions : PairFallibleActions X ε) (ω ω' : ℕ → X)
    (h : ∀ z < start+(pairFallibleStep blocks actions ω start count).recordCharge, ω z = ω' z) :
    pairFallibleStep blocks actions ω start count = pairFallibleStep blocks actions ω' start count := by
  cases he : actions.beforeCharge start count with
  | error err => simp [pairFallibleStep,he]
  | ok u =>
    have hp := pairFallibleStep_paid_of_started blocks start count actions ω u he
    have hv : pairRecordPrefix (start+count) ω = pairRecordPrefix (start+count) ω' := by
      funext i
      exact h i (by simp [hp])
    simp only [pairFallibleStep,he,hv]

theorem pairFallibleReadMore_step_charge_le {X ε : Type*} (blocks start need : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε) (ω : ℕ → X)
    (hn : need ≠ 0) :
    (pairFallibleStep blocks actions ω start (min need batch.size)).recordCharge ≤
      (pairFallibleReadMore blocks batch actions ω start need).recordCharge := by
  rw [pairFallibleReadMore]
  simp only [hn,↓reduceDIte]
  cases (pairFallibleStep blocks actions ω start (min need batch.size)).failure <;>
    simp [pairFallibleReadMerge,pairFallibleMergeState]

theorem pairFallibleReadMore_prefix_congr {X ε : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε) (ω ω' : ℕ → X)
    (start need : ℕ)
    (h : ∀ z < start+(pairFallibleReadMore blocks batch actions ω start need).recordCharge,
      ω z = ω' z) :
    pairFallibleReadMore blocks batch actions ω start need =
      pairFallibleReadMore blocks batch actions ω' start need := by
  induction need using Nat.strong_induction_on generalizing start with
  | h need ih =>
    by_cases hn : need = 0
    · simp [pairFallibleReadMore,hn]
    · have hp : 0 < min need batch.size :=
        lt_min (Nat.pos_of_ne_zero hn) batch.positive
      have hd : need-min need batch.size < need := Nat.sub_lt (Nat.pos_of_ne_zero hn) hp
      have hle := pairFallibleReadMore_step_charge_le blocks start need batch actions ω hn
      have hs := pairFallibleStep_prefix_congr blocks start (min need batch.size) actions ω ω'
        (fun z hz => h z (lt_of_lt_of_le hz (Nat.add_le_add_left hle start)))
      conv_lhs => rw [pairFallibleReadMore]
      conv_rhs => rw [pairFallibleReadMore]
      simp only [hn,↓reduceDIte,←hs]
      cases hf : (pairFallibleStep blocks actions ω start (min need batch.size)).failure with
      | some err => rfl
      | none =>
        apply congrArg (pairFallibleReadMerge (pairFallibleStep blocks actions ω start (min need batch.size)))
        apply ih _ hd (start+min need batch.size)
        intro z hz
        apply h z
        have hc := pairFallibleStep_complete blocks actions ω start (min need batch.size) hf
        have hq : (pairFallibleStep blocks actions ω start (min need batch.size)).recordCharge =
            min need batch.size := by
          rw [hc]
          rfl
        have heq : (pairFallibleReadMore blocks batch actions ω start need).recordCharge =
            min need batch.size +
              (pairFallibleReadMore blocks batch actions ω (start+min need batch.size)
                (need-min need batch.size)).recordCharge := by
          rw [pairFallibleReadMore]
          simp only [hn,↓reduceDIte,hf,pairFallibleReadMerge,pairFallibleMergeState,hq]
        omega

theorem pairFallibleRunFrom_read_charge_le {X ε A : Type*} (blocks start : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) (ts : List (Option (Fin 15)))
    (hs : start ≤ pairLookSampleSize t) :
    (pairFallibleReadMore blocks batch actions ω start (pairLookSampleSize t-start)).recordCharge ≤
      (pairFallibleRunFrom blocks batch actions tester ω (t::ts) start).recordCharge := by
  rw [pairFallibleRunFrom,if_pos hs]
  dsimp only
  cases (pairFallibleReadMore blocks batch actions ω start (pairLookSampleSize t-start)).failure with
  | some err => rcases err with ⟨stage,err⟩; rfl
  | none =>
    cases tester t (pairRecordPrefix (pairLookSampleSize t) ω) with
    | error err => rfl
    | ok value =>
      cases value with
      | some _ => rfl
      | none => simp [pairFallibleRunMerge,pairFallibleMergeState]

theorem pairFallibleRunFrom_prefix_congr {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω ω' : ℕ → X)
    (looks : List (Option (Fin 15))) (start : ℕ)
    (h : ∀ z < start+(pairFallibleRunFrom blocks batch actions tester ω looks start).recordCharge,
      ω z = ω' z) :
    pairFallibleRunFrom blocks batch actions tester ω looks start =
      pairFallibleRunFrom blocks batch actions tester ω' looks start := by
  induction looks generalizing start with
  | nil => rfl
  | cons t ts ih =>
    by_cases hs : start ≤ pairLookSampleSize t
    · have hle := pairFallibleRunFrom_read_charge_le blocks start batch actions tester ω t ts hs
      have hr := pairFallibleReadMore_prefix_congr blocks batch actions ω ω' start
        (pairLookSampleSize t-start)
        (fun z hz => h z (lt_of_lt_of_le hz (Nat.add_le_add_left hle start)))
      conv_lhs => rw [pairFallibleRunFrom,if_pos hs]
      conv_rhs => rw [pairFallibleRunFrom,if_pos hs]
      dsimp only
      rw [←hr]
      cases hf : (pairFallibleReadMore blocks batch actions ω start
          (pairLookSampleSize t-start)).failure with
      | some err => rcases err with ⟨stage,err⟩; rfl
      | none =>
        have hc := pairFallibleReadMore_complete blocks batch actions ω start
          (pairLookSampleSize t-start) hf
        have hv : pairRecordPrefix (pairLookSampleSize t) ω =
            pairRecordPrefix (pairLookSampleSize t) ω' := by
          funext i
          apply h i
          have hi := i.isLt
          omega
        rw [←hv]
        cases he : tester t (pairRecordPrefix (pairLookSampleSize t) ω) with
        | error err => rfl
        | ok value =>
          cases value with
          | some _ => rfl
          | none =>
            apply congrArg (pairFallibleRunMerge
              (pairFallibleReadMore blocks batch actions ω start (pairLookSampleSize t-start)) t)
            apply ih
            intro z hz
            apply h z
            have heq : (pairFallibleRunFrom blocks batch actions tester ω (t::ts) start).recordCharge =
                (pairFallibleReadMore blocks batch actions ω start (pairLookSampleSize t-start)).recordCharge +
                  (pairFallibleRunFrom blocks batch actions tester ω ts
                    (pairFallibleReadMore blocks batch actions ω start (pairLookSampleSize t-start)).readPrefix).recordCharge := by
              rw [pairFallibleRunFrom,if_pos hs]
              simp only [hf,he,pairFallibleRunMerge,pairFallibleMergeState]
            omega
    · simp [pairFallibleRunFrom,hs]

/-- The correct causality radius is paid records, which can exceed incorporated records. -/
theorem pairFallibleRun_prefix_congr {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω ω' : ℕ → X)
    (h : ∀ z < (pairFallibleRun blocks batch actions tester ω).recordCharge, ω z = ω' z) :
    pairFallibleRun blocks batch actions tester ω = pairFallibleRun blocks batch actions tester ω' := by
  apply pairFallibleRunFrom_prefix_congr
  simpa [pairFallibleRun] using h

theorem pairFallibleRun_congr_cap {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω ω' : ℕ → X)
    (h : ∀ z < 2^19, ω z = ω' z) :
    pairFallibleRun blocks batch actions tester ω = pairFallibleRun blocks batch actions tester ω' :=
  pairFallibleRun_prefix_congr blocks batch actions tester ω ω'
    (fun z hz => h z (hz.trans_le (pairFallibleRun_cap blocks batch actions tester ω)))


theorem pairFallibleRunFrom_first {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (looks : List (Option (Fin 15))) (start : ℕ) (t : Option (Fin 15)) (value : A)
    (h : (pairFallibleRunFrom blocks batch actions tester ω looks start).outcome = .returned t value) :
    ∃ before after, looks = before ++ t::after ∧
      (pairFallibleRunFrom blocks batch actions tester ω looks start).completedLooks = before ++ [t] ∧
      ∀ u ∈ before, tester u (pairRecordPrefix (pairLookSampleSize u) ω) = .ok none := by
  induction looks generalizing start with
  | nil => cases h
  | cons u us ih =>
    rw [pairFallibleRunFrom] at h ⊢
    split_ifs at h ⊢ with hs
    · dsimp only at h ⊢
      cases hf : (pairFallibleReadMore blocks batch actions ω start
          (pairLookSampleSize u-start)).failure with
      | some err =>
        rcases err with ⟨stage,err⟩
        simp only [hf] at h
        cases h
      | none =>
        simp only [hf] at h ⊢
        cases he : tester u (pairRecordPrefix (pairLookSampleSize u) ω) with
        | error err => simp only [he] at h; cases h
        | ok candidate =>
          cases candidate with
          | none =>
            simp only [he] at h ⊢
            obtain ⟨before,after,hl,hc,hb⟩ := ih _ h
            refine ⟨u::before,after,?_,?_,?_⟩
            · rw [hl]; rfl
            · simpa [pairFallibleRunMerge] using congrArg (u::·) hc
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | hv
              · exact he
              · exact hb v hv
          | some actual =>
            simp only [he,pairFallibleFinish,PairFallibleOutcome.returned.injEq] at h
            rcases h with ⟨rfl,rfl⟩
            simp only [pairFallibleFinish]
            exact ⟨[],us,rfl,rfl,by simp⟩

theorem pairFallibleRun_first {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (t : Option (Fin 15)) (value : A)
    (h : (pairFallibleRun blocks batch actions tester ω).outcome = .returned t value) :
    ∃ before after, pairAcquisitionLooks = before ++ t::after ∧
      (pairFallibleRun blocks batch actions tester ω).completedLooks = before ++ [t] ∧
      ∀ u ∈ before, tester u (pairRecordPrefix (pairLookSampleSize u) ω) = .ok none :=
  pairFallibleRunFrom_first blocks batch actions tester ω pairAcquisitionLooks 0 t value h

theorem pairFallibleStep_noFault {X ε : Type*} (blocks start count : ℕ) (ω : ℕ → X) :
    pairFallibleStep blocks (pairFallibleNoFault : PairFallibleActions X ε) ω start count =
      ⟨pairFalliblePhaseState blocks start count .complete,none⟩ := rfl

theorem pairFallibleReadMore_noFault {X ε : Type*} (blocks start need : ℕ)
    (batch : PairAcquisitionBatch) (ω : ℕ → X) :
    (pairFallibleReadMore blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
      ω start need).failure = none := by
  induction need using Nat.strong_induction_on generalizing start with
  | h need ih =>
    by_cases hn : need = 0
    · simp [pairFallibleReadMore,hn]
    · have hp : 0 < min need batch.size :=
        lt_min (Nat.pos_of_ne_zero hn) batch.positive
      have hd : need-min need batch.size < need := Nat.sub_lt (Nat.pos_of_ne_zero hn) hp
      rw [pairFallibleReadMore]
      simp only [hn,↓reduceDIte,pairFallibleStep_noFault,pairFallibleReadMerge]
      exact ih _ hd (start+min need batch.size)

theorem pairFallibleReadMore_noFault_counters {X ε : Type*} (blocks start need : ℕ)
    (batch : PairAcquisitionBatch) (ω : ℕ → X) :
    (pairFallibleReadMore blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
      ω start need).readPrefix = start+need ∧
    (pairFallibleReadMore blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
      ω start need).deliveredPrefix = start+need ∧
    (pairFallibleReadMore blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
      ω start need).recordCharge = need :=
  pairFallibleReadMore_complete blocks batch pairFallibleNoFault ω start need
    (pairFallibleReadMore_noFault blocks start need batch ω)


theorem pairFallibleRunFrom_no_schedule_error {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X)
    (looks : List (Option (Fin 15))) (start : ℕ)
    (ho : pairAcquisitionOrdered start looks) (t : Option (Fin 15)) :
    (pairFallibleRunFrom blocks batch actions tester ω looks start).outcome ≠ .scheduleError t := by
  induction looks generalizing start with
  | nil => simp [pairFallibleRunFrom]
  | cons u us ih =>
    rw [pairFallibleRunFrom,if_pos ho.1]
    dsimp only
    cases hf : (pairFallibleReadMore blocks batch actions ω start
        (pairLookSampleSize u-start)).failure with
    | some err => rcases err with ⟨stage,err⟩; simp [pairFallibleFinish]
    | none =>
      have hp := (pairFallibleReadMore_complete blocks batch actions ω start
        (pairLookSampleSize u-start) hf).1
      rw [Nat.add_sub_of_le ho.1] at hp
      cases tester u (pairRecordPrefix (pairLookSampleSize u) ω) with
      | error err => simp [pairFallibleFinish]
      | ok value =>
        cases value with
        | some _ => simp [pairFallibleFinish]
        | none => exact ih _ (by simpa only [hp] using ho.2)

theorem pairFallibleRun_no_schedule_error {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions X ε)
    (tester : PairFallibleTester X ε A) (ω : ℕ → X) (t : Option (Fin 15)) :
    (pairFallibleRun blocks batch actions tester ω).outcome ≠ .scheduleError t :=
  pairFallibleRunFrom_no_schedule_error blocks batch actions tester ω _ _
    pairAcquisitionLooks_ordered t

private def pairFallibleFinalPrefix : List (Option (Fin 15)) → ℕ → ℕ
  | [], start => start
  | t::ts, _ => pairFallibleFinalPrefix ts (pairLookSampleSize t)

private theorem pairFallibleNoFaultNext_spec {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (ω : ℕ → X)
    (looks : List (Option (Fin 15))) (start : ℕ)
    (ho : pairAcquisitionOrdered start looks) :
    let r := pairFallibleRunFrom blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
      (fun _ _ => .ok (none : Option A)) ω looks start
    r.outcome = .abstained ∧ r.readPrefix = pairFallibleFinalPrefix looks start ∧
      r.deliveredPrefix = pairFallibleFinalPrefix looks start ∧
      start+r.recordCharge = pairFallibleFinalPrefix looks start ∧ r.completedLooks = looks := by
  induction looks generalizing start with
  | nil => simp [pairFallibleRunFrom,pairFallibleFinalPrefix]
  | cons t ts ih =>
    dsimp only
    rw [pairFallibleRunFrom,if_pos ho.1]
    simp only [pairFallibleReadMore_noFault]
    have hc := pairFallibleReadMore_noFault_counters (ε := ε) blocks start
      (pairLookSampleSize t-start) batch ω
    have hp : (pairFallibleReadMore blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
        ω start (pairLookSampleSize t-start)).readPrefix = pairLookSampleSize t := by
      simpa only [Nat.add_sub_of_le ho.1] using hc.1
    have hh := ih (pairLookSampleSize t) ho.2
    dsimp only at hh
    simp only [pairFallibleRunMerge,pairFallibleMergeState,pairFallibleFinalPrefix,hp]
    refine ⟨hh.1,hh.2.1,hh.2.2.1,?_,by rw [hh.2.2.2.2]⟩
    have hlast := hh.2.2.2.1
    have hcount := hc.2.2
    have hstart := ho.1
    omega

/-- A real public-schedule run with no faults and no candidates reaches the cap. -/
theorem pairFallibleRun_noFault_next {X ε A : Type*} (blocks : ℕ)
    (batch : PairAcquisitionBatch) (ω : ℕ → X) :
    let r := pairFallibleRun blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
      (fun _ _ => .ok (none : Option A)) ω
    r.outcome = .abstained ∧ r.readPrefix = 2^19 ∧ r.deliveredPrefix = 2^19 ∧
      r.recordCharge = 2^19 ∧ r.wordCharge = (blocks+1)*2^19 ∧
      r.completedLooks = pairAcquisitionLooks := by
  have hp : pairFallibleFinalPrefix pairAcquisitionLooks 0 = 2^19 := by
    norm_num [pairFallibleFinalPrefix,pairAcquisitionLooks,List.finRange,
      pairLookSampleSize,pairPositiveSampleSize]
  have h := pairFallibleNoFaultNext_spec (ε := ε) (A := A) blocks batch ω
    pairAcquisitionLooks 0 pairAcquisitionLooks_ordered
  dsimp only at h ⊢
  rw [hp] at h
  have hr : (pairFallibleRun blocks batch (pairFallibleNoFault : PairFallibleActions X ε)
      (fun _ _ => .ok (none : Option A)) ω).recordCharge = 2^19 := by
    simpa [pairFallibleRun] using h.2.2.2.1
  exact ⟨h.1,h.2.1,h.2.2.1,hr,by rw [pairFallibleRun_words,hr],h.2.2.2.2⟩

end Qatlib.QuantumParameterGeneration
