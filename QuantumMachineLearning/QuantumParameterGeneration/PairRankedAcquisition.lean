module

public import QuantumMachineLearning.QuantumParameterGeneration.PairRankedPolicy
public import QuantumMachineLearning.QuantumParameterGeneration.PairFallibleAcquisition
public import QuantumMachineLearning.QuantumParameterGeneration.PairCheckedPipeline

/-!
# Ranked payloads with explicit evaluation failures and the same paid acquisition

An evaluated candidate table can fail; the concrete tester preserves that error
rather than turning it into missing candidates. Successful tables are ranked by
the actual score/byte/family key. The same fallible run supplies the returned
bytes, paid/delivered/incorporated prefixes and iid bad-return event.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

abbrev PairEvaluatedPrefixRows (X ι : Type*) (m : ℕ) (ε : Type*) :=
  (t : Option (Fin 15)) → (Fin (pairLookSampleSize t) → X) →
    Except ε (Fin m → Option (ι → PairDyadicRow))

/-- This total view is for certificate/statistical interfaces, not error control flow. -/
def pairEvaluatedRows {X ι ε : Type*} {m : ℕ}
    (rows : PairEvaluatedPrefixRows X ι m ε) : PairOptionalPrefixRows X ι m :=
  fun t v j => match rows t v with
    | .error _ => none
    | .ok table => table j

inductive PairRankedError (ε : Type*)
  | invalidBlocks
  | invalidTolerance
  | sourceFailure (error : ε)
  | evaluationFailure (error : ε)
  deriving DecidableEq, Repr

def pairRankedLiftSource {ε α : Type*} : Except ε α → Except (PairRankedError ε) α
  | .error err => .error (.sourceFailure err)
  | .ok value => .ok value

def pairRankedSourceActions {X ε : Type*} (actions : PairFallibleActions X ε) :
    PairFallibleActions X (PairRankedError ε) :=
  ⟨fun start count => pairRankedLiftSource (actions.beforeCharge start count),
   fun start count v => pairRankedLiftSource (actions.encode start count v),
   fun start count v => pairRankedLiftSource (actions.incorporate start count v)⟩

noncomputable def pairRankedTester {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) :
    PairFallibleTester (PairIntegerRecord b) (PairRankedError ε) (PairCheckedPacket m) :=
  fun t v =>
    if 1 ≤ b ∧ b ≤ 10 then
      if 0 < η then
        match rows t v with
        | .error err => .error (.evaluationFailure err)
        | .ok _ =>
          match pairRankedLookChoose (pairIntegerDecodeEquiv b) r
              (pairEvaluatedRows rows) allowed η (pairCheckedPrefixStream v) t with
          | none => .ok none
          | some item => .ok (some ⟨item.index,item.payload⟩)
      else .error .invalidTolerance
    else .error .invalidBlocks

theorem pairRankedTester_invalidBlocks {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (hb : ¬ (1 ≤ b ∧ b ≤ 10))
    (t : Option (Fin 15)) (v : Fin (pairLookSampleSize t) → PairIntegerRecord b) :
    pairRankedTester r rows allowed η t v = .error .invalidBlocks := by
  simp [pairRankedTester,hb]

theorem pairRankedTester_invalidTolerance {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (hb : 1 ≤ b ∧ b ≤ 10) (hη : η ≤ 0)
    (t : Option (Fin 15)) (v : Fin (pairLookSampleSize t) → PairIntegerRecord b) :
    pairRankedTester r rows allowed η t v = .error .invalidTolerance := by
  simp [pairRankedTester,hb,not_lt.mpr hη]

theorem pairRankedTester_evaluation_error {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (hb : 1 ≤ b ∧ b ≤ 10) (hη : 0 < η)
    (t : Option (Fin 15)) (v : Fin (pairLookSampleSize t) → PairIntegerRecord b)
    (err : ε) (h : rows t v = .error err) :
    pairRankedTester r rows allowed η t v = .error (.evaluationFailure err) := by
  simp [pairRankedTester,hb,hη,h]

theorem pairRankedTester_selected {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (t : Option (Fin 15)) (v : Fin (pairLookSampleSize t) → PairIntegerRecord b)
    (packet : PairCheckedPacket m)
    (h : pairRankedTester r rows allowed η t v = .ok (some packet)) :
    1 ≤ b ∧ b ≤ 10 ∧ 0 < η ∧ ∃ item,
      pairRankedLookChoose (pairIntegerDecodeEquiv b) r (pairEvaluatedRows rows)
        allowed η (pairCheckedPrefixStream v) t = some item ∧
      packet = ⟨item.index,item.payload⟩ := by
  unfold pairRankedTester at h
  split_ifs at h with hb hη
  · cases he : rows t v with
    | error err => rw [he] at h; cases h
    | ok table =>
      rw [he] at h
      dsimp only at h
      cases hs : pairRankedLookChoose (pairIntegerDecodeEquiv b) r (pairEvaluatedRows rows)
          allowed η (pairCheckedPrefixStream v) t with
      | none => rw [hs] at h; cases h
      | some item =>
        rw [hs] at h
        have hp : packet = ⟨item.index,item.payload⟩ := (Option.some.inj (Except.ok.inj h)).symm
        exact ⟨hb.1,hb.2,hη,item,rfl,hp⟩

noncomputable def pairRankedRun {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b) :
    PairFallibleResult (PairRankedError ε) (PairCheckedPacket m) :=
  pairFallibleRun b batch (pairRankedSourceActions actions) (pairRankedTester r rows allowed η) ω

theorem pairRankedRun_selected {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet) :
    1 ≤ b ∧ b ≤ 10 ∧ 0 < η ∧ ∃ item,
      pairRankedLookChoose (pairIntegerDecodeEquiv b) r (pairEvaluatedRows rows)
        allowed η ω t = some item ∧
      packet = ⟨item.index,item.payload⟩ ∧
      (pairRankedRun r rows allowed η batch actions ω).readPrefix = pairLookSampleSize t ∧
      (pairRankedRun r rows allowed η batch actions ω).deliveredPrefix = pairLookSampleSize t ∧
      (pairRankedRun r rows allowed η batch actions ω).recordCharge = pairLookSampleSize t ∧
      (pairRankedRun r rows allowed η batch actions ω).wordCharge = (b+1)*pairLookSampleSize t := by
  have hr := pairFallibleRun_returned b batch (pairRankedSourceActions actions)
    (pairRankedTester r rows allowed η) ω t packet h
  rcases pairRankedTester_selected r rows allowed η t _ packet hr.1 with
    ⟨hb0,hb10,hη,item,hs,hp⟩
  have he := pairRankedLookChoose_congr (pairIntegerDecodeEquiv b) r
    (pairEvaluatedRows rows) allowed η t
    (pairCheckedPrefixStream_agrees (n := pairLookSampleSize t) ω)
  rw [he] at hs
  exact ⟨hb0,hb10,hη,item,hs,hp,hr.2⟩

theorem pairRankedRun_returned {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet) :
    1 ≤ b ∧ b ≤ 10 ∧ ∃ q : Fin b → PairDyadicRow,
      pairEligibleRowsAt (pairEvaluatedRows rows) ω t packet.index = some q ∧
      pairPayloadDecode b packet.payload = some (List.ofFn q) ∧
      packet.payload.length = pairPayloadByteCount b ∧
      (∃ score, pairEligibleCertificate (pairIntegerDecodeEquiv b) r
        (pairEvaluatedRows rows) ω t packet.index = some score ∧ score ≤ η^2) ∧
      (pairRankedRun r rows allowed η batch actions ω).readPrefix = pairLookSampleSize t ∧
      (pairRankedRun r rows allowed η batch actions ω).deliveredPrefix = pairLookSampleSize t ∧
      (pairRankedRun r rows allowed η batch actions ω).recordCharge = pairLookSampleSize t ∧
      (pairRankedRun r rows allowed η batch actions ω).wordCharge = (b+1)*pairLookSampleSize t := by
  rcases pairRankedRun_selected r rows allowed η batch actions ω t packet h with
    ⟨hb0,hb10,_,item,hs,rfl,hcost⟩
  rcases pairRankedLookChoose_returned (pairIntegerDecodeEquiv b) r
    (pairEvaluatedRows rows) allowed η ω t item hs with ⟨_,q,hq,hscore,hpayload,_,hη⟩
  refine ⟨hb0,hb10,q,hq,?_,?_,⟨item.score,hscore,hη⟩,hcost⟩
  · rw [hpayload]
    simpa only [List.length_ofFn] using pairPayloadDecode_bytes (List.ofFn q)
      (by simpa only [List.length_ofFn] using hb0)
      (by simpa only [List.length_ofFn] using hb10)
  · rw [hpayload,pairPayloadBytes_length,List.length_ofFn]

theorem pairRankedRun_minimal {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet) :
    ∃ item : PairRankedItem ℝ (Fin m), packet = ⟨item.index,item.payload⟩ ∧
      ∀ other ∈ pairRankedLookItems (pairIntegerDecodeEquiv b) r
        (pairEvaluatedRows rows) allowed ω t, pairRankedKey item ≤ pairRankedKey other := by
  rcases pairRankedRun_selected r rows allowed η batch actions ω t packet h with
    ⟨_,_,_,item,hs,hp,_⟩
  exact ⟨item,hp,fun other hm => pairRankedLookChoose_key_le
    (pairIntegerDecodeEquiv b) r (pairEvaluatedRows rows) allowed η ω t item other hs hm⟩

theorem pairRankedRun_payload_law {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet) :
    ∃ q : Fin b → PairDyadicRow,
      pairPayloadDecode b packet.payload = some (List.ofFn q) ∧
      (∀ z : PairIntegerRecord b, 0 ≤ pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) ∧
      (∑ z : PairIntegerRecord b, pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) = 1 := by
  rcases pairRankedRun_returned r rows allowed η batch actions ω t packet h with
    ⟨_, _, q, _, hq, _⟩
  exact ⟨q, hq, pairDyadicRecordProb_is_law (pairIntegerDecodeEquiv b) q⟩

noncomputable def pairRankedPick {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b) :
    Option (Option (Fin 15) × Fin m) :=
  match (pairRankedRun r rows allowed η batch actions ω).outcome with
  | .returned t packet => some (t, packet.index)
  | _ => none

theorem pairRankedPick_eq_some {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (j : Fin m) :
    pairRankedPick r rows allowed η batch actions ω = some (t,j) ↔
      ∃ packet, (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet ∧
        packet.index = j := by
  cases ho : (pairRankedRun r rows allowed η batch actions ω).outcome with
  | returned u packet =>
    simp only [pairRankedPick, ho, Option.some.injEq, Prod.mk.injEq,
      PairFallibleOutcome.returned.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨packet, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨rfl, rfl⟩, hj⟩
      exact ⟨rfl, hj⟩
  | abstained => simp [pairRankedPick, ho]
  | drawError stage look err => simp [pairRankedPick, ho]
  | testError look err => simp [pairRankedPick, ho]
  | scheduleError look => simp [pairRankedPick, ho]

theorem pairRankedPick_accepts {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (j : Fin m)
    (h : pairRankedPick r rows allowed η batch actions ω = some (t,j)) :
    pairPrefixCombinedScore (pairIntegerDecodeEquiv b) r (pairEligibleFits (pairEvaluatedRows rows)) ω t j ≤ η^2 := by
  rcases (pairRankedPick_eq_some r rows allowed η batch actions ω t j).mp h with ⟨packet, hp, rfl⟩
  rcases pairRankedRun_returned r rows allowed η batch actions ω t packet hp with
    ⟨_, _, _, _, _, _, ⟨score, hs, hη⟩, _⟩
  exact ((pairEligibleCertificate_eq_some (pairIntegerDecodeEquiv b) r (pairEvaluatedRows rows) ω t packet.index score).mp
    hs).2.2.2.2.trans_le hη

def pairRankedBadReturn {b m : ℕ} {ε : Type*} (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) : Set (ℕ → PairIntegerRecord b) :=
  pairAdaptiveBadReturn (pairIntegerDecodeEquiv b) (θ 0) (θ 1) (θ 2)
    (pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) 0) (pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) 1)
    (pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) 2) (pairRankedPick r rows allowed η batch actions) η

/-- This event speaks directly about decoding the actual returned bytes. -/
def pairRankedBytesBadReturn {b m : ℕ} {ε : Type*} (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) : Set (ℕ → PairIntegerRecord b) :=
  {ω | ∃ (t : Option (Fin 15)) (packet : PairCheckedPacket m) (q : Fin b → PairDyadicRow),
    (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet ∧
      pairPayloadDecode b packet.payload = some (List.ofFn q) ∧
      η < pairNormalizedRMS (pairIntegerDecodeEquiv b) (θ 0) (θ 1) (θ 2)
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2)}

theorem pairRankedBytesBadReturn_eq {b m : ℕ} {ε : Type*} (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) :
    pairRankedBytesBadReturn θ r rows allowed η batch actions =
      pairRankedBadReturn θ r rows allowed η batch actions := by
  ext ω
  constructor
  · rintro ⟨t, packet, q, hp, hd, herr⟩
    rcases pairRankedRun_returned r rows allowed η batch actions ω t packet hp with
      ⟨_, _, q', hq', hd', _⟩
    have hqq : q' = q := List.ofFn_injective (Option.some.inj (hd'.symm.trans hd))
    subst q'
    refine ⟨t, packet.index, (pairRankedPick_eq_some r rows allowed η batch actions ω t packet.index).mpr
      ⟨packet, hp, rfl⟩, ?_⟩
    have hf (k : Fin 3) : pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) k ω t packet.index =
        fun i => pairDyadicMoment (q i) k :=
      funext fun i => pairEligibleFits_of_some (pairEvaluatedRows rows) ω t packet.index q hq' k i
    simpa only [hf] using herr
  · rintro ⟨t, j, hp, herr⟩
    rcases (pairRankedPick_eq_some r rows allowed η batch actions ω t j).mp hp with ⟨packet, hout, rfl⟩
    rcases pairRankedRun_returned r rows allowed η batch actions ω t packet hout with
      ⟨_, _, q, hq, hd, _⟩
    refine ⟨t, packet, q, hout, hd, ?_⟩
    have hf (k : Fin 3) : pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) k ω t packet.index =
        fun i => pairDyadicMoment (q i) k :=
      funext fun i => pairEligibleFits_of_some (pairEvaluatedRows rows) ω t packet.index q hq k i
    simpa only [hf] using herr

/-- No external acceptance proof: a successful sequential byte return supplies it. -/
theorem measure_pairRankedBytesBadReturn_le {b m : ℕ} {ε : Type*}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (θ : Fin 3 → Fin b → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin b)) /
      pairPositiveSampleSize t) ≤ r t)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (hη : 0 ≤ η)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) :
    (pairRecordIID (pairIntegerDecodeEquiv b) θ hp)
      (pairRankedBytesBadReturn θ r rows allowed η batch actions) ≤ (1/40:ℝ≥0∞) := by
  rw [pairRankedBytesBadReturn_eq]
  exact measure_pairRecordIIDBadReturn_le_combined (pairIntegerDecodeEquiv b) θ hp hθ r hr
    (pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) 0) (pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) 1)
    (pairPrefixFit (pairEligibleFits (pairEvaluatedRows rows)) 2) (pairRankedPick r rows allowed η batch actions) η hη
    (fun ω t j h => pairRankedPick_accepts r rows allowed η batch actions ω t j h)

theorem pairRankedRun_returned_prefix {b m : ℕ} {ε : Type*} (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (t : Option (Fin 15))
    (packet : PairCheckedPacket m) (ω ω' : ℕ → PairIntegerRecord b)
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet ↔
      (pairRankedRun r rows allowed η batch actions ω').outcome = .returned t packet := by
  constructor
  · intro hr
    have hn := (pairFallibleRun_returned b batch (pairRankedSourceActions actions)
      (pairRankedTester r rows allowed η) ω t packet hr).2.2.2.1
    have he := pairFallibleRun_prefix_congr b batch (pairRankedSourceActions actions)
      (pairRankedTester r rows allowed η) ω ω'
      (fun z hz => h z (by simpa only [hn] using hz))
    change pairRankedRun r rows allowed η batch actions ω =
      pairRankedRun r rows allowed η batch actions ω' at he
    rw [← he]
    exact hr
  · intro hr
    have hn := (pairFallibleRun_returned b batch (pairRankedSourceActions actions)
      (pairRankedTester r rows allowed η) ω' t packet hr).2.2.2.1
    have he := pairFallibleRun_prefix_congr b batch (pairRankedSourceActions actions)
      (pairRankedTester r rows allowed η) ω' ω
      (fun z hz => (h z (by simpa only [hn] using hz)).symm)
    change pairRankedRun r rows allowed η batch actions ω' =
      pairRankedRun r rows allowed η batch actions ω at he
    rw [← he]
    exact hr

theorem measurableSet_pairRankedRun_returned {b m : ℕ} {ε : Type*}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (r : Fin 15 → ℝ) (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) (t : Option (Fin 15))
    (packet : PairCheckedPacket m) :
    MeasurableSet {ω | (pairRankedRun r rows allowed η batch actions ω).outcome = .returned t packet} :=
  measurableSet_of_pairPrefix (pairLookSampleSize t) _
    (fun ω ω' h => pairRankedRun_returned_prefix r rows allowed η batch actions t packet ω ω' h)

theorem measurableSet_pairRankedBytesBadReturn {b m : ℕ} {ε : Type*}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) :
    MeasurableSet (pairRankedBytesBadReturn θ r rows allowed η batch actions) := by
  apply measurableSet_of_pairPrefix (2^19)
  intro ω ω' h
  constructor
  · rintro ⟨t, packet, q, hout, hd, herr⟩
    exact ⟨t, packet, q,
      (pairRankedRun_returned_prefix r rows allowed η batch actions t packet ω ω'
        (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))).mp hout, hd, herr⟩
  · rintro ⟨t, packet, q, hout, hd, herr⟩
    exact ⟨t, packet, q,
      (pairRankedRun_returned_prefix r rows allowed η batch actions t packet ω ω'
        (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))).mpr hout, hd, herr⟩

end Qatlib.QuantumParameterGeneration
