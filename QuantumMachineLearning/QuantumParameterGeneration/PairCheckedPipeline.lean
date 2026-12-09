module

public import QuantumMachineLearning.QuantumParameterGeneration.PairPayloadBytes
public import QuantumMachineLearning.QuantumParameterGeneration.PairEligiblePolicy
public import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord
public import QuantumMachineLearning.QuantumParameterGeneration.PairPhysicalFeasibility
public import QuantumMachineLearning.QuantumParameterGeneration.PairAcquisitionTrace

/-!
# Checked bytes, concrete feasibility, and the same sequential acquisition run

A prefix-only tester checks raw intervals, optional lawful rows, rounded source
endpoints and an explicit physical witness. It returns actual byte lists. The
sequential reader supplies the returned prefix and its separately accumulated
record/word charges. Statistical statements concern these returned payloads on
the complete integer-record iid space, with the outward radius assumption kept.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

def pairWitnessPhysical {ι : Type*} (l u : Fin 3 → ι → ℝ) : Prop :=
  ∀ i, pairSpinAdmissible (pairZeroClamp (l 0 i) (u 0 i))
    (pairZeroClamp (l 1 i) (u 1 i)) (pairZeroClamp (l 2 i) (u 2 i))

theorem pairEligiblePhysical_iff_witness {ι : Type*} (l u : Fin 3 → ι → ℝ)
    (h : pairEligibleBoxBounds l u) :
    pairEligiblePhysical l u ↔ pairWitnessPhysical l u := by
  constructor
  · intro hp i
    exact (pairPhysicalBox_nonempty_iff_witness _ _ _ _ _ _
      (h 0 i) (h 1 i) (h 2 i)).mp (hp i)
  · intro hp i
    exact (pairPhysicalBox_nonempty_iff_witness _ _ _ _ _ _
      (h 0 i) (h 1 i) (h 2 i)).mpr (hp i)

/-- The low-level check now evaluates a fixed witness, not an existential guard. -/
noncomputable def pairWitnessCheckedCombined {ι : Type*} [Fintype ι]
    (l u f : Fin 3 → ι → ℝ) : Option ℝ :=
  if pairEligibleBoxBounds l u ∧ pairWitnessPhysical l u then
    some (pairCombinedBound (l 0) (u 0) (l 1) (u 1) (l 2) (u 2) (f 0) (f 1) (f 2))
  else none

theorem pairWitnessCheckedCombined_eq {ι : Type*} [Fintype ι]
    (l u f : Fin 3 → ι → ℝ) :
    pairWitnessCheckedCombined l u f = pairCheckedCombined l u f := by
  by_cases hb : pairEligibleBoxBounds l u
  · unfold pairWitnessCheckedCombined pairCheckedCombined
    rw [pairEligiblePhysical_iff_witness l u hb]
  · simp [pairWitnessCheckedCombined, pairCheckedCombined, hb]

noncomputable def pairWitnessCertificate {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) : Option ℝ :=
  if pairEligibleRawValid e r ω t ∧ (pairEligibleRowsAt rows ω t j).isSome then
    pairWitnessCheckedCombined (pairEligibleGridLower e r ω t) (pairEligibleGridUpper e r ω t)
      (fun k => pairPrefixFit (pairEligibleFits rows) k ω t j)
  else none

theorem pairWitnessCertificate_eq {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) :
    pairWitnessCertificate e r rows ω t j = pairEligibleCertificate e r rows ω t j := by
  simp only [pairWitnessCertificate, pairEligibleCertificate, pairWitnessCheckedCombined_eq]

/-- The suffix is only a mathematical filler; the tester receives a finite prefix. -/
def pairCheckedPrefixStream {b n : ℕ} (v : Fin n → PairIntegerRecord b) :
    ℕ → PairIntegerRecord b :=
  fun z => if h : z < n then v ⟨z, h⟩ else 0

theorem pairCheckedPrefixStream_prefix {b n : ℕ} (v : Fin n → PairIntegerRecord b) :
    pairRecordPrefix n (pairCheckedPrefixStream v) = v := by
  funext i
  simp [pairRecordPrefix, pairCheckedPrefixStream]

theorem pairCheckedPrefixStream_agrees {b n : ℕ} (ω : ℕ → PairIntegerRecord b) :
    ∀ z < n, pairCheckedPrefixStream (pairRecordPrefix n ω) z = ω z := by
  intro z hz
  simp [pairCheckedPrefixStream, pairRecordPrefix, hz]

structure PairCheckedPacket (m : ℕ) where
  index : Fin m
  payload : List PairPayloadByte
  deriving DecidableEq, Repr

noncomputable def pairCheckedLookIndex {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) : Option (Fin m) :=
  pairFirstHit (fun j => ∃ score,
    pairWitnessCertificate (pairIntegerDecodeEquiv b) r rows ω t j = some score ∧ score ≤ η^2)

theorem pairCheckedLookIndex_accepts {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (j : Fin m)
    (h : pairCheckedLookIndex r rows η ω t = some j) :
    ∃ score, pairEligibleCertificate (pairIntegerDecodeEquiv b) r rows ω t j =
      some score ∧ score ≤ η^2 := by
  have ha := ((pairFirstHit_eq_some _ _).mp h).1
  simpa only [pairWitnessCertificate_eq] using ha

/-- Invalid block count is a tester error; ordinary missing/ineligible rows continue. -/
noncomputable def pairCheckedTester {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ) :
    PairAcquisitionTester (PairIntegerRecord b) (PairCheckedPacket m) :=
  fun t v =>
    if 1 ≤ b ∧ b ≤ 10 then
      match pairCheckedLookIndex r rows η (pairCheckedPrefixStream v) t with
      | none => .next
      | some j =>
        match rows t v j with
        | none => .next
        | some q => .returned ⟨j, pairPayloadBytes (List.ofFn q)⟩
    else .error

theorem pairCheckedTester_returned {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (t : Option (Fin 15)) (v : Fin (pairLookSampleSize t) → PairIntegerRecord b)
    (packet : PairCheckedPacket m) (h : pairCheckedTester r rows η t v = .returned packet) :
    1 ≤ b ∧ b ≤ 10 ∧ ∃ q : Fin b → PairDyadicRow,
      rows t v packet.index = some q ∧
      packet.payload = pairPayloadBytes (List.ofFn q) ∧
      ∃ score, pairEligibleCertificate (pairIntegerDecodeEquiv b) r rows
        (pairCheckedPrefixStream v) t packet.index = some score ∧ score ≤ η^2 := by
  unfold pairCheckedTester at h
  by_cases hb : 1 ≤ b ∧ b ≤ 10
  · rw [if_pos hb] at h
    cases hi : pairCheckedLookIndex r rows η (pairCheckedPrefixStream v) t with
    | none => rw [hi] at h; cases h
    | some j =>
      rw [hi] at h
      dsimp only at h
      cases hq : rows t v j with
      | none => rw [hq] at h; cases h
      | some q =>
        rw [hq] at h
        have he := PairAcquisitionDecision.returned.inj h
        subst packet
        exact ⟨hb.1, hb.2, q, hq, rfl,
          pairCheckedLookIndex_accepts r rows η (pairCheckedPrefixStream v) t j hi⟩
  · rw [if_neg hb] at h
    cases h

noncomputable def pairCheckedRun {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (ω : ℕ → PairIntegerRecord b) :
    PairAcquisitionResult (PairCheckedPacket m) :=
  pairAcquisitionRun b batch available (pairCheckedTester r rows η) ω

/-- The returned byte list and the accepted candidate come from the same run. -/
theorem pairCheckedRun_returned {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairCheckedRun r rows η batch available ω).outcome = .returned t packet) :
    1 ≤ b ∧ b ≤ 10 ∧ ∃ q : Fin b → PairDyadicRow,
      pairEligibleRowsAt rows ω t packet.index = some q ∧
      pairPayloadDecode b packet.payload = some (List.ofFn q) ∧
      packet.payload.length = pairPayloadByteCount b ∧
      (∃ score, pairEligibleCertificate (pairIntegerDecodeEquiv b) r rows ω t packet.index =
        some score ∧ score ≤ η^2) ∧
      (pairCheckedRun r rows η batch available ω).readPrefix = pairLookSampleSize t ∧
      (pairCheckedRun r rows η batch available ω).recordCharge = pairLookSampleSize t ∧
      (pairCheckedRun r rows η batch available ω).wordCharge = (b+1)*pairLookSampleSize t := by
  have hr := pairAcquisitionRun_returned b batch available (pairCheckedTester r rows η) ω t packet h
  rcases pairCheckedTester_returned r rows η t _ packet hr.1 with
    ⟨hb0, hb10, q, hq, hp, score, hs, hη⟩
  have he := pairEligibleCertificate_congr (pairIntegerDecodeEquiv b) r rows t packet.index
    (pairCheckedPrefixStream_agrees (n := pairLookSampleSize t) ω)
  rw [he] at hs
  refine ⟨hb0, hb10, q, hq, ?_, ?_, ⟨score, hs, hη⟩, hr.2, ?_, ?_⟩
  · rw [hp]
    simpa only [List.length_ofFn] using pairPayloadDecode_bytes (List.ofFn q)
      (by simpa only [List.length_ofFn] using hb0)
      (by simpa only [List.length_ofFn] using hb10)
  · rw [hp, pairPayloadBytes_length, List.length_ofFn]
  · exact (pairAcquisitionRun_records b batch available (pairCheckedTester r rows η) ω).trans hr.2
  · rw [pairCheckedRun, pairAcquisitionRun_words, hr.2]

theorem pairCheckedRun_payload_law {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairCheckedRun r rows η batch available ω).outcome = .returned t packet) :
    ∃ q : Fin b → PairDyadicRow,
      pairPayloadDecode b packet.payload = some (List.ofFn q) ∧
      (∀ z : PairIntegerRecord b, 0 ≤ pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) ∧
      (∑ z : PairIntegerRecord b, pairIntegerProbability
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) z) = 1 := by
  rcases pairCheckedRun_returned r rows η batch available ω t packet h with
    ⟨_, _, q, _, hq, _⟩
  exact ⟨q, hq, pairDyadicRecordProb_is_law (pairIntegerDecodeEquiv b) q⟩

noncomputable def pairCheckedPick {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (ω : ℕ → PairIntegerRecord b) :
    Option (Option (Fin 15) × Fin m) :=
  match (pairCheckedRun r rows η batch available ω).outcome with
  | .returned t packet => some (t, packet.index)
  | _ => none

theorem pairCheckedPick_eq_some {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (j : Fin m) :
    pairCheckedPick r rows η batch available ω = some (t,j) ↔
      ∃ packet, (pairCheckedRun r rows η batch available ω).outcome = .returned t packet ∧
        packet.index = j := by
  cases ho : (pairCheckedRun r rows η batch available ω).outcome with
  | returned u packet =>
    simp only [pairCheckedPick, ho, Option.some.injEq, Prod.mk.injEq,
      PairAcquisitionOutcome.returned.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨packet, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨p, ⟨rfl, rfl⟩, hj⟩
      exact ⟨rfl, hj⟩
  | abstained => simp [pairCheckedPick, ho]
  | error stage look => simp [pairCheckedPick, ho]

theorem pairCheckedPick_accepts {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (j : Fin m)
    (h : pairCheckedPick r rows η batch available ω = some (t,j)) :
    pairPrefixCombinedScore (pairIntegerDecodeEquiv b) r (pairEligibleFits rows) ω t j ≤ η^2 := by
  rcases (pairCheckedPick_eq_some r rows η batch available ω t j).mp h with ⟨packet, hp, rfl⟩
  rcases pairCheckedRun_returned r rows η batch available ω t packet hp with
    ⟨_, _, _, _, _, _, ⟨score, hs, hη⟩, _⟩
  exact ((pairEligibleCertificate_eq_some (pairIntegerDecodeEquiv b) r rows ω t packet.index score).mp
    hs).2.2.2.2.trans_le hη

def pairCheckedBadReturn {b m : ℕ} (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) : Set (ℕ → PairIntegerRecord b) :=
  pairAdaptiveBadReturn (pairIntegerDecodeEquiv b) (θ 0) (θ 1) (θ 2)
    (pairPrefixFit (pairEligibleFits rows) 0) (pairPrefixFit (pairEligibleFits rows) 1)
    (pairPrefixFit (pairEligibleFits rows) 2) (pairCheckedPick r rows η batch available) η

/-- This event speaks directly about decoding the actual returned bytes. -/
def pairCheckedBytesBadReturn {b m : ℕ} (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) : Set (ℕ → PairIntegerRecord b) :=
  {ω | ∃ (t : Option (Fin 15)) (packet : PairCheckedPacket m) (q : Fin b → PairDyadicRow),
    (pairCheckedRun r rows η batch available ω).outcome = .returned t packet ∧
      pairPayloadDecode b packet.payload = some (List.ofFn q) ∧
      η < pairNormalizedRMS (pairIntegerDecodeEquiv b) (θ 0) (θ 1) (θ 2)
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2)}

theorem pairCheckedBytesBadReturn_eq {b m : ℕ} (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) :
    pairCheckedBytesBadReturn θ r rows η batch available =
      pairCheckedBadReturn θ r rows η batch available := by
  ext ω
  constructor
  · rintro ⟨t, packet, q, hp, hd, herr⟩
    rcases pairCheckedRun_returned r rows η batch available ω t packet hp with
      ⟨_, _, q', hq', hd', _⟩
    have hqq : q' = q := List.ofFn_injective (Option.some.inj (hd'.symm.trans hd))
    subst q'
    refine ⟨t, packet.index, (pairCheckedPick_eq_some r rows η batch available ω t packet.index).mpr
      ⟨packet, hp, rfl⟩, ?_⟩
    have hf (k : Fin 3) : pairPrefixFit (pairEligibleFits rows) k ω t packet.index =
        fun i => pairDyadicMoment (q i) k :=
      funext fun i => pairEligibleFits_of_some rows ω t packet.index q hq' k i
    simpa only [hf] using herr
  · rintro ⟨t, j, hp, herr⟩
    rcases (pairCheckedPick_eq_some r rows η batch available ω t j).mp hp with ⟨packet, hout, rfl⟩
    rcases pairCheckedRun_returned r rows η batch available ω t packet hout with
      ⟨_, _, q, hq, hd, _⟩
    refine ⟨t, packet, q, hout, hd, ?_⟩
    have hf (k : Fin 3) : pairPrefixFit (pairEligibleFits rows) k ω t packet.index =
        fun i => pairDyadicMoment (q i) k :=
      funext fun i => pairEligibleFits_of_some rows ω t packet.index q hq k i
    simpa only [hf] using herr

/-- No external acceptance proof: a successful sequential byte return supplies it. -/
theorem measure_pairCheckedBytesBadReturn_le {b m : ℕ}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (θ : Fin 3 → Fin b → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin b)) /
      pairPositiveSampleSize t) ≤ r t)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ) (hη : 0 ≤ η)
    (batch : PairAcquisitionBatch) (available : ℕ) :
    (pairRecordIID (pairIntegerDecodeEquiv b) θ hp)
      (pairCheckedBytesBadReturn θ r rows η batch available) ≤ (1/40:ℝ≥0∞) := by
  rw [pairCheckedBytesBadReturn_eq]
  exact measure_pairRecordIIDBadReturn_le_combined (pairIntegerDecodeEquiv b) θ hp hθ r hr
    (pairPrefixFit (pairEligibleFits rows) 0) (pairPrefixFit (pairEligibleFits rows) 1)
    (pairPrefixFit (pairEligibleFits rows) 2) (pairCheckedPick r rows η batch available) η hη
    (fun ω t j h => pairCheckedPick_accepts r rows η batch available ω t j h)

theorem pairCheckedRun_returned_prefix {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (t : Option (Fin 15))
    (packet : PairCheckedPacket m) (ω ω' : ℕ → PairIntegerRecord b)
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    (pairCheckedRun r rows η batch available ω).outcome = .returned t packet ↔
      (pairCheckedRun r rows η batch available ω').outcome = .returned t packet := by
  constructor
  · intro hr
    have hn := (pairAcquisitionRun_returned b batch available (pairCheckedTester r rows η)
      ω t packet hr).2
    have he := pairAcquisitionRun_prefix_congr b batch available (pairCheckedTester r rows η) ω ω'
      (fun z hz => h z (by simpa only [hn] using hz))
    change pairCheckedRun r rows η batch available ω =
      pairCheckedRun r rows η batch available ω' at he
    rw [← he]
    exact hr
  · intro hr
    have hn := (pairAcquisitionRun_returned b batch available (pairCheckedTester r rows η)
      ω' t packet hr).2
    have he := pairAcquisitionRun_prefix_congr b batch available (pairCheckedTester r rows η) ω' ω
      (fun z hz => (h z (by simpa only [hn] using hz)).symm)
    change pairCheckedRun r rows η batch available ω' =
      pairCheckedRun r rows η batch available ω at he
    rw [← he]
    exact hr

theorem measurableSet_pairCheckedRun_returned {b m : ℕ}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (r : Fin 15 → ℝ) (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) (t : Option (Fin 15))
    (packet : PairCheckedPacket m) :
    MeasurableSet {ω | (pairCheckedRun r rows η batch available ω).outcome = .returned t packet} :=
  measurableSet_of_pairPrefix (pairLookSampleSize t) _
    (fun ω ω' h => pairCheckedRun_returned_prefix r rows η batch available t packet ω ω' h)

theorem measurableSet_pairCheckedBytesBadReturn {b m : ℕ}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m) (η : ℝ)
    (batch : PairAcquisitionBatch) (available : ℕ) :
    MeasurableSet (pairCheckedBytesBadReturn θ r rows η batch available) := by
  apply measurableSet_of_pairPrefix (2^19)
  intro ω ω' h
  constructor
  · rintro ⟨t, packet, q, hout, hd, herr⟩
    exact ⟨t, packet, q,
      (pairCheckedRun_returned_prefix r rows η batch available t packet ω ω'
        (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))).mp hout, hd, herr⟩
  · rintro ⟨t, packet, q, hout, hd, herr⟩
    exact ⟨t, packet, q,
      (pairCheckedRun_returned_prefix r rows η batch available t packet ω ω'
        (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))).mpr hout, hd, herr⟩

end Qatlib.QuantumParameterGeneration
