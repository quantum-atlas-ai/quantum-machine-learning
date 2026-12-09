module

public import QuantumMachineLearning.QuantumParameterGeneration.PairRationalRadius
public import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerIntervals
public import QuantumMachineLearning.QuantumParameterGeneration.PairRankedAcquisition

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped ENNReal

/-!
# Actual arithmetic at the ranked byte-return boundary

The radius is computed by the proved rational logarithm and integer square-root
algorithms. Successful certificates use exactly the integer histogram box.
Neither an analytic-radius premise nor an endpoint-equality premise is supplied
by consumers. The probability statement still uses the existing iid record law.
-/

def pairCertifiedLogArgument (b : ℕ) : ℚ := 3600 * b

theorem pairCertifiedLogArgument_cast (b : ℕ) :
    (pairCertifiedLogArgument b : ℝ) = pairSamplingLogArgument (Fin b) := by
  simp [pairCertifiedLogArgument,pairSamplingLogArgument]
  ring

theorem pairCertifiedLogArgument_ge_one (b : ℕ) (hb : 1 ≤ b) :
    1 ≤ pairCertifiedLogArgument b := by
  have h : (1:ℚ) ≤ b := by exact_mod_cast hb
  dsimp [pairCertifiedLogArgument]
  linarith

def pairCertifiedRadius (b : ℕ) (t : Fin 15) : ℚ :=
  pairRationalRadius (pairPositiveSampleSize t) (pairCertifiedLogArgument b)

noncomputable def pairCertifiedRealRadius (b : ℕ) (t : Fin 15) : ℝ :=
  (pairCertifiedRadius b t : ℝ)

theorem pairCertifiedRadius_nonneg (b : ℕ) (t : Fin 15) :
    0 ≤ pairCertifiedRadius b t := pairRationalRadius_nonneg _ _

theorem pairCertifiedRadius_dominates (b : ℕ) (hb : 1 ≤ b) (t : Fin 15) :
    Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin b)) /
      pairPositiveSampleSize t) ≤ pairCertifiedRealRadius b t := by
  have h := pairRationalRadius_dominates (pairPositiveSampleSize t)
    (pairCertifiedLogArgument b) (pairPositiveSampleSize_pos t)
    (pairCertifiedLogArgument_ge_one b hb)
  rw [pairCertifiedLogArgument_cast] at h
  exact h

theorem pairCertifiedRadius_hoeffding (b : ℕ) (hb : 1 ≤ b) (t : Fin 15) :
    2 * Real.exp (-(pairPositiveSampleSize t : ℝ) *
      (pairCertifiedRealRadius b t) ^ 2 / 2) ≤
      2 / pairSamplingLogArgument (Fin b) := by
  have h := pairRationalRadius_hoeffding (pairPositiveSampleSize t)
    (pairCertifiedLogArgument b) (pairPositiveSampleSize_pos t)
    (pairCertifiedLogArgument_ge_one b hb)
  rw [pairCertifiedLogArgument_cast] at h
  exact h

/-- A valid certificate supplies an actually constructed integer box and its physical witness. -/
theorem pairCertifiedCertificate_integerBox {b m : ℕ}
    (rows : PairOptionalPrefixRows (PairIntegerRecord b) (Fin b) m)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (j : Fin m) (score : ℝ)
    (h : pairEligibleCertificate (pairIntegerDecodeEquiv b) (pairCertifiedRealRadius b)
      rows ω t j = some score) :
    ∃ B : PairIntegerBox b,
      pairIntegerPrefixBox (pairCertifiedRadius b) ω t = some B ∧
      pairIntegerBoxLower B =
        pairEligibleGridLower (pairIntegerDecodeEquiv b) (pairCertifiedRealRadius b) ω t ∧
      pairIntegerBoxUpper B =
        pairEligibleGridUpper (pairIntegerDecodeEquiv b) (pairCertifiedRealRadius b) ω t ∧
      pairEligibleBoxBounds (pairIntegerBoxLower B) (pairIntegerBoxUpper B) ∧
      pairWitnessPhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) := by
  have hc := (pairEligibleCertificate_eq_some _ _ _ _ _ _ _).mp h
  have hn : pairIntegerPrefixBox (pairCertifiedRadius b) ω t ≠ none := by
    intro he
    exact ((pairIntegerPrefixBox_eq_none_iff _ _ _).mp he) hc.1
  cases he : pairIntegerPrefixBox (pairCertifiedRadius b) ω t with
  | none => exact (hn he).elim
  | some B =>
    have hb := pairIntegerPrefixBox_cast (pairCertifiedRadius b) ω t B he
    have hphys : pairEligiblePhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) := by
      rw [hb.2.1,hb.2.2]
      exact hc.2.2.2.1
    exact ⟨B,rfl,hb.2.1,hb.2.2,pairIntegerPrefixBox_bounds _ _ _ _ he,
      (pairIntegerPrefixBox_physical_iff_witness _ _ _ _ he).mp hphys⟩

noncomputable def pairCertifiedRankedRun {b m : ℕ} {ε : Type*}
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b) :
    PairFallibleResult (PairRankedError ε) (PairCheckedPacket m) :=
  pairRankedRun (pairCertifiedRealRadius b) rows allowed η batch actions ω

/-- One successful run binds actual arithmetic, payload bytes, the cutoff, and exact charges. -/
theorem pairCertifiedRankedRun_returned {b m : ℕ} {ε : Type*}
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairCertifiedRankedRun rows allowed η batch actions ω).outcome = .returned t packet) :
    1 ≤ b ∧ b ≤ 10 ∧ ∃ (q : Fin b → PairDyadicRow) (B : PairIntegerBox b) (score : ℝ),
      pairEligibleRowsAt (pairEvaluatedRows rows) ω t packet.index = some q ∧
      pairPayloadDecode b packet.payload = some (List.ofFn q) ∧
      packet.payload.length = pairPayloadByteCount b ∧
      pairIntegerPrefixBox (pairCertifiedRadius b) ω t = some B ∧
      pairIntegerBoxLower B =
        pairEligibleGridLower (pairIntegerDecodeEquiv b) (pairCertifiedRealRadius b) ω t ∧
      pairIntegerBoxUpper B =
        pairEligibleGridUpper (pairIntegerDecodeEquiv b) (pairCertifiedRealRadius b) ω t ∧
      pairEligibleBoxBounds (pairIntegerBoxLower B) (pairIntegerBoxUpper B) ∧
      pairWitnessPhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) ∧
      pairEligibleCertificate (pairIntegerDecodeEquiv b) (pairCertifiedRealRadius b)
        (pairEvaluatedRows rows) ω t packet.index = some score ∧ score ≤ η^2 ∧
      (pairCertifiedRankedRun rows allowed η batch actions ω).readPrefix = pairLookSampleSize t ∧
      (pairCertifiedRankedRun rows allowed η batch actions ω).deliveredPrefix = pairLookSampleSize t ∧
      (pairCertifiedRankedRun rows allowed η batch actions ω).recordCharge = pairLookSampleSize t ∧
      (pairCertifiedRankedRun rows allowed η batch actions ω).wordCharge =
        (b+1)*pairLookSampleSize t := by
  rcases pairRankedRun_returned (pairCertifiedRealRadius b) rows allowed η batch actions ω t packet h
    with ⟨hb,hb10,q,hq,hd,hl,⟨score,hscore,hcut⟩,hcost⟩
  rcases pairCertifiedCertificate_integerBox (pairEvaluatedRows rows) ω t packet.index score hscore
    with ⟨B,hB,hlo,hhi,hbounds,hphys⟩
  exact ⟨hb,hb10,q,B,score,hq,hd,hl,hB,hlo,hhi,hbounds,hphys,hscore,hcut,hcost⟩

/-- The selected original candidate index is still minimal under the established ranked key. -/
theorem pairCertifiedRankedRun_minimal {b m : ℕ} {ε : Type*}
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (batch : PairAcquisitionBatch)
    (actions : PairFallibleActions (PairIntegerRecord b) ε) (ω : ℕ → PairIntegerRecord b)
    (t : Option (Fin 15)) (packet : PairCheckedPacket m)
    (h : (pairCertifiedRankedRun rows allowed η batch actions ω).outcome = .returned t packet) :
    ∃ item : PairRankedItem ℝ (Fin m), packet = ⟨item.index,item.payload⟩ ∧
      ∀ other ∈ pairRankedLookItems (pairIntegerDecodeEquiv b) (pairCertifiedRealRadius b)
        (pairEvaluatedRows rows) allowed ω t, pairRankedKey item ≤ pairRankedKey other :=
  pairRankedRun_minimal (pairCertifiedRealRadius b) rows allowed η batch actions ω t packet h

noncomputable def pairCertifiedBytesBadReturn {b m : ℕ} {ε : Type*}
    (θ : Fin 3 → Fin b → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) :
    Set (ℕ → PairIntegerRecord b) :=
  pairRankedBytesBadReturn θ (pairCertifiedRealRadius b) rows allowed η batch actions

theorem measurableSet_pairCertifiedBytesBadReturn {b m : ℕ} {ε : Type*}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (θ : Fin 3 → Fin b → ℝ)
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) :
    MeasurableSet (pairCertifiedBytesBadReturn θ rows allowed η batch actions) :=
  measurableSet_pairRankedBytesBadReturn θ (pairCertifiedRealRadius b) rows allowed η batch actions

/-- Actual dyadic arithmetic discharges hr; the bad event is about the bytes of this same run. -/
theorem measure_pairCertifiedBytesBadReturn_le {b m : ℕ} {ε : Type*}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (hb : 1 ≤ b) (θ : Fin 3 → Fin b → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (rows : PairEvaluatedPrefixRows (PairIntegerRecord b) (Fin b) m ε)
    (allowed : Fin m → Bool) (η : ℝ) (hη : 0 ≤ η)
    (batch : PairAcquisitionBatch) (actions : PairFallibleActions (PairIntegerRecord b) ε) :
    (pairRecordIID (pairIntegerDecodeEquiv b) θ hp)
      (pairCertifiedBytesBadReturn θ rows allowed η batch actions) ≤ (1/40:ℝ≥0∞) :=
  measure_pairRankedBytesBadReturn_le θ hp hθ (pairCertifiedRealRadius b)
    (pairCertifiedRadius_dominates b hb) rows allowed η hη batch actions

end Qatlib.QuantumParameterGeneration
