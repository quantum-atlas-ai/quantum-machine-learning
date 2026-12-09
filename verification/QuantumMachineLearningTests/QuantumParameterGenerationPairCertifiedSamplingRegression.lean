import QuantumMachineLearning.QuantumParameterGeneration.PairCertifiedSampling

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Qatlib.QuantumParameterGeneration
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

-- Literal physical certificate for the actual three-way minimum.
example {ι : Type*} [Fintype ι] (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i)
    (hp : ∀ i, pairSpinAdmissible (a i) (b i) (c i)) :
    pairKernelContrast a b c u v w ≤
      min (pairBoxGramBound la ra lb rb lc rc u v w)
        (min (pairBoxExpansionBound la ra lb rb lc rc u v w)
          (pairPhysicalExpansionBound la ra lb rb lc rc u v w)) :=
  pairPhysicalBoxCertificate_combined la ra lb rb lc rc u v w a b c ha hb hc hp

private noncomputable def sourceMoments : Fin 3 → Fin 1 → ℝ :=
  fun k _ => if k.val = 2 then 0 else 1/2

private theorem source_physical (i : Fin 1) :
    pairSpinAdmissible (sourceMoments 0 i) (sourceMoments 1 i) (sourceMoments 2 i) := by
  norm_num [sourceMoments, pairSpinAdmissible]

private theorem source_range (k : Fin 3) (i : Fin 1) :
    sourceMoments k i ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
  fin_cases k <;> norm_num [sourceMoments, Set.mem_Icc]

private noncomputable def radiusPlan (t : Fin 15) : ℝ :=
  Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin 1)) / pairPositiveSampleSize t)

private noncomputable def fitFirst :
    (ℕ → PairParityRecord (Fin 1)) → Option (Fin 15) → Bool → Fin 1 → ℝ :=
  fun _ _ k _ => if k then 1/8 else 0

private noncomputable def fitZero :
    (ℕ → PairParityRecord (Fin 1)) → Option (Fin 15) → Bool → Fin 1 → ℝ :=
  fun _ _ _ _ => 0

-- Two public policies both return at N=0. Neither reads a future record.
private def choose (policy : Bool) :
    (ℕ → PairParityRecord (Fin 1)) → Option (Option (Fin 15) × Bool) :=
  fun _ => some (none, policy)

example (policy : Bool) (ω : ℕ → PairParityRecord (Fin 1)) :
    choose policy ω = some (none, policy) := rfl

example (ω : ℕ → PairParityRecord (Fin 1)) :
    fitFirst ω none true 0 ≠ fitFirst ω none false 0 := by
  norm_num [fitFirst]

-- The source is an actual measure on all 256 original records.
example : Fintype.card (PairParityRecord (Fin 1)) = 256 := by
  norm_num [pairParityRecord_card]

example :
    (∫ x : PairParityRecord (Fin 1),
      pairRecordMoment (pairParityRecordEquiv (Fin 1)) 0 0 x
      ∂pairRecordMeasure (pairParityRecordEquiv (Fin 1)) sourceMoments source_physical) = 1/2 := by
  rw [integral_pairRecordMoment]
  norm_num [sourceMoments]

example :
    iIndepFun (fun j (ω : ℕ → PairParityRecord (Fin 1)) => ω j)
      (pairRecordIID (pairParityRecordEquiv (Fin 1)) sourceMoments source_physical) :=
  pairRecordIID_independent _ _ _

private theorem acceptance (policy : Bool) (ω : ℕ → PairParityRecord (Fin 1))
    (t : Option (Fin 15)) (k : Bool) (hp : choose policy ω = some (t,k)) :
    pairCombinedBound
      (pairScheduledLower (pairRecordObservations (pairParityRecordEquiv (Fin 1)) (fun j ω => ω j) 0) radiusPlan ω t)
      (pairScheduledUpper (pairRecordObservations (pairParityRecordEquiv (Fin 1)) (fun j ω => ω j) 0) radiusPlan ω t)
      (pairScheduledLower (pairRecordObservations (pairParityRecordEquiv (Fin 1)) (fun j ω => ω j) 1) radiusPlan ω t)
      (pairScheduledUpper (pairRecordObservations (pairParityRecordEquiv (Fin 1)) (fun j ω => ω j) 1) radiusPlan ω t)
      (pairScheduledLower (pairRecordObservations (pairParityRecordEquiv (Fin 1)) (fun j ω => ω j) 2) radiusPlan ω t)
      (pairScheduledUpper (pairRecordObservations (pairParityRecordEquiv (Fin 1)) (fun j ω => ω j) 2) radiusPlan ω t)
      (fitFirst ω t k) (fitZero ω t k) (fitZero ω t k) ≤ (1:ℝ)^2 := by
  have ht : t = none := (congrArg Prod.fst (Option.some.inj hp)).symm
  subst t
  unfold pairCombinedBound
  apply le_trans (min_le_right _ _)
  apply le_trans (min_le_left _ _)
  cases k <;> norm_num [pairScheduledLower, pairScheduledUpper,
    pairBoxExpansionBound, pairExpansionBound, Fin.prod_univ_one,
    pairFitEnergy, pairBoxD, fitFirst, fitZero] <;> ring_nf <;> norm_num

-- Literal full-record bad-return event, under the constructed iid law.
-- This is a nonempty, nonuniform, genuinely returning example; eta=1 is a
-- consumer tolerance, not a claim about the smaller experiment tolerances.
example (policy : Bool) :
    (pairRecordIID (pairParityRecordEquiv (Fin 1)) sourceMoments source_physical)
      {ω | ∃ t k, choose policy ω = some (t,k) ∧
        (1:ℝ) < 256 *
          Real.sqrt ((∑ x : PairParityRecord (Fin 1),
            (pairParityProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) x -
              pairParityProbability (fitFirst ω t k) (fitZero ω t k) (fitZero ω t k) x)^2) / 256)} ≤
      (1/40:ℝ≥0∞) := by
  simpa only [Fintype.card_fin, show (2:ℝ)^(6*1+2) = 256 by norm_num] using
    measure_pairParityIIDBadReturn_le_combined sourceMoments source_physical source_range
      radiusPlan (fun _ => le_rfl) fitFirst fitZero fitZero (choose policy)
      1 (by norm_num) (acceptance policy)

#print axioms pairPhysicalBoxCertificate_combined
#print axioms measure_pairRecordIIDBadReturn_le_combined
#print axioms measure_pairParityIIDBadReturn_le_combined

end Qatlib.QuantumParameterGeneration
