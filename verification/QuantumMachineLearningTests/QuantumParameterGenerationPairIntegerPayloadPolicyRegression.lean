import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerPayloadPolicy

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Qatlib.QuantumParameterGeneration
open scoped ENNReal
open MeasureTheory ProbabilityTheory

private abbrev Word := BitVec 8
local instance (n : ℕ) : MeasurableSpace (BitVec n) := ⊤
local instance (n : ℕ) : MeasurableSingletonClass (BitVec n) := ⟨fun _ => trivial⟩

-- Actual integer pivots distinguish the public (++,+-,-+,--) cell order.
example :
    pairIntegerCellIndex (0#8) (0 : Fin 1) = 0 ∧
    pairIntegerCellIndex (1#8) (0 : Fin 1) = 1 ∧
    pairIntegerCellIndex (8#8) (0 : Fin 1) = 2 ∧
    pairIntegerCellIndex (9#8) (0 : Fin 1) = 3 := by
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

example {b n : ℕ} (v : Fin n → PairIntegerRecord b) (i : Fin b) :
    (∑ k, pairIntegerPrefixCounts v i k) = n :=
  pairIntegerPrefixCounts_sum v i

example {b n : ℕ} (v : Fin n → PairIntegerRecord b) (hn : 0 < n)
    (i : Fin b) (k : Fin 4) :
    |(pairDyadicCounts (pairIntegerEmpiricalRow v i) k : ℝ) / 4096 -
      (pairIntegerPrefixCounts v i k : ℝ) / n| ≤ 1/4096 :=
  pairIntegerEmpiricalRow_error v hn i k

private def wordStream (z : ℕ) : Word :=
  if z < 3 then 0#8 else if z < 8 then 1#8 else if z < 15 then 8#8 else 9#8

private def words32 (j : Fin 32) : Word := wordStream j.val

private theorem counts32 :
    pairIntegerPrefixCounts words32 (0 : Fin 1) = ![3,5,7,17] := by
  funext k
  fin_cases k <;> decide

example : pairIntegerPrefixCounts words32 (0 : Fin 1) = ![3,5,7,17] := counts32

private def rounded32 : PairDyadicRow := pairIntegerEmpiricalRow words32 (0 : Fin 1)

private theorem rounded32_counts :
    pairDyadicCounts rounded32 = ![384,640,896,2176] := by
  rw [rounded32, pairIntegerEmpiricalRow_counts, counts32]
  funext k
  fin_cases k <;> decide

private theorem rounded32_eq :
    rounded32 = ⟨384,640,896,2176,by decide⟩ := by
  apply PairDyadicRow.ext
  · exact congrFun rounded32_counts 0
  · exact congrFun rounded32_counts 1
  · exact congrFun rounded32_counts 2
  · exact congrFun rounded32_counts 3

example : pairDyadicCounts rounded32 = ![384,640,896,2176] := rounded32_counts

example : pairDyadicEncode rounded32 = 60134785408 := by
  rw [rounded32_eq]
  rfl

-- This row came from actual words, with no empirical-total premise supplied.
example :
    pairDyadicDecode 60134785408 =
      some (pairIntegerRowsAt (pairIntegerEmpiricalRows 1) wordStream (some 0) 0 0) := by
  change pairDyadicDecode 60134785408 = some rounded32
  rw [rounded32_eq]
  decide

example :
    pairDyadicCounts (pairIntegerRowsAt (pairIntegerEmpiricalRows 1)
      wordStream (some 0) 0 0) = ![384,640,896,2176] :=
  rounded32_counts

private def uniformRow : PairDyadicRow := ⟨1024,1024,1024,1024,by decide⟩
private def boundaryRow : PairDyadicRow := ⟨2048,1024,1024,0,by decide⟩

private theorem zero_row (v : Fin 0 → Word) :
    pairIntegerEmpiricalRow v (0 : Fin 1) = uniformRow := by
  apply PairDyadicRow.ext <;> rfl

example (v : Fin 0 → Word) :
    pairDyadicCounts (pairIntegerEmpiricalRow v (0 : Fin 1)) = fun _ => 1024 :=
  pairIntegerEmpiricalRow_zero (b := 1) v 0

-- A prefix-generated empirical row and a different lawful boundary candidate.
private def twoRows : PairIntegerPrefixRows 1 2 :=
  fun _ v j i => if j.val = 0 then pairIntegerEmpiricalRow v i else boundaryRow

example (v : Fin 0 → Word) : twoRows none v 0 0 ≠ twoRows none v 1 0 := by
  change pairIntegerEmpiricalRow v (0 : Fin 1) ≠ boundaryRow
  rw [zero_row]
  intro h
  have h0 := congrArg PairDyadicRow.q0 h
  norm_num [uniformRow, boundaryRow] at h0

-- All 256 words, including any zero-mass words, remain in the fitted law.
example (ω : ℕ → Word) (t : Option (Fin 15)) (j : Fin 2) :
    (∀ z : BitVec 8, 0 ≤ pairIntegerRowsProbability twoRows ω t j z) ∧
      (∑ z : BitVec 8, pairIntegerRowsProbability twoRows ω t j z) = 1 :=
  pairIntegerRowsProbability_is_law twoRows ω t j

example (ω : ℕ → Word) (t : Option (Fin 15)) (j : Fin 2) :
    pairDyadicDecode (pairDyadicEncode (pairIntegerRowsAt twoRows ω t j 0)) =
      some (pairIntegerRowsAt twoRows ω t j 0) :=
  pairIntegerRowsPayload_roundtrip twoRows ω t j 0

example (ω : ℕ → Word) (t : Option (Fin 15)) :
    pairDyadicDecode (pairDyadicEncode
      (pairIntegerRowsAt (pairIntegerEmpiricalRows 1) ω t 0 0)) =
        some (pairIntegerEmpiricalRow (b := 1) (pairRecordPrefix (pairLookSampleSize t) ω) 0) :=
  pairIntegerEmpiricalRows_payload (b := 1) ω t 0

private theorem row32_all (i : Fin 1) :
    pairIntegerEmpiricalRow words32 i = ⟨384,640,896,2176,by decide⟩ := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact rounded32_eq

example :
    pairIntegerRowsProbability (pairIntegerEmpiricalRows 1)
      wordStream (some 0) 0 (0#8) = (3/2048:ℝ) := by
  change pairIntegerProbability (blocks := 1)
    (fun i => pairDyadicMoment (pairIntegerEmpiricalRow words32 i) 0)
    (fun i => pairDyadicMoment (pairIntegerEmpiricalRow words32 i) 1)
    (fun i => pairDyadicMoment (pairIntegerEmpiricalRow words32 i) 2) (0#8) = _
  simp_rw [row32_all]
  norm_num [pairIntegerProbability_formula, pairProductWeight, pairSpinWeight,
    pairDyadicMoment, kernelSpin, pairIntegerParity, pairIntegerCellBase]

example (r : Fin 15 → ℝ) (η : ℝ) (j : Fin 2) (ω ω' : ℕ → Word)
    (h : ∀ z < 32, ω z = ω' z) :
    pairIntegerRowsPick r twoRows η ω = some (some 0,j) ↔
      pairIntegerRowsPick r twoRows η ω' = some (some 0,j) :=
  pairIntegerRowsPick_prefix r twoRows η (some 0) j h

private def changedFuture (z : ℕ) : Word :=
  if z < 32 then wordStream z else 0#8

example : wordStream 32 ≠ changedFuture 32 := by decide

example (r : Fin 15 → ℝ) (η : ℝ) (j : Fin 2) :
    pairIntegerRowsPick r twoRows η wordStream = some (some 0,j) ↔
      pairIntegerRowsPick r twoRows η changedFuture = some (some 0,j) := by
  apply pairIntegerRowsPick_prefix
  intro z hz
  change z < 32 at hz
  simp [changedFuture, hz]

private noncomputable def sourceMoments : Fin 3 → Fin 1 → ℝ :=
  fun k _ => if k.val = 2 then 0 else 1/2

private theorem sourcePhysical (i : Fin 1) :
    pairSpinAdmissible (sourceMoments 0 i) (sourceMoments 1 i) (sourceMoments 2 i) := by
  norm_num [sourceMoments, pairSpinAdmissible]

private theorem sourceRange (k : Fin 3) (i : Fin 1) :
    sourceMoments k i ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
  fin_cases k <;> norm_num [sourceMoments]

private noncomputable def exactRadius (t : Fin 15) : ℝ :=
  Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin 1)) / pairPositiveSampleSize t)

-- The nonuniform source retains an actual zero-mass integer atom.
example :
    pairIntegerProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) (9#8) = 0 := by
  rw [pairIntegerProbability_formula]
  simp only [pairProductWeight, Fin.prod_univ_one]
  rw [show pairIntegerParity (9#8) (0 : Fin 1) 0 = true by rfl,
    show pairIntegerParity (9#8) (0 : Fin 1) 1 = true by rfl]
  norm_num [sourceMoments, pairSpinWeight, kernelSpin]

-- Literal complete-word RMS, with the constructed integer iid law and typed policy.
example :
    (pairRecordIID (pairIntegerDecodeEquiv 1) sourceMoments sourcePhysical)
      {ω : ℕ → BitVec 8 | ∃ t j,
        pairIntegerRowsPick exactRadius twoRows 1 ω = some (t,j) ∧
        (1:ℝ) < 256 * Real.sqrt ((∑ z : BitVec 8,
          (pairIntegerProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) z -
            pairIntegerRowsProbability twoRows ω t j z)^2) / 256)} ≤ (1/40:ℝ≥0∞) := by
  simpa only [pairIntegerRowsBadReturn, show (2:ℝ)^(6*1+2) = 256 by norm_num] using
    measure_pairIntegerRowsBadReturn_le sourceMoments sourcePhysical sourceRange
      exactRadius (fun _ => le_rfl) twoRows 1 (by norm_num)

example :
    MeasurableSet {ω : ℕ → BitVec 8 | ∃ t j,
      pairIntegerRowsPick exactRadius twoRows 1 ω = some (t,j) ∧
      (1:ℝ) < 256 * Real.sqrt ((∑ z : BitVec 8,
        (pairIntegerProbability (sourceMoments 0) (sourceMoments 1) (sourceMoments 2) z -
          pairIntegerRowsProbability twoRows ω t j z)^2) / 256)} := by
  simpa only [pairIntegerRowsBadReturn, show (2:ℝ)^(6*1+2) = 256 by norm_num] using
    measurableSet_pairIntegerRowsBadReturn sourceMoments exactRadius twoRows 1

private theorem first_zero_fit (ω : ℕ → Word) (k : Fin 3) :
    pairPrefixFit (pairIntegerRowsFits twoRows) k ω none 0 = fun _ => 0 := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change pairDyadicMoment (pairIntegerEmpiricalRow (pairRecordPrefix 0 ω) (0 : Fin 1)) k = 0
  rw [zero_row]
  fin_cases k <;> norm_num [pairDyadicMoment, uniformRow]

-- The same statistical policy genuinely returns; eta=1 is a wide tolerance.
example (ω : ℕ → Word) :
    pairIntegerRowsPick exactRadius twoRows 1 ω = some (none,0) := by
  change pairFinitePick (pairIntegerDecodeEquiv 1) exactRadius
    (pairIntegerRowsFits twoRows) 1 ω = some (none,0)
  rw [pairFinitePick_eq_some]
  have hc : (pairPolicyCellEquiv 2).symm (none,0) = (0 : Fin 32) := by
    apply (pairPolicyCellEquiv 2).injective
    rw [Equiv.apply_symm_apply]
    exact (pairPolicyCellEquiv_zero 2 (0 : Fin 2)).symm
  rw [hc]
  apply (pairFirstHit_eq_some _ _).mpr
  constructor
  · rw [show pairPolicyCellEquiv 2 (0 : Fin 32) = (none,0) from
      pairPolicyCellEquiv_zero 2 (0 : Fin 2)]
    unfold pairPrefixCombinedScore pairCombinedBound
    rw [first_zero_fit ω 0, first_zero_fit ω 1, first_zero_fit ω 2]
    apply le_trans (min_le_right _ _)
    apply le_trans (min_le_left _ _)
    norm_num [pairScheduledLower, pairScheduledUpper, pairBoxExpansionBound,
      pairExpansionBound, pairFitEnergy, pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD]
  · intro i hi
    exact (not_lt_of_ge (Fin.zero_le i) hi).elim

#print axioms pairIntegerPrefixCounts_sum
#print axioms pairIntegerEmpiricalRow_counts
#print axioms pairIntegerRowsProbability_is_law
#print axioms pairIntegerRowsPayload_roundtrip
#print axioms pairIntegerRowsPick_prefix
#print axioms measurableSet_pairIntegerRowsBadReturn
#print axioms measure_pairIntegerRowsBadReturn_le

end Qatlib.QuantumParameterGeneration
