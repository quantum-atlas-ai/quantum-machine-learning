module

public import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerRecord
public import QuantumMachineLearning.QuantumParameterGeneration.PairSimplexRounding
public import QuantumMachineLearning.QuantumParameterGeneration.PairFinitePolicy

/-!
# Integer prefixes, lawful payload rows, and the finite certified policy

Histograms count actual informative pairs decoded from complete integer words.
Largest-remainder rounding makes a lawful row without a normalization premise.
Any finite prefix-only family of such rows can be used by the first-certified
policy. Its bad-return event uses all original words and is measurable.
This is a mathematical pipeline, not a refinement of Python execution or PCG.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped ENNReal
open MeasureTheory

/-- (++,+-,-+,--) is the production four-cell order. -/
def pairSpinCellIndex : Bool × Bool → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

def pairIntegerCellIndex {b : ℕ} (z : PairIntegerRecord b) (i : Fin b) : Fin 4 :=
  pairSpinCellIndex ((pairIntegerDecodeEquiv b z).1 i)

theorem pairIntegerCellIndex_parity {b : ℕ} (z : PairIntegerRecord b) (i : Fin b) :
    pairIntegerCellIndex z i =
      pairSpinCellIndex (pairIntegerParity z i 0, pairIntegerParity z i 1) := by
  rw [pairIntegerCellIndex, pairIntegerDecodeEquiv_informative]

/-- Every record contributes to exactly one cell of each block. -/
def pairIntegerPrefixCounts {b n : ℕ} (v : Fin n → PairIntegerRecord b)
    (i : Fin b) (k : Fin 4) : ℕ :=
  ∑ j, if pairIntegerCellIndex (v j) i = k then 1 else 0

theorem pairIntegerPrefixCounts_sum {b n : ℕ} (v : Fin n → PairIntegerRecord b)
    (i : Fin b) : (∑ k, pairIntegerPrefixCounts v i k) = n := by
  unfold pairIntegerPrefixCounts
  rw [Finset.sum_comm]
  simp

/-- Actual prefix histograms, with total mass proved rather than assumed. -/
def pairIntegerEmpiricalRow {b n : ℕ} (v : Fin n → PairIntegerRecord b)
    (i : Fin b) : PairDyadicRow :=
  pairRoundedRow (pairIntegerPrefixCounts v i) n (pairIntegerPrefixCounts_sum v i)

theorem pairIntegerEmpiricalRow_counts {b n : ℕ} (v : Fin n → PairIntegerRecord b)
    (i : Fin b) :
    pairDyadicCounts (pairIntegerEmpiricalRow v i) =
      pairRoundedCounts (pairIntegerPrefixCounts v i) n :=
  pairRoundedRow_counts _ _ _

theorem pairIntegerEmpiricalRow_zero {b : ℕ} (v : Fin 0 → PairIntegerRecord b)
    (i : Fin b) : pairDyadicCounts (pairIntegerEmpiricalRow v i) = fun _ => 1024 := by
  rw [pairIntegerEmpiricalRow_counts]
  funext k
  simp [pairRoundedCounts]

theorem pairIntegerEmpiricalRow_error {b n : ℕ} (v : Fin n → PairIntegerRecord b)
    (hn : 0 < n) (i : Fin b) (k : Fin 4) :
    |(pairDyadicCounts (pairIntegerEmpiricalRow v i) k : ℝ) / 4096 -
      (pairIntegerPrefixCounts v i k : ℝ) / n| ≤ 1/4096 := by
  rw [pairIntegerEmpiricalRow_counts]
  exact pairRoundedCounts_probability_error _ _ hn _

/-- A candidate can depend on its current complete-record prefix only. -/
abbrev PairIntegerPrefixRows (b m : ℕ) :=
  (t : Option (Fin 15)) → (Fin (pairLookSampleSize t) → PairIntegerRecord b) →
    Fin m → Fin b → PairDyadicRow

noncomputable def pairIntegerRowsFits {b m : ℕ} (rows : PairIntegerPrefixRows b m) :
    PairPrefixFits (PairIntegerRecord b) (Fin b) m :=
  fun t v j k i => pairDyadicMoment (rows t v j i) k

def pairIntegerRowsAt {b m : ℕ} (rows : PairIntegerPrefixRows b m)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (j : Fin m) (i : Fin b) :
    PairDyadicRow :=
  rows t (pairRecordPrefix (pairLookSampleSize t) ω) j i

noncomputable def pairIntegerRowsPick {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairIntegerPrefixRows b m) (η : ℝ) :
    (ℕ → PairIntegerRecord b) → Option (Option (Fin 15) × Fin m) :=
  pairFinitePick (pairIntegerDecodeEquiv b) r (pairIntegerRowsFits rows) η

noncomputable def pairIntegerRowsProbability {b m : ℕ} (rows : PairIntegerPrefixRows b m)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (j : Fin m)
    (z : PairIntegerRecord b) : ℝ :=
  pairIntegerProbability (fun i => pairDyadicMoment (pairIntegerRowsAt rows ω t j i) 0)
    (fun i => pairDyadicMoment (pairIntegerRowsAt rows ω t j i) 1)
    (fun i => pairDyadicMoment (pairIntegerRowsAt rows ω t j i) 2) z

theorem pairIntegerRowsProbability_is_law {b m : ℕ} (rows : PairIntegerPrefixRows b m)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (j : Fin m) :
    (∀ z, 0 ≤ pairIntegerRowsProbability rows ω t j z) ∧
      (∑ z, pairIntegerRowsProbability rows ω t j z) = 1 :=
  pairIntegerProbability_is_law _ _ _ (fun i =>
    pairDyadicMoment_admissible (pairIntegerRowsAt rows ω t j i))

theorem pairIntegerRowsPayload_roundtrip {b m : ℕ} (rows : PairIntegerPrefixRows b m)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (j : Fin m) (i : Fin b) :
    pairDyadicDecode (pairDyadicEncode (pairIntegerRowsAt rows ω t j i)) =
      some (pairIntegerRowsAt rows ω t j i) :=
  pairDyadicDecode_encode _

theorem pairIntegerRowsPick_prefix {b m : ℕ} (r : Fin 15 → ℝ)
    (rows : PairIntegerPrefixRows b m) (η : ℝ) (t : Option (Fin 15)) (j : Fin m)
    {ω ω' : ℕ → PairIntegerRecord b}
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairIntegerRowsPick r rows η ω = some (t,j) ↔
      pairIntegerRowsPick r rows η ω' = some (t,j) :=
  pairFinitePick_prefix (pairIntegerDecodeEquiv b) r (pairIntegerRowsFits rows) η t j h

/-- The error uses the entire original integer alphabet, including zero-mass words. -/
def pairIntegerRowsBadReturn {b m : ℕ} (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairIntegerPrefixRows b m) (η : ℝ) : Set (ℕ → PairIntegerRecord b) :=
  {ω | ∃ t j, pairIntegerRowsPick r rows η ω = some (t,j) ∧
    η < (2:ℝ)^(6*b+2) * Real.sqrt
      ((∑ z : PairIntegerRecord b,
        (pairIntegerProbability (θ 0) (θ 1) (θ 2) z -
          pairIntegerRowsProbability rows ω t j z)^2) / (2:ℝ)^(6*b+2))}

theorem pairIntegerRowsBadReturn_eq {b m : ℕ} (θ : Fin 3 → Fin b → ℝ)
    (r : Fin 15 → ℝ) (rows : PairIntegerPrefixRows b m) (η : ℝ) :
    pairIntegerRowsBadReturn θ r rows η =
      pairAdaptiveBadReturn (pairIntegerDecodeEquiv b) (θ 0) (θ 1) (θ 2)
        (pairPrefixFit (pairIntegerRowsFits rows) 0)
        (pairPrefixFit (pairIntegerRowsFits rows) 1)
        (pairPrefixFit (pairIntegerRowsFits rows) 2)
        (pairIntegerRowsPick r rows η) η := by
  simp only [pairIntegerRowsBadReturn, pairAdaptiveBadReturn, pairNormalizedRMS,
    pairIntegerRowsProbability, pairIntegerProbability, pairIntegerRowsAt,
    pairPrefixFit, pairParityRecordScale, Fintype.card_fin,
    pairIntegerRecord_card, Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem measurableSet_pairIntegerRowsBadReturn {b m : ℕ}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (θ : Fin 3 → Fin b → ℝ) (r : Fin 15 → ℝ)
    (rows : PairIntegerPrefixRows b m) (η : ℝ) :
    MeasurableSet (pairIntegerRowsBadReturn θ r rows η) := by
  rw [pairIntegerRowsBadReturn_eq]
  exact measurableSet_pairFiniteBadReturn (pairIntegerDecodeEquiv b)
    (θ 0) (θ 1) (θ 2) r (pairIntegerRowsFits rows) η

/-- No external acceptance, fitted-law, empirical-total, or iid-moment premise. -/
theorem measure_pairIntegerRowsBadReturn_le {b m : ℕ}
    [MeasurableSpace (PairIntegerRecord b)] [MeasurableSingletonClass (PairIntegerRecord b)]
    (θ : Fin 3 → Fin b → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument (Fin b)) /
      pairPositiveSampleSize t) ≤ r t)
    (rows : PairIntegerPrefixRows b m) (η : ℝ) (hη : 0 ≤ η) :
    (pairRecordIID (pairIntegerDecodeEquiv b) θ hp)
      (pairIntegerRowsBadReturn θ r rows η) ≤ (1/40:ℝ≥0∞) := by
  rw [pairIntegerRowsBadReturn_eq]
  exact measure_pairFiniteBadReturn_le (pairIntegerDecodeEquiv b)
    θ hp hθ r hr (pairIntegerRowsFits rows) η hη

/-- One concrete lawful family: the largest-remainder fit of every current histogram. -/
def pairIntegerEmpiricalRows (b : ℕ) : PairIntegerPrefixRows b 1 :=
  fun _ v _ => pairIntegerEmpiricalRow v

theorem pairIntegerEmpiricalRows_payload {b : ℕ}
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (i : Fin b) :
    pairDyadicDecode (pairDyadicEncode
      (pairIntegerRowsAt (pairIntegerEmpiricalRows b) ω t 0 i)) =
        some (pairIntegerEmpiricalRow (pairRecordPrefix (pairLookSampleSize t) ω) i) :=
  pairDyadicDecode_encode _

end Qatlib.QuantumParameterGeneration
