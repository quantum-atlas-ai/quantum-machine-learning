import QuantumMachineLearning.QuantumParameterGeneration.PairDyadicPayload
import QuantumMachineLearning.QuantumParameterGeneration.PairParityDecoder

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

-- The rounding interface preserves all four cells, including the omitted wire cell.
example (C : Fin 4 → ℕ) (hC : (∑ k, C k) = 4096) (k : Fin 4) :
    pairDyadicCounts (pairDyadicRowOfCounts C hC) k = C k :=
  congrFun (pairDyadicCounts_ofCounts C hC) k

-- Literal packed-code roundtrip for every valid row.
example (q : PairDyadicRow) :
    pairDyadicDecode (q.q0 + 8192 * q.q1 + 67108864 * q.q2) = some q :=
  pairDyadicDecode_encode q

-- Consume the literal shifts and mask used by the producer, not only arithmetic aliases.
example (q : PairDyadicRow) :
    pairDyadicDecode (q.q0 + (q.q1 <<< 13) + (q.q2 <<< 26)) = some q := by
  rw [← pairDyadicEncode_bitwise]
  exact pairDyadicDecode_encode q

example (z : ℕ) (k : Fin 3) :
    pairDyadicDigit z k = (z >>> (13 * k.val)) &&& ((2 ^ 13) - 1) :=
  pairDyadicDigit_bitwise z k

example (z : ℕ) : z >>> 39 = 0 ↔ z < 549755813888 :=
  pairDyadic_padding_iff z

-- The checked decoder accepts exactly the canonical packed value of its output.
example (z : ℕ) (q : PairDyadicRow) :
    pairDyadicDecode z = some q ↔ q.q0 + 8192 * q.q1 + 67108864 * q.q2 = z :=
  pairDyadicDecode_eq_some_iff z q

example (z : ℕ) :
    pairDyadicDecode z = none ↔
      549755813888 ≤ z ∨
        4096 < z % 8192 + (z / 8192) % 8192 + (z / 67108864) % 8192 := by
  simpa [pairDyadicPrefixTotal, pairDyadicDigit] using pairDyadicDecode_none_iff z

-- The three moments denote a legal fitted law with its exact integer atom masses.
example (q : PairDyadicRow) (s : Bool × Bool) :
    (1 + pairDyadicMoment q 0 * kernelSpin s.1 +
      pairDyadicMoment q 1 * kernelSpin s.2 +
      pairDyadicMoment q 2 * kernelSpin s.1 * kernelSpin s.2) / 4 =
        (pairDyadicCell q s : ℝ) / 4096 :=
  pairDyadicCell_mass q s

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (rows : ι → PairDyadicRow) :
    (∀ x, 0 ≤ pairRecordProb e
      (fun i => pairDyadicMoment (rows i) 0)
      (fun i => pairDyadicMoment (rows i) 1)
      (fun i => pairDyadicMoment (rows i) 2) x) ∧
    (∑ x, pairRecordProb e
      (fun i => pairDyadicMoment (rows i) 0)
      (fun i => pairDyadicMoment (rows i) 1)
      (fun i => pairDyadicMoment (rows i) 2) x) = 1 :=
  pairDyadicRecordProb_is_law e rows

private def boundaryRow : PairDyadicRow := ⟨2048, 1024, 1024, 0, by decide⟩
private def uniformRow : PairDyadicRow := ⟨1024, 1024, 1024, 1024, by decide⟩
private def lastAtomRow : PairDyadicRow := ⟨0, 0, 0, 4096, by decide⟩
private def highFieldRow : PairDyadicRow := ⟨0, 0, 4096, 0, by decide⟩
private def firstAtomRow : PairDyadicRow := ⟨4096, 0, 0, 0, by decide⟩

-- An exact nonuniform numerical code fixes the little-endian field order.
example : pairDyadicEncode boundaryRow = 68727867392 := by decide

example : pairDyadicDecode 68727867392 = some boundaryRow := by decide

-- The fourth cell is reconstructed, not stored as a fourth 13-bit field.
example : pairDyadicDecode 0 = some lastAtomRow := by decide

example : pairDyadicEncode uniformRow = 68727866368 := by decide

-- The GRID endpoint must be representable; 12 bits per field would lose it.
example : pairDyadicEncode firstAtomRow = 4096 ∧
    pairDyadicDecode 4096 = some firstAtomRow := by decide

-- This fixed packing actually uses bit 38; truncation to 38 bits is unsound.
example : pairDyadicEncode highFieldRow = 2 ^ 38 ∧
    ¬ pairDyadicEncode highFieldRow < 2 ^ 38 := by decide

-- Nonzero high padding must be rejected before a low-field interpretation.
example : pairDyadicDecode (2 ^ 39) = none := by decide

example : pairDyadicDecode (2 ^ 39 + 68727867392) = none := by decide

-- A 13-bit digit can exceed GRID; the simplex check rejects it.
example : pairDyadicDecode 4097 = none := by decide

-- Individually bounded fields can still have an invalid total.
example : pairDyadicDecode (4096 + 8192) = none := by decide

example : pairDyadicMoment boundaryRow 0 = (1/2:ℝ) ∧
    pairDyadicMoment boundaryRow 1 = (1/2:ℝ) ∧
    pairDyadicMoment boundaryRow 2 = 0 := by
  norm_num [pairDyadicMoment, boundaryRow]

example : pairSpinWeight (pairDyadicMoment boundaryRow 0)
    (pairDyadicMoment boundaryRow 1) (pairDyadicMoment boundaryRow 2)
      (true, true) / 4 = 0 := by
  rw [pairDyadicCell_mass]
  norm_num [pairDyadicCell, boundaryRow]

example : pairSpinWeight (pairDyadicMoment boundaryRow 0)
    (pairDyadicMoment boundaryRow 1) (pairDyadicMoment boundaryRow 2)
      (false, true) / 4 = (1/4:ℝ) := by
  rw [pairDyadicCell_mass]
  norm_num [pairDyadicCell, boundaryRow]

-- A valid fit can lie outside the restricted source moment range.
example : pairSpinAdmissible (pairDyadicMoment firstAtomRow 0)
      (pairDyadicMoment firstAtomRow 1) (pairDyadicMoment firstAtomRow 2) ∧
    ¬ pairDyadicMoment firstAtomRow 0 ∈ Set.Icc (-(1/2:ℝ)) (1/2) := by
  constructor
  · exact pairDyadicMoment_admissible firstAtomRow
  · norm_num [pairDyadicMoment, firstAtomRow, Set.mem_Icc]

private def positiveRecord : PairParityRecord (Fin 1) :=
  ((fun _ => (((false, false), false), ((false, false), false))), (false, false))

private def negativeRecord : PairParityRecord (Fin 1) :=
  ((fun _ => (((false, false), true), ((false, false), true))), (false, false))

-- Both consumers use the full 256-record space, retaining 64 nuisance values.
example :
    pairParityProbability (fun _ => pairDyadicMoment boundaryRow 0)
      (fun _ => pairDyadicMoment boundaryRow 1)
      (fun _ => pairDyadicMoment boundaryRow 2) positiveRecord = (1/128:ℝ) := by
  rw [pairParityProbability_formula]
  norm_num [pairProductWeight, pairSpinWeight, pairDyadicMoment, boundaryRow,
    pairParityDecodeTriple, positiveRecord, kernelSpin]

example :
    pairParityProbability (fun _ => pairDyadicMoment boundaryRow 0)
      (fun _ => pairDyadicMoment boundaryRow 1)
      (fun _ => pairDyadicMoment boundaryRow 2) negativeRecord = 0 := by
  rw [pairParityProbability_formula]
  norm_num [pairProductWeight, pairSpinWeight, pairDyadicMoment, boundaryRow,
    pairParityDecodeTriple, negativeRecord, kernelSpin]

-- Empty informative blocks leave the whole nonempty nuisance law.
example (x : (Fin 0 → Bool × Bool) × Bool) :
    pairRecordProb (Equiv.refl _)
      (fun i => pairDyadicMoment (Fin.elim0 i) 0)
      (fun i => pairDyadicMoment (Fin.elim0 i) 1)
      (fun i => pairDyadicMoment (Fin.elim0 i) 2) x = (1/2:ℝ) := by
  norm_num [pairRecordProb, pairProductWeight, pairRecordScale]

#print axioms pairDyadicCell_mass
#print axioms pairDyadicMoment_admissible
#print axioms pairDyadicRecordProb_is_law
#print axioms pairDyadicRecordProb_formula
#print axioms pairDyadicDigit_bitwise
#print axioms pairDyadicDecode_encode
#print axioms pairDyadicEncode_of_decode
#print axioms pairDyadicDecode_none_iff

end Qatlib.QuantumParameterGeneration
