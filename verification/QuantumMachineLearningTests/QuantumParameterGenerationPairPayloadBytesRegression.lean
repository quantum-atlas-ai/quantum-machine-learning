import QuantumMachineLearning.QuantumParameterGeneration.PairPayloadBytes

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Qatlib.QuantumParameterGeneration

example (raw : List (Fin 256)) :
    pairPayloadWriteBytes raw.length (pairPayloadReadBytes raw) = raw :=
  pairPayloadWrite_read raw

example (rows : List PairDyadicRow) (hlo : 1 ≤ rows.length) (hhi : rows.length ≤ 10) :
    pairPayloadDecode rows.length (pairPayloadBytes rows) = some rows :=
  pairPayloadDecode_bytes rows hlo hhi

example (b : ℕ) (raw : List (Fin 256)) (rows : List PairDyadicRow) :
    pairPayloadDecode b raw = some rows ↔
      1 ≤ b ∧ b ≤ 10 ∧ rows.length = b ∧ pairPayloadBytes rows = raw :=
  pairPayloadDecode_eq_some_iff b raw rows

example (rows : List PairDyadicRow) :
    (pairPayloadBytes rows).length = (39*rows.length+7)/8 :=
  pairPayloadBytes_length rows

private def lastAtom : PairDyadicRow := ⟨0,0,0,4096,by decide⟩
private def firstAtom : PairDyadicRow := ⟨4096,0,0,0,by decide⟩
private def crossAtom : PairDyadicRow := ⟨3,0,0,4093,by decide⟩
private def highField : PairDyadicRow := ⟨0,0,4096,0,by decide⟩
private def crossRows : List PairDyadicRow := [firstAtom, crossAtom]
private def crossRaw : List PairPayloadByte := [0,16,0,0,128,1,0,0,0,0]

-- Row 1 starts at bit 39: its low field value 3 crosses bytes 4 and 5.
private theorem cross_bytes : pairPayloadBytes crossRows = crossRaw := by
  apply (pairPayloadBytes_eq_iff crossRows crossRaw).mpr
  constructor <;> decide

example : pairPayloadBytes [firstAtom, crossAtom] = [0,16,0,0,128,1,0,0,0,0] :=
  cross_bytes

example : pairPayloadDecode 2 crossRaw = some crossRows := by
  rw [← cross_bytes]
  exact pairPayloadDecode_bytes crossRows (by decide) (by decide)

example : pairPayloadEncode? crossRows = some (crossRaw, 78) := by
  apply (pairPayloadEncode?_eq_some_iff crossRows crossRaw 78).mpr
  exact ⟨by decide, by decide, cross_bytes, by decide⟩

-- A zero byte payload means all mass in the omitted fourth atom, not an empty row.
example : pairPayloadDecode 1 [0,0,0,0,0] = some [lastAtom] := by decide

example : pairPayloadDecode 0 [] = none := pairPayloadDecode_zero []
example : pairPayloadEncode? [] = none := rfl
example : pairPayloadDecode 11 (List.replicate 54 0) = none := by decide
example : pairPayloadEncode? (List.replicate 11 lastAtom) = none := by decide

private def alignedRows : List PairDyadicRow := List.replicate 7 lastAtom ++ [highField]
private def alignedRaw : List PairPayloadByte := List.replicate 38 0 ++ [128]

-- Eight rows occupy exactly 312 bits = 39 bytes; bit 311 remains significant.
private theorem aligned_bytes : pairPayloadBytes alignedRows = alignedRaw := by
  apply (pairPayloadBytes_eq_iff alignedRows alignedRaw).mpr
  constructor <;> decide

example : pairPayloadByteCount 8 = 39 := rfl
example : pairPayloadBytes alignedRows = List.replicate 38 0 ++ [128] := aligned_bytes
example : pairPayloadDecode 8 alignedRaw = some alignedRows := by
  rw [← aligned_bytes]
  exact pairPayloadDecode_bytes alignedRows (by decide) (by decide)

private def endpointRows : List PairDyadicRow := List.replicate 9 lastAtom ++ [highField]
private def endpointRaw : List PairPayloadByte := List.replicate 48 0 ++ [32]

-- Ten rows use 390 bits in 49 bytes; the last valid bit is bit 389.
private theorem endpoint_bytes : pairPayloadBytes endpointRows = endpointRaw := by
  apply (pairPayloadBytes_eq_iff endpointRows endpointRaw).mpr
  constructor <;> decide

example : pairPayloadByteCount 10 = 49 := rfl
example : pairPayloadBytes endpointRows = List.replicate 48 0 ++ [32] := endpoint_bytes
example : pairPayloadDecode 10 endpointRaw = some endpointRows := by
  rw [← endpoint_bytes]
  exact pairPayloadDecode_bytes endpointRows (by decide) (by decide)

-- Bit 390 is padding, even though it lies inside the 49-byte container.
set_option exponentiation.threshold 512 in
example : pairPayloadDecode 10 (List.replicate 48 0 ++ [64]) = none := by decide
example : pairPayloadDecode 2 (List.replicate 9 0 ++ [64]) = none := by decide

example : pairPayloadDecode 2 (crossRaw ++ [0]) = none := by
  apply pairPayloadDecode_bad_length
  decide

-- The first row has legal individual fields 4096 and 1, but total 4097.
example : pairPayloadDecode 2 ([0,48] ++ List.replicate 8 0) = none := by decide

-- The first row succeeds; the second row has the same invalid total.
example : pairPayloadDecode 2 (List.replicate 6 0 ++ [24] ++ List.replicate 3 0) = none := by decide

-- All bytes and all stored count bits obey the absolute little-endian layout.
example (raw : List (Fin 256)) (i : Fin raw.length) (r : Fin 8) :
    (raw[i]).val.testBit r.val = (pairPayloadReadBytes raw).testBit (8*i.val+r.val) :=
  pairPayloadReadBytes_bit raw i r

example (rows : List PairDyadicRow) (i : Fin rows.length) (k : Fin 3) (r : Fin 13) :
    ((pairPayloadBytes rows)[(39*i.val+13*k.val+r.val)/8]'
      (pairPayloadField_byte_index_lt rows i k r)).val.testBit
        ((39*i.val+13*k.val+r.val)%8) =
      (pairDyadicCounts (rows[i]) k.castSucc).testBit r.val :=
  pairPayloadBytes_field_bit rows i k r

example (b : ℕ) (raw : List (Fin 256)) (i : ℕ) (hi : i < b)
    (hbad : 4096 < pairDyadicPrefixTotal
      (pairPayloadReadBytes raw / 2^(39*i) % 2^39)) :
    pairPayloadDecode b raw = none :=
  pairPayloadDecode_bad_row b raw i hi hbad

#print axioms pairPayloadRead_write
#print axioms pairPayloadWrite_read
#print axioms pairPayloadWord_fields
#print axioms pairPayloadBytes_length
#print axioms pairPayloadDecodeRows_word
#print axioms pairPayloadDecodeRows_sound
#print axioms pairPayloadDecode_eq_some_iff
#print axioms pairPayloadWord_field_shifts
#print axioms pairPayloadBytes_field_bit
#print axioms pairPayloadDecode_bad_row

end Qatlib.QuantumParameterGeneration
