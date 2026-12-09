module

public import QuantumMachineLearning.QuantumParameterGeneration.PairDyadicPayload
public import Mathlib.Data.Nat.Digits.Lemmas
import all Mathlib.Data.Nat.Digits.Lemmas -- For unfolding Nat.digitsAppend in the round trip.

/-!
# Continuous 39-bit rows in an explicit little-endian byte sequence

Bytes are bounded natural numbers, not an arbitrary finite alphabet. Row zero
starts at bit zero, row i at bit 39*i, and the three stored counts occupy its
13-bit fields. The public checked codec retains the production range 1..10.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

abbrev PairPayloadByte := Fin 256

def pairPayloadByteCount (b : ℕ) : ℕ := (39*b+7)/8

/-- Read the actual little-endian base-256 value, including trailing zero bytes. -/
def pairPayloadReadBytes (raw : List PairPayloadByte) : ℕ :=
  Nat.ofDigits 256 (raw.map Fin.val)

/-- Append high zero bytes to the specified length; bounds below rule out overflow. -/
def pairPayloadWriteBytes (n z : ℕ) : List PairPayloadByte :=
  (Nat.digitsAppend 256 n z).map (Fin.ofNat 256)

theorem pairPayloadWriteBytes_values (n z : ℕ) :
    (pairPayloadWriteBytes n z).map Fin.val = Nat.digitsAppend 256 n z := by
  unfold pairPayloadWriteBytes
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (Nat.digitsAppend 256 n z)]
  apply List.map_congr_left
  intro a ha
  exact Nat.mod_eq_of_lt (Nat.lt_of_mem_digitsAppend (by decide) n a ha)

theorem pairPayloadRead_write (n z : ℕ) :
    pairPayloadReadBytes (pairPayloadWriteBytes n z) = z := by
  rw [pairPayloadReadBytes, pairPayloadWriteBytes_values, Nat.digitsAppend,
    Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

theorem pairPayloadWrite_read (raw : List PairPayloadByte) :
    pairPayloadWriteBytes raw.length (pairPayloadReadBytes raw) = raw := by
  have h : Nat.digitsAppend 256 raw.length (Nat.ofDigits 256 (raw.map Fin.val)) =
      raw.map Fin.val :=
    (Nat.setInvOn_digitsAppend_ofDigits (by decide : 1 < 256) raw.length).1
      ⟨by simp, by
        intro x hx
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        exact a.isLt⟩
  unfold pairPayloadWriteBytes pairPayloadReadBytes
  rw [h, List.map_map]
  simp only [Function.comp_def, Fin.ofNat_val_eq_self, List.map_id']

theorem pairPayloadWriteBytes_length (n z : ℕ) (hz : z < 256^n) :
    (pairPayloadWriteBytes n z).length = n := by
  simpa [pairPayloadWriteBytes] using Nat.length_digitsAppend (by decide : 1 < 256) n hz

theorem pairPayloadReadBytes_lt (raw : List PairPayloadByte) :
    pairPayloadReadBytes raw < 256^raw.length := by
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 256)
    (l := raw.map Fin.val) (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact a.isLt)
  simpa [pairPayloadReadBytes] using h

theorem pairPayloadReadBytes_append (raw tail : List PairPayloadByte) :
    pairPayloadReadBytes (raw ++ tail) =
      pairPayloadReadBytes raw + 256^raw.length * pairPayloadReadBytes tail := by
  simp [pairPayloadReadBytes, Nat.ofDigits_append]

/-- The low row is first: its three fields occupy bits 0 through 38. -/
def pairPayloadWord (rows : List PairDyadicRow) : ℕ :=
  Nat.ofDigits (2^39) (rows.map pairDyadicEncode)

theorem pairPayloadWord_nil : pairPayloadWord [] = 0 := rfl

theorem pairPayloadWord_cons (q : PairDyadicRow) (rows : List PairDyadicRow) :
    pairPayloadWord (q :: rows) = pairDyadicEncode q + 2^39 * pairPayloadWord rows := rfl

theorem pairPayloadWord_append (rows tail : List PairDyadicRow) :
    pairPayloadWord (rows ++ tail) =
      pairPayloadWord rows + 2^(39*rows.length) * pairPayloadWord tail := by
  simp [pairPayloadWord, Nat.ofDigits_append, pow_mul]

theorem pairPayloadWord_lt (rows : List PairDyadicRow) :
    pairPayloadWord rows < 2^(39*rows.length) := by
  have h := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2^39)
    (l := rows.map pairDyadicEncode) (by
      intro x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact pairDyadicEncode_lt q)
  simpa [pairPayloadWord, pow_mul] using h

/-- This is exactly the producer's flattened sequence of three 13-bit fields. -/
theorem pairPayloadWord_fields (rows : List PairDyadicRow) :
    pairPayloadWord rows =
      Nat.ofDigits 8192 (rows.flatMap fun q => [q.q0, q.q1, q.q2]) := by
  induction rows with
  | nil => rfl
  | cons q rows ih =>
    simp only [pairPayloadWord_cons, List.flatMap_cons, Nat.ofDigits_append,
      List.length_cons, List.length_nil, Nat.ofDigits_cons, Nat.ofDigits_nil]
    rw [ih]
    norm_num [pairDyadicEncode]
    ring

theorem pairPayloadWord_field_shifts (rows : List PairDyadicRow) :
    pairPayloadWord rows =
      ((rows.flatMap fun q => [q.q0, q.q1, q.q2]).mapIdx
        fun i x => x <<< (13*i)).sum := by
  rw [pairPayloadWord_fields, Nat.ofDigits_eq_sum_mapIdx]
  have hf : (fun (i x : ℕ) => x * 8192^i) =
      (fun i x => x <<< (13*i)) := by
    funext i x
    simp [Nat.shiftLeft_eq, pow_mul]
  rw [hf]

/-- All lengths are mathematical; the checked public entry points restrict them below. -/
def pairPayloadBytes (rows : List PairDyadicRow) : List PairPayloadByte :=
  pairPayloadWriteBytes (pairPayloadByteCount rows.length) (pairPayloadWord rows)

theorem pairPayloadByteCount_bounds (b : ℕ) :
    39*b ≤ 8*pairPayloadByteCount b ∧ 8*pairPayloadByteCount b < 39*b+8 := by
  unfold pairPayloadByteCount
  omega

theorem pairPayloadBytes_length (rows : List PairDyadicRow) :
    (pairPayloadBytes rows).length = pairPayloadByteCount rows.length := by
  apply pairPayloadWriteBytes_length
  apply lt_of_lt_of_le (pairPayloadWord_lt rows)
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (pairPayloadByteCount_bounds rows.length).1
  simpa [pow_mul] using h

theorem pairPayloadReadBytes_bytes (rows : List PairDyadicRow) :
    pairPayloadReadBytes (pairPayloadBytes rows) = pairPayloadWord rows :=
  pairPayloadRead_write _ _

theorem pairPayloadBytes_eq_iff (rows : List PairDyadicRow) (raw : List PairPayloadByte) :
    pairPayloadBytes rows = raw ↔
      raw.length = pairPayloadByteCount rows.length ∧
        pairPayloadReadBytes raw = pairPayloadWord rows := by
  constructor
  · rintro rfl
    exact ⟨pairPayloadBytes_length rows, pairPayloadReadBytes_bytes rows⟩
  · rintro ⟨hlen, hword⟩
    rw [pairPayloadBytes, ← hlen, ← hword, pairPayloadWrite_read]

theorem pairPayload_padding_iff (b : ℕ) (raw : List PairPayloadByte) :
    pairPayloadReadBytes raw >>> (39*b) = 0 ↔
      pairPayloadReadBytes raw < 2^(39*b) := by
  rw [Nat.shiftRight_eq_div_pow]
  simp [Nat.div_eq_zero_iff]

theorem pairPayloadBytes_padding (rows : List PairDyadicRow) :
    pairPayloadReadBytes (pairPayloadBytes rows) >>> (39*rows.length) = 0 := by
  rw [pairPayload_padding_iff, pairPayloadReadBytes_bytes]
  exact pairPayloadWord_lt rows

/-- Recursively check each real 39-bit row, with no leftover high row. -/
def pairPayloadDecodeRows : ℕ → ℕ → Option (List PairDyadicRow)
  | 0, z => if z = 0 then some [] else none
  | b+1, z => do
    let q ← pairDyadicDecode (z % 2^39)
    let rows ← pairPayloadDecodeRows b (z / 2^39)
    pure (q :: rows)

theorem pairPayloadDecodeRows_word (rows : List PairDyadicRow) :
    pairPayloadDecodeRows rows.length (pairPayloadWord rows) = some rows := by
  induction rows with
  | nil => rfl
  | cons q rows ih =>
    have hmod : (pairDyadicEncode q + 2^39 * pairPayloadWord rows) % 2^39 =
        pairDyadicEncode q := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pairDyadicEncode_lt q)]
    have hdiv : (pairDyadicEncode q + 2^39 * pairPayloadWord rows) / 2^39 =
        pairPayloadWord rows := by
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2^39),
        Nat.div_eq_of_lt (pairDyadicEncode_lt q), Nat.zero_add]
    rw [pairPayloadWord_cons]
    simp only [List.length_cons, pairPayloadDecodeRows,
      hmod, hdiv, pairDyadicDecode_encode, ih]
    simp

theorem pairPayloadDecodeRows_sound (b z : ℕ) (rows : List PairDyadicRow)
    (h : pairPayloadDecodeRows b z = some rows) :
    rows.length = b ∧ pairPayloadWord rows = z := by
  induction b generalizing z rows with
  | zero =>
    by_cases hz : z = 0
    · simp [pairPayloadDecodeRows, hz] at h
      subst rows
      simp [pairPayloadWord_nil, hz]
    · simp [pairPayloadDecodeRows, hz] at h
  | succ b ih =>
    change ((pairDyadicDecode (z % 2^39)).bind fun q =>
      (pairPayloadDecodeRows b (z / 2^39)).bind fun tail => some (q :: tail)) = some rows at h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hlen, hword⟩ := ih _ _ ht
    refine ⟨by simp [hlen], ?_⟩
    rw [pairPayloadWord_cons, pairDyadicEncode_of_decode _ _ hq, hword]
    exact Nat.mod_add_div z (2^39)

theorem pairPayloadDecodeRows_eq_some_iff (b z : ℕ) (rows : List PairDyadicRow) :
    pairPayloadDecodeRows b z = some rows ↔
      rows.length = b ∧ pairPayloadWord rows = z := by
  constructor
  · exact pairPayloadDecodeRows_sound b z rows
  · rintro ⟨rfl, rfl⟩
    exact pairPayloadDecodeRows_word rows

/-- The checked production-domain encoder also returns the exact logical bit count. -/
def pairPayloadEncode? (rows : List PairDyadicRow) :
    Option (List PairPayloadByte × ℕ) :=
  if 1 ≤ rows.length ∧ rows.length ≤ 10 then
    some (pairPayloadBytes rows, 39*rows.length)
  else none

/-- Length and high padding are checked before the individual row decoders. -/
def pairPayloadDecode (b : ℕ) (raw : List PairPayloadByte) :
    Option (List PairDyadicRow) :=
  if 1 ≤ b ∧ b ≤ 10 ∧ raw.length = pairPayloadByteCount b ∧
      pairPayloadReadBytes raw < 2^(39*b) then
    pairPayloadDecodeRows b (pairPayloadReadBytes raw)
  else none

theorem pairPayloadDecode_bytes (rows : List PairDyadicRow)
    (hlo : 1 ≤ rows.length) (hhi : rows.length ≤ 10) :
    pairPayloadDecode rows.length (pairPayloadBytes rows) = some rows := by
  rw [pairPayloadDecode, if_pos ⟨hlo, hhi, pairPayloadBytes_length rows, by
    rw [pairPayloadReadBytes_bytes]
    exact pairPayloadWord_lt rows⟩, pairPayloadReadBytes_bytes]
  exact pairPayloadDecodeRows_word rows

/-- Acceptance means exactly a valid row count and the canonical byte encoding. -/
theorem pairPayloadDecode_eq_some_iff (b : ℕ) (raw : List PairPayloadByte)
    (rows : List PairDyadicRow) :
    pairPayloadDecode b raw = some rows ↔
      1 ≤ b ∧ b ≤ 10 ∧ rows.length = b ∧ pairPayloadBytes rows = raw := by
  constructor
  · intro h
    unfold pairPayloadDecode at h
    split_ifs at h with hv
    · obtain ⟨hlen, hword⟩ := pairPayloadDecodeRows_sound _ _ _ h
      refine ⟨hv.1, hv.2.1, hlen, (pairPayloadBytes_eq_iff rows raw).mpr ?_⟩
      exact ⟨hlen ▸ hv.2.2.1, hword.symm⟩
  · rintro ⟨hlo, hhi, rfl, rfl⟩
    exact pairPayloadDecode_bytes rows hlo hhi

theorem pairPayloadBytes_of_decode (b : ℕ) (raw : List PairPayloadByte)
    (rows : List PairDyadicRow) (h : pairPayloadDecode b raw = some rows) :
    pairPayloadBytes rows = raw :=
  ((pairPayloadDecode_eq_some_iff b raw rows).mp h).2.2.2

theorem pairPayloadEncode?_eq_some_iff (rows : List PairDyadicRow)
    (raw : List PairPayloadByte) (bits : ℕ) :
    pairPayloadEncode? rows = some (raw, bits) ↔
      1 ≤ rows.length ∧ rows.length ≤ 10 ∧
        pairPayloadBytes rows = raw ∧ 39*rows.length = bits := by
  simp [pairPayloadEncode?, and_assoc]

theorem pairPayloadDecode_zero (raw : List PairPayloadByte) :
    pairPayloadDecode 0 raw = none := by
  simp [pairPayloadDecode]

theorem pairPayloadDecode_too_many (b : ℕ) (raw : List PairPayloadByte) (hb : 10 < b) :
    pairPayloadDecode b raw = none := by
  simp [pairPayloadDecode, Nat.not_le.mpr hb]

theorem pairPayloadDecode_bad_length (b : ℕ) (raw : List PairPayloadByte)
    (h : raw.length ≠ pairPayloadByteCount b) : pairPayloadDecode b raw = none := by
  simp [pairPayloadDecode, h]

theorem pairPayloadDecode_bad_padding (b : ℕ) (raw : List PairPayloadByte)
    (h : 2^(39*b) ≤ pairPayloadReadBytes raw) : pairPayloadDecode b raw = none := by
  simp [pairPayloadDecode, Nat.not_lt.mpr h]

private theorem pairPayload_ofDigits_digit (base : ℕ) (hp : 0 < base)
    (digits : List ℕ) :
    (∀ x ∈ digits, x < base) → ∀ (i : ℕ) (hi : i < digits.length),
      Nat.ofDigits base digits / base^i % base = digits[i] := by
  induction digits with
  | nil =>
    intro _ i hi
    simp at hi
  | cons a digits ih =>
    intro hd i hi
    have ha : a < base := hd a List.mem_cons_self
    have ht : ∀ x ∈ digits, x < base := fun x hx => hd x (List.mem_cons_of_mem a hx)
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, List.getElem_cons_zero, Nat.ofDigits_cons,
        Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt ha
    | succ i =>
      have he : Nat.ofDigits base (a :: digits) / base = Nat.ofDigits base digits := by
        rw [Nat.ofDigits_cons, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt ha,
          Nat.zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, he]
      exact ih ht i (by simpa using hi)

/-- A real byte is the corresponding base-256 digit of the entire integer. -/
theorem pairPayloadReadBytes_digit (raw : List PairPayloadByte) (i : Fin raw.length) :
    pairPayloadReadBytes raw / 256^i.val % 256 = (raw[i]).val := by
  have h := pairPayload_ofDigits_digit 256 (by decide) (raw.map Fin.val)
    (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact a.isLt) i.val (by simp)
  simpa [pairPayloadReadBytes] using h

/-- The actual row at offset 39*i, including all leading zero rows. -/
theorem pairPayloadWord_row (rows : List PairDyadicRow) (i : Fin rows.length) :
    pairPayloadWord rows / 2^(39*i.val) % 2^39 = pairDyadicEncode (rows[i]) := by
  have h := pairPayload_ofDigits_digit (2^39) (by decide) (rows.map pairDyadicEncode)
    (by
      intro x hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact pairDyadicEncode_lt q) i.val (by simp)
  simpa [pairPayloadWord, pow_mul] using h

/-- The bit number within a byte translates to its absolute little-endian position. -/
theorem pairPayloadReadBytes_bit (raw : List PairPayloadByte)
    (i : Fin raw.length) (r : Fin 8) :
    (raw[i]).val.testBit r.val = (pairPayloadReadBytes raw).testBit (8*i.val+r.val) := by
  rw [← pairPayloadReadBytes_digit raw i]
  have hb : 256^i.val = 2^(8*i.val) := by rw [pow_mul]; rfl
  rw [hb]
  change ((pairPayloadReadBytes raw / 2^(8*i.val)) % 2^8).testBit r.val = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [Nat.add_comm]

theorem pairPayloadWord_row_bit (rows : List PairDyadicRow)
    (i : Fin rows.length) (r : Fin 39) :
    (pairDyadicEncode (rows[i])).testBit r.val =
      (pairPayloadWord rows).testBit (39*i.val+r.val) := by
  rw [← pairPayloadWord_row rows i]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [Nat.add_comm]

/-- Every stored count bit occurs at 39*i + 13*k + r in the actual word. -/
theorem pairPayloadWord_field_bit (rows : List PairDyadicRow)
    (i : Fin rows.length) (k : Fin 3) (r : Fin 13) :
    (pairDyadicCounts (rows[i]) k.castSucc).testBit r.val =
      (pairPayloadWord rows).testBit (39*i.val+13*k.val+r.val) := by
  have he : pairDyadicCounts (rows[i]) k.castSucc =
      pairDyadicDigit (pairDyadicEncode (rows[i])) k := by
    rw [pairDyadicDigit_encode]
    fin_cases k <;> rfl
  have hf : (pairDyadicDigit (pairDyadicEncode (rows[i])) k).testBit r.val =
      (pairDyadicEncode (rows[i])).testBit (13*k.val+r.val) := by
    unfold pairDyadicDigit
    have hb : 8192^k.val = 2^(13*k.val) := by rw [pow_mul]; rfl
    rw [hb]
    change ((pairDyadicEncode (rows[i]) / 2^(13*k.val)) % 2^13).testBit r.val = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    simp [Nat.add_comm]
  rw [he, hf]
  simpa only [Fin.val_mk, Nat.add_assoc] using
    pairPayloadWord_row_bit rows i ⟨13*k.val+r.val, by omega⟩

theorem pairPayloadField_byte_index_lt (rows : List PairDyadicRow)
    (i : Fin rows.length) (k : Fin 3) (r : Fin 13) :
    (39*i.val+13*k.val+r.val)/8 < (pairPayloadBytes rows).length := by
  rw [pairPayloadBytes_length]
  have h := (pairPayloadByteCount_bounds rows.length).1
  have hi := i.isLt
  have hk := k.isLt
  have hr := r.isLt
  omega

/-- Direct count-bit to byte-bit correspondence, including fields that cross bytes. -/
theorem pairPayloadBytes_field_bit (rows : List PairDyadicRow)
    (i : Fin rows.length) (k : Fin 3) (r : Fin 13) :
    ((pairPayloadBytes rows)[(39*i.val+13*k.val+r.val)/8]'
      (pairPayloadField_byte_index_lt rows i k r)).val.testBit
        ((39*i.val+13*k.val+r.val)%8) =
      (pairDyadicCounts (rows[i]) k.castSucc).testBit r.val := by
  let p := 39*i.val+13*k.val+r.val
  have hb := pairPayloadReadBytes_bit (pairPayloadBytes rows)
    ⟨p/8, pairPayloadField_byte_index_lt rows i k r⟩
    ⟨p%8, Nat.mod_lt _ (by decide)⟩
  have hp : 8*(p/8)+p%8 = p := by omega
  simp only [pairPayloadReadBytes_bytes, hp] at hb
  exact hb.trans (pairPayloadWord_field_bit rows i k r).symm

/-- Any invalid row total rejects the complete byte payload, even after valid rows. -/
theorem pairPayloadDecode_bad_row (b : ℕ) (raw : List PairPayloadByte)
    (i : ℕ) (hi : i < b)
    (hbad : 4096 < pairDyadicPrefixTotal
      (pairPayloadReadBytes raw / 2^(39*i) % 2^39)) :
    pairPayloadDecode b raw = none := by
  cases hd : pairPayloadDecode b raw with
  | none => rfl
  | some rows =>
    exfalso
    obtain ⟨_, _, hlen, hbytes⟩ := (pairPayloadDecode_eq_some_iff b raw rows).mp hd
    have hir : i < rows.length := by omega
    have hw : pairPayloadReadBytes raw = pairPayloadWord rows :=
      (pairPayloadBytes_eq_iff rows raw).mp hbytes |>.2
    rw [hw, pairPayloadWord_row rows ⟨i, hir⟩, pairDyadicPrefixTotal_encode] at hbad
    have hs := (rows[(⟨i, hir⟩ : Fin rows.length)]).sum_eq
    omega

end Qatlib.QuantumParameterGeneration
