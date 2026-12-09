module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSpinKernel

/-!
# Dyadic four-cell pair payloads and the checked 39-bit row codec

The cell order is (++,+-,-+,--), with grid 4096. A row contains four
nonnegative integer masses summing to that grid. The first three masses
occupy little-endian 13-bit fields; the fourth is recovered as a remainder.
These are integer-code and fitted-law theorems, not Python byte-array semantics.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

/-- The exact four-cell table accepted by the full-pair fitted-law routine. -/
structure PairDyadicRow where
  q0 : ℕ
  q1 : ℕ
  q2 : ℕ
  q3 : ℕ
  sum_eq : q0 + q1 + q2 + q3 = 4096
  deriving DecidableEq

@[ext]
theorem PairDyadicRow.ext {q r : PairDyadicRow}
    (h0 : q.q0 = r.q0) (h1 : q.q1 = r.q1)
    (h2 : q.q2 = r.q2) (h3 : q.q3 = r.q3) : q = r := by
  cases q
  cases r
  simp_all

/-- Public cell order, suitable for the output of a rounding procedure. -/
def pairDyadicCounts (q : PairDyadicRow) : Fin 4 → ℕ :=
  ![q.q0, q.q1, q.q2, q.q3]

theorem pairDyadicCounts_sum (q : PairDyadicRow) :
    (∑ k, pairDyadicCounts q k) = 4096 := by
  simpa [pairDyadicCounts, Fin.sum_univ_succ, Nat.add_assoc] using q.sum_eq

/-- Any correctly normalized integer count vector gives a payload row. -/
def pairDyadicRowOfCounts (C : Fin 4 → ℕ) (hC : (∑ k, C k) = 4096) :
    PairDyadicRow where
  q0 := C 0
  q1 := C 1
  q2 := C 2
  q3 := C 3
  sum_eq := by
    simpa [Fin.sum_univ_succ, Nat.add_assoc] using hC

theorem pairDyadicCounts_ofCounts (C : Fin 4 → ℕ) (hC : (∑ k, C k) = 4096) :
    pairDyadicCounts (pairDyadicRowOfCounts C hC) = C := by
  funext k
  fin_cases k <;> rfl

theorem pairDyadicRowOfCounts_counts (q : PairDyadicRow) :
    pairDyadicRowOfCounts (pairDyadicCounts q) (pairDyadicCounts_sum q) = q := by
  apply PairDyadicRow.ext <;> rfl

theorem pairDyadicRow_bounds (q : PairDyadicRow) :
    q.q0 ≤ 4096 ∧ q.q1 ≤ 4096 ∧ q.q2 ≤ 4096 ∧ q.q3 ≤ 4096 := by
  have h := q.sum_eq
  omega

/-- Boolean false is spin +1; Boolean true is spin -1. -/
def pairDyadicCell (q : PairDyadicRow) : Bool × Bool → ℕ
  | (false, false) => q.q0
  | (false, true) => q.q1
  | (true, false) => q.q2
  | (true, true) => q.q3

/-- Three exact fitted moments, in the order s, t, s*t. -/
noncomputable def pairDyadicMoment (q : PairDyadicRow) (k : Fin 3) : ℝ :=
  if k.val = 0 then ((q.q0 : ℝ) + q.q1 - q.q2 - q.q3) / 4096
  else if k.val = 1 then ((q.q0 : ℝ) - q.q1 + q.q2 - q.q3) / 4096
  else ((q.q0 : ℝ) - q.q1 - q.q2 + q.q3) / 4096

private theorem pairDyadic_sum_real (q : PairDyadicRow) :
    (q.q0 : ℝ) + q.q1 + q.q2 + q.q3 = 4096 := by
  exact_mod_cast q.sum_eq

/-- The fitted moments recover each actual quantized atom, including zero atoms. -/
theorem pairDyadicCell_mass (q : PairDyadicRow) (s : Bool × Bool) :
    pairSpinWeight (pairDyadicMoment q 0) (pairDyadicMoment q 1)
      (pairDyadicMoment q 2) s / 4 = (pairDyadicCell q s : ℝ) / 4096 := by
  have h := pairDyadic_sum_real q
  rcases s with ⟨s, t⟩
  cases s <;> cases t <;>
    norm_num [pairSpinWeight, pairDyadicMoment, pairDyadicCell, kernelSpin] <;>
    linarith

theorem pairDyadicMoment_admissible (q : PairDyadicRow) :
    pairSpinAdmissible (pairDyadicMoment q 0)
      (pairDyadicMoment q 1) (pairDyadicMoment q 2) := by
  have h0 := pairDyadicCell_mass q (false, false)
  have h1 := pairDyadicCell_mass q (false, true)
  have h2 := pairDyadicCell_mass q (true, false)
  have h3 := pairDyadicCell_mass q (true, true)
  norm_num [pairSpinWeight, pairDyadicCell, kernelSpin] at h0 h1 h2 h3
  have n0 : (0 : ℝ) ≤ q.q0 := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ q.q1 := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ q.q2 := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ q.q3 := Nat.cast_nonneg _
  unfold pairSpinAdmissible
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- Fitted moments have their natural range, not the narrower source range. -/
theorem pairDyadicMoment_range (q : PairDyadicRow) (k : Fin 3) :
    pairDyadicMoment q k ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := pairDyadic_sum_real q
  have n0 : (0 : ℝ) ≤ q.q0 := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ q.q1 := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ q.q2 := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ q.q3 := Nat.cast_nonneg _
  fin_cases k <;> norm_num [pairDyadicMoment, Set.mem_Icc] <;> constructor <;> linarith

/-- No fitted-law legality premise is needed beyond the actual integer rows. -/
theorem pairDyadicRecordProb_is_law {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (rows : ι → PairDyadicRow) :
    (∀ x, 0 ≤ pairRecordProb e
      (fun i => pairDyadicMoment (rows i) 0)
      (fun i => pairDyadicMoment (rows i) 1)
      (fun i => pairDyadicMoment (rows i) 2) x) ∧
    (∑ x, pairRecordProb e
      (fun i => pairDyadicMoment (rows i) 0)
      (fun i => pairDyadicMoment (rows i) 1)
      (fun i => pairDyadicMoment (rows i) 2) x) = 1 :=
  pairRecordProb_is_law e _ _ _ (fun i => pairDyadicMoment_admissible (rows i))

/-- The original mass is the product of cell probabilities split over nuisance. -/
theorem pairDyadicRecordProb_formula {ι X Y : Type*}
    [Fintype ι] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (rows : ι → PairDyadicRow) (x : X) :
    pairRecordProb e
      (fun i => pairDyadicMoment (rows i) 0)
      (fun i => pairDyadicMoment (rows i) 1)
      (fun i => pairDyadicMoment (rows i) 2) x =
        (∏ i, (pairDyadicCell (rows i) ((e x).1 i) : ℝ) / 4096) /
          (Fintype.card Y : ℝ) := by
  have hw (i : ι) :
      pairSpinWeight (pairDyadicMoment (rows i) 0) (pairDyadicMoment (rows i) 1)
        (pairDyadicMoment (rows i) 2) ((e x).1 i) =
          4 * ((pairDyadicCell (rows i) ((e x).1 i) : ℝ) / 4096) := by
    linarith [pairDyadicCell_mass (rows i) ((e x).1 i)]
  unfold pairRecordProb pairProductWeight pairRecordScale
  simp_rw [hw]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ]
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h4 : (4 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  field_simp

/-- The actual little-endian three-field row integer. -/
def pairDyadicEncode (q : PairDyadicRow) : ℕ :=
  q.q0 + 8192 * q.q1 + 67108864 * q.q2

/-- The natural-number formula agrees with the implementation's left shifts. -/
theorem pairDyadicEncode_bitwise (q : PairDyadicRow) :
    pairDyadicEncode q = q.q0 + (q.q1 <<< 13) + (q.q2 <<< 26) := by
  norm_num [pairDyadicEncode, Nat.shiftLeft_eq, Nat.mul_comm]

/-- The implementation's 13-bit field extraction, expressed by division/modulo. -/
def pairDyadicDigit (z : ℕ) (k : Fin 3) : ℕ :=
  z / 8192 ^ k.val % 8192

/-- Field extraction is exactly the right-shift/bit-mask expression. -/
theorem pairDyadicDigit_bitwise (z : ℕ) (k : Fin 3) :
    pairDyadicDigit z k = (z >>> (13 * k.val)) &&& 8191 := by
  change pairDyadicDigit z k = (z >>> (13 * k.val)) &&& (2 ^ 13 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  norm_num [pairDyadicDigit, pow_mul]

/-- Zero high padding is equivalent to the 39-bit bound. -/
theorem pairDyadic_padding_iff (z : ℕ) : z >>> 39 = 0 ↔ z < 2 ^ 39 := by
  norm_num [Nat.shiftRight_eq_div_pow]

def pairDyadicPrefixTotal (z : ℕ) : ℕ :=
  pairDyadicDigit z 0 + pairDyadicDigit z 1 + pairDyadicDigit z 2

/-- Both the unused high bits and the omitted-cell remainder are checked. -/
def pairDyadicDecode (z : ℕ) : Option PairDyadicRow :=
  if h : z < 2 ^ 39 ∧ pairDyadicPrefixTotal z ≤ 4096 then
    some {
      q0 := pairDyadicDigit z 0
      q1 := pairDyadicDigit z 1
      q2 := pairDyadicDigit z 2
      q3 := 4096 - pairDyadicPrefixTotal z
      sum_eq := by
        have hs := h.2
        dsimp [pairDyadicPrefixTotal] at hs ⊢
        omega }
  else none

theorem pairDyadicEncode_lt (q : PairDyadicRow) :
    pairDyadicEncode q < 2 ^ 39 := by
  have h := q.sum_eq
  norm_num [pairDyadicEncode]
  omega

theorem pairDyadicDigit_encode (q : PairDyadicRow) (k : Fin 3) :
    pairDyadicDigit (pairDyadicEncode q) k =
      if k.val = 0 then q.q0 else if k.val = 1 then q.q1 else q.q2 := by
  have h := q.sum_eq
  fin_cases k <;> norm_num [pairDyadicDigit, pairDyadicEncode] <;> omega

theorem pairDyadicPrefixTotal_encode (q : PairDyadicRow) :
    pairDyadicPrefixTotal (pairDyadicEncode q) = q.q0 + q.q1 + q.q2 := by
  simp [pairDyadicPrefixTotal, pairDyadicDigit_encode]

theorem pairDyadic_recombine (z : ℕ) (hz : z < 2 ^ 39) :
    pairDyadicDigit z 0 + 8192 * pairDyadicDigit z 1 +
      67108864 * pairDyadicDigit z 2 = z := by
  norm_num [pairDyadicDigit] at hz ⊢
  omega

/-- Every legal table survives the actual integer packing and checked decoder. -/
theorem pairDyadicDecode_encode (q : PairDyadicRow) :
    pairDyadicDecode (pairDyadicEncode q) = some q := by
  have hs : pairDyadicPrefixTotal (pairDyadicEncode q) ≤ 4096 := by
    rw [pairDyadicPrefixTotal_encode]
    have h := q.sum_eq
    omega
  rw [pairDyadicDecode, dif_pos ⟨pairDyadicEncode_lt q, hs⟩]
  apply congrArg some
  apply PairDyadicRow.ext
  · simp [pairDyadicDigit_encode]
  · simp [pairDyadicDigit_encode]
  · simp [pairDyadicDigit_encode]
  · simp only [pairDyadicPrefixTotal_encode]
    have h := q.sum_eq
    omega

/-- Every accepted integer is the canonical encoding of the decoded table. -/
theorem pairDyadicEncode_of_decode (z : ℕ) (q : PairDyadicRow)
    (h : pairDyadicDecode z = some q) : pairDyadicEncode q = z := by
  unfold pairDyadicDecode at h
  split at h
  next hz =>
    have hq := Option.some.inj h
    rw [← hq]
    exact pairDyadic_recombine z hz.1
  next hz => contradiction

theorem pairDyadicDecode_eq_some_iff (z : ℕ) (q : PairDyadicRow) :
    pairDyadicDecode z = some q ↔ pairDyadicEncode q = z := by
  constructor
  · exact pairDyadicEncode_of_decode z q
  · intro h
    rw [← h]
    exact pairDyadicDecode_encode q

theorem pairDyadicEncode_injective : Function.Injective pairDyadicEncode := by
  intro q r h
  apply Option.some.inj
  rw [← pairDyadicDecode_encode q, ← pairDyadicDecode_encode r, h]

theorem pairDyadicDecode_none_iff (z : ℕ) :
    pairDyadicDecode z = none ↔ 2 ^ 39 ≤ z ∨ 4096 < pairDyadicPrefixTotal z := by
  simp [pairDyadicDecode]
  omega

theorem pairDyadicDecode_sound (z : ℕ) (q : PairDyadicRow)
    (h : pairDyadicDecode z = some q) :
    pairDyadicEncode q = z ∧
      pairSpinAdmissible (pairDyadicMoment q 0)
        (pairDyadicMoment q 1) (pairDyadicMoment q 2) :=
  ⟨pairDyadicEncode_of_decode z q h, pairDyadicMoment_admissible q⟩

end Qatlib.QuantumParameterGeneration
