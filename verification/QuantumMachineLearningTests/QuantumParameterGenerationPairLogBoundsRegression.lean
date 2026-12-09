import QuantumMachineLearning.QuantumParameterGeneration.PairLogBounds

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

private theorem r25LogExponent_eq (x : ℚ) (hx : 1 ≤ x) (k : ℕ)
    (hl : (2 : ℚ)^k ≤ x) (hu : x < (2 : ℚ)^(k+1)) :
    pairLogExponent x = k := by
  have h := pairLogExponent_bounds x hx
  apply le_antisymm
  · by_contra hh
    have hs : k+1 ≤ pairLogExponent x := by omega
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hs
    exact (not_lt_of_ge (hp.trans h.1)) hu
  · by_contra hh
    have hs : pairLogExponent x+1 ≤ k := by omega
    have hp := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hs
    exact (not_lt_of_ge (hp.trans hl)) h.2

-- The quantified logarithm enclosure consumes the actual rational sums.
example (z : ℚ) (hz : 1 ≤ z) (terms : ℕ) :
    (pairAtanhLogLower z terms : ℝ) ≤ Real.log (z : ℝ) ∧
      Real.log (z : ℝ) ≤ (pairAtanhLogUpper z terms : ℝ) :=
  pairAtanhLogBounds z hz terms

-- A zero transform is exact at every truncation length.
example (terms : ℕ) :
    pairAtanhLogLower 1 terms = 0 ∧ pairAtanhLogUpper 1 terms = 0 := by
  simp [pairAtanhLogLower,pairAtanhLogUpper,pairAtanhLogRemainder]

-- The actual remainder has the extra (2*terms+1) denominator.
example : pairAtanhLogLower 2 1 = (2/3 : ℚ) ∧
    pairAtanhLogRemainder 2 1 = (1/36 : ℚ) ∧
    pairAtanhLogUpper 2 1 = (25/36 : ℚ) := by
  norm_num [pairAtanhLogLower,pairAtanhLogRemainder,pairAtanhLogUpper,Finset.sum_range_succ]

example : (2/3 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (25/36 : ℝ) := by
  have h := pairAtanhLogBounds 2 (by norm_num) 1
  norm_num [pairAtanhLogLower,pairAtanhLogRemainder,pairAtanhLogUpper,
    Finset.sum_range_succ] at h
  exact h

example : pairAtanhLogLower 2 2 = (56/81 : ℚ) ∧
    pairAtanhLogUpper 2 2 = (1123/1620 : ℚ) := by
  norm_num [pairAtanhLogLower,pairAtanhLogRemainder,pairAtanhLogUpper,Finset.sum_range_succ]

example : (56/81 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (1123/1620 : ℝ) := by
  have h := pairAtanhLogBounds 2 (by norm_num) 2
  norm_num [pairAtanhLogLower,pairAtanhLogRemainder,pairAtanhLogUpper,
    Finset.sum_range_succ] at h
  exact h

-- Integer boundaries and nonintegral rationals exercise both correction branches.
example : pairLogExponent 1 = 0 := by decide
example : pairLogExponent 2 = 1 := by decide
example : pairLogExponent 3 = 1 := by decide
example : pairLogExponent (4/3) = 0 :=
  r25LogExponent_eq _ (by norm_num) 0 (by norm_num) (by norm_num)
example : pairLogExponent (8/3) = 1 :=
  r25LogExponent_eq _ (by norm_num) 1 (by norm_num) (by norm_num)
example : pairLogExponent (127/16) = 2 :=
  r25LogExponent_eq _ (by norm_num) 2 (by norm_num) (by norm_num)
example : pairLogExponent (128/16) = 3 :=
  r25LogExponent_eq _ (by norm_num) 3 (by norm_num) (by norm_num)

example : pairLogReducedArgument (8/3) = (4/3 : ℚ) := by
  have h := r25LogExponent_eq (8/3) (by norm_num) 1 (by norm_num) (by norm_num)
  norm_num [pairLogReducedArgument,h]

example (x : ℚ) (hx : 1 ≤ x) :
    (2 : ℚ)^(pairLogExponent x) ≤ x ∧ x < (2 : ℚ)^(pairLogExponent x+1) :=
  pairLogExponent_bounds x hx

example (x : ℚ) (hx : 1 ≤ x) :
    1 ≤ pairLogReducedArgument x ∧ pairLogReducedArgument x < 2 :=
  pairLogReducedArgument_bounds x hx

-- The ordinary bit-length formula and the one-step decrement are both retained.
example (x : ℚ) (hx : 1 ≤ x) :
    pairLogExponent x =
      let d := pairLogBitLength x.num.toNat - pairLogBitLength x.den
      if x < (2 : ℚ)^d then d-1 else d :=
  pairLogExponent_bitLength x hx

example (x : ℚ) (hx : 1 ≤ x) (terms : ℕ) :
    Real.log (x : ℝ) ≤ (pairLogUpperRational x terms : ℝ) :=
  pairLogUpperRational_bound x hx terms

example (x : ℚ) (hx : 1 ≤ x) (bits : ℕ) :
    0 ≤ pairLogUpperNumerator x bits :=
  pairLogUpperNumerator_nonneg x hx bits

example (x : ℚ) (hx : 1 ≤ x) (bits : ℕ) :
    Real.log (x : ℝ) ≤ (pairLogUpperNumerator x bits : ℝ)/(2 : ℝ)^bits :=
  pairLogUpperNumerator_bound x hx bits

-- Every integer below the returned cap fails the exact upper-grid condition.
example (x : ℚ) (bits : ℕ) (j : ℤ) (hj : j < pairLogUpperNumerator x bits) :
    (j : ℚ)/(2 : ℚ)^bits < pairLogUpperRational x 24 := by
  apply lt_of_not_ge
  intro h
  have hh := (pairLogUpperNumerator_le_iff x bits j).mpr h
  omega

example (x : ℚ) (bits : ℕ) :
    (pairLogUpperNumerator x bits : ℚ)/(2 : ℚ)^bits <
      pairLogUpperRational x 24 + 1/(2 : ℚ)^bits :=
  pairLogUpperNumerator_rounding_error x bits

-- This rewrites ceil to the exact signed integer division used by ceil_div.
example (x : ℚ) (bits : ℕ) :
    pairLogUpperNumerator x bits =
      -(-(pairLogUpperRational x 24).num * (2 : ℤ)^bits /
        (pairLogUpperRational x 24).den) := by
  let upper := pairLogUpperRational x 24
  have hrepr : (2 : ℚ)^bits * upper =
      ((upper.num * (2 : ℤ)^bits : ℤ) : ℚ)/upper.den := by
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    calc
      _ = (upper.num : ℚ)/upper.den * (2 : ℚ)^bits := by rw [Rat.num_div_den]; ring
      _ = _ := by ring
  rw [pairLogUpperNumerator,hrepr,Rat.ceil_intCast_div_natCast]
  simp only [upper, neg_mul]

-- Actual pair-family log arguments have one proof for all positive block counts.
example (b : ℕ) (hb : 1 ≤ b) :
    Real.log (3600*(b : ℝ)) ≤
      (pairLogUpperNumerator (3600*(b : ℚ)) 48 : ℝ)/(2 : ℝ)^48 := by
  have hq : (1 : ℚ) ≤ 3600*(b : ℚ) := by
    have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
    linarith
  simpa using pairLogUpperNumerator_bound (3600*(b : ℚ)) hq 48

example : pairLogUpperNumerator 1 48 = 0 := pairLogUpperNumerator_one 48

#print axioms pairAtanhLogBounds
#print axioms pairLogExponent_bounds
#print axioms pairLogExponent_bitLength
#print axioms pairLogReducedArgument_bounds
#print axioms pairLogUpperRational_bound
#print axioms pairLogUpperNumerator_nonneg
#print axioms pairLogUpperNumerator_le_iff
#print axioms pairLogUpperNumerator_rounding_error
#print axioms pairLogUpperNumerator_bound

end Qatlib.QuantumParameterGeneration
