module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Floor

/-!
# Exact rational logarithm enclosures for the pair sampling radius

The computable rational definitions follow the producer's atanh partial sum,
explicit geometric remainder, binary range reduction and upward dyadic ceiling.
Bounds hold for every rational input at least one; no finite lookup table or
assumed logarithm oracle is used.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Finset

namespace Qatlib.QuantumParameterGeneration

def pairAtanhLogLower (z : ℚ) (terms : ℕ) : ℚ :=
  2 * ∑ i ∈ range terms, ((z - 1) / (z + 1)) ^ (2*i+1) / (2*i+1)

def pairAtanhLogRemainder (z : ℚ) (terms : ℕ) : ℚ :=
  2 * ((z - 1) / (z + 1)) ^ (2*terms+1) /
    ((2*terms+1) * (1 - ((z - 1) / (z + 1)) ^ 2))

def pairAtanhLogUpper (z : ℚ) (terms : ℕ) : ℚ :=
  pairAtanhLogLower z terms + pairAtanhLogRemainder z terms

private theorem pairLogSeries (z : ℝ) (hz : 1 ≤ z) :
    HasSum (fun i : ℕ => 2 * ((z - 1)/(z+1)) ^ (2*i+1) / (2*i+1))
      (Real.log z) := by
  have h := Real.hasSum_log_one_add (sub_nonneg.mpr hz)
  have he : z - 1 + 2 = z + 1 := by ring
  have he' : 1 + (z-1) = z := by ring
  rw [he, he'] at h
  convert h using 1
  ext i
  ring

private theorem pairLogSeries_bounds (z : ℝ) (hz : 1 ≤ z) (n : ℕ) :
    (2 * ∑ i ∈ range n, ((z-1)/(z+1))^(2*i+1)/(2*i+1) ≤ Real.log z) ∧
    Real.log z ≤
      2 * ∑ i ∈ range n, ((z-1)/(z+1))^(2*i+1)/(2*i+1) +
      2 * ((z-1)/(z+1))^(2*n+1)/((2*n+1)*(1-((z-1)/(z+1))^2)) := by
  let t : ℝ := (z-1)/(z+1)
  let f : ℕ → ℝ := fun i => 2*t^(2*i+1)/(2*i+1)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith : (0:ℝ) < z+1)).mpr (by linarith)
  have ht2 : t^2 < 1 := by nlinarith
  have hf : HasSum f (Real.log z) := pairLogSeries z hz
  have hs : (∑ i ∈ range n, f i) =
      2 * ∑ i ∈ range n, ((z-1)/(z+1))^(2*i+1)/(2*i+1) := by
    simp [f,t,mul_sum,mul_div_assoc]
  constructor
  · rw [← hs, ← hf.tsum_eq]
    exact hf.summable.sum_le_tsum (range n) (fun i _ => by dsimp [f]; positivity)
  · have htail : Summable (fun i => f (i+n)) := (summable_nat_add_iff n).mpr hf.summable
    let c : ℝ := 2*t^(2*n+1)/(2*n+1)
    have hg : HasSum (fun i : ℕ => c * (t^2)^i) (c * (1-t^2)⁻¹) :=
      (hasSum_geometric_of_abs_lt_one (by rwa [abs_of_nonneg (sq_nonneg t)])).mul_left c
    have hbound (i : ℕ) : f (i+n) ≤ c * (t^2)^i := by
      have hp : t^(2*(i+n)+1) = t^(2*n+1)*(t^2)^i := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      dsimp only [f,c]
      rw [hp]
      calc
        _ ≤ (2*(t^(2*n+1)*(t^2)^i))/(2*n+1) := by
          apply div_le_div_of_nonneg_left (by positivity)
          · positivity
          · exact_mod_cast (show 2*n+1 ≤ 2*(i+n)+1 by omega)
        _ = _ := by ring
    have hle := htail.tsum_le_tsum hbound hg.summable
    rw [hg.tsum_eq] at hle
    have hdecomp := hf.summable.sum_add_tsum_nat_add n
    rw [hf.tsum_eq,hs] at hdecomp
    have he : c * (1-t^2)⁻¹ = 2*t^(2*n+1)/((2*n+1)*(1-t^2)) := by
      simp only [c, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [he] at hle
    dsimp [t] at hle
    linarith

theorem pairAtanhLogBounds (z : ℚ) (hz : 1 ≤ z) (terms : ℕ) :
    (pairAtanhLogLower z terms : ℝ) ≤ Real.log (z : ℝ) ∧
      Real.log (z : ℝ) ≤ (pairAtanhLogUpper z terms : ℝ) := by
  have h := pairLogSeries_bounds (z:ℝ) (by exact_mod_cast hz) terms
  simpa [pairAtanhLogLower,pairAtanhLogUpper,pairAtanhLogRemainder] using h


def pairLogExponent (x : ℚ) : ℕ :=
  let d := x.num.toNat.log2 - x.den.log2
  if x < (2 : ℚ)^d then d-1 else d

private theorem pairQuotientExponent_bounds (p q : ℕ) (hq : 0 < q) (hpq : q ≤ p) :
    let x : ℚ := p/q
    let d := p.log2-q.log2
    let k := if x < (2 : ℚ)^d then d-1 else d
    (2 : ℚ)^k ≤ x ∧ x < (2 : ℚ)^(k+1) := by
  let a := p.log2
  let b := q.log2
  let d := a-b
  have hp0 : p ≠ 0 := by omega
  have hqR : (0 : ℚ) < q := by exact_mod_cast hq
  have hba : b ≤ a :=
    (Nat.le_log2 hp0).mpr ((Nat.log2_self_le (by omega : q ≠ 0)).trans hpq)
  have hd : d+b=a := Nat.sub_add_cancel hba
  have hpl : (2 : ℚ)^a ≤ p := by exact_mod_cast Nat.log2_self_le hp0
  have hpu : (p : ℚ) < 2^(a+1) := by exact_mod_cast (Nat.lt_log2_self (n:=p))
  have hql : (2 : ℚ)^b ≤ q := by exact_mod_cast Nat.log2_self_le (by omega : q ≠ 0)
  have hqu : (q : ℚ) < 2^(b+1) := by exact_mod_cast (Nat.lt_log2_self (n:=q))
  have hx : (1 : ℚ) ≤ p/q := by
    apply (le_div_iff₀ hqR).mpr
    simpa using (show (q : ℚ) ≤ p by exact_mod_cast hpq)
  have hu : (p : ℚ)/q < 2^(d+1) := by
    apply (div_lt_iff₀ hqR).mpr
    calc
      (p : ℚ) < 2^(a+1) := hpu
      _ = 2^(d+1) * 2^b := by
        rw [← pow_add]
        congr 1
        omega
      _ ≤ 2^(d+1) * q := mul_le_mul_of_nonneg_left hql (by positivity)
  change (2 : ℚ)^(if (p : ℚ)/q < 2^d then d-1 else d) ≤ (p : ℚ)/q ∧
    (p : ℚ)/q < 2^((if (p : ℚ)/q < 2^d then d-1 else d)+1)
  split_ifs with hlt
  · have hdpos : 0 < d := by
      by_contra hh
      have he : d=0 := by omega
      simp only [he,pow_zero] at hlt
      exact (not_lt_of_ge hx) hlt
    constructor
    · apply (le_div_iff₀ hqR).mpr
      apply le_of_lt
      calc
        2^(d-1)* (q : ℚ) < 2^(d-1)*2^(b+1) :=
          mul_lt_mul_of_pos_left hqu (by positivity)
        _ = 2^a := by
          rw [← pow_add]
          congr 1
          omega
        _ ≤ p := hpl
    · simpa [Nat.sub_add_cancel hdpos] using hlt
  · exact ⟨le_of_not_gt hlt,hu⟩

theorem pairLogExponent_bounds (x : ℚ) (hx : 1 ≤ x) :
    (2 : ℚ)^(pairLogExponent x) ≤ x ∧ x < (2 : ℚ)^(pairLogExponent x+1) := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr (le_trans (by norm_num) hx)
  have hcast : (x.num.toNat : ℚ) = (x.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hn
  have hrepr : (x.num.toNat : ℚ)/x.den = x := by
    rw [hcast,Rat.num_div_den]
  have hq : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hpq : x.den ≤ x.num.toNat := by
    have h := (le_div_iff₀ hq).mp (show (1 : ℚ) ≤ x.num.toNat/x.den by simpa [hrepr] using hx)
    norm_num only [one_mul] at h
    exact_mod_cast h
  have h := pairQuotientExponent_bounds x.num.toNat x.den x.den_pos hpq
  simpa only [hrepr,pairLogExponent] using h


/-- The exact normalized rational supplied to the 24-term series. -/
def pairLogReducedArgument (x : ℚ) : ℚ :=
  x / (2 : ℚ)^(pairLogExponent x)

theorem pairLogReducedArgument_bounds (x : ℚ) (hx : 1 ≤ x) :
    1 ≤ pairLogReducedArgument x ∧ pairLogReducedArgument x < 2 := by
  have h := pairLogExponent_bounds x hx
  have hp : (0 : ℚ) < 2^(pairLogExponent x) := by positivity
  constructor
  · exact (le_div_iff₀ hp).mpr (by simpa [pairLogReducedArgument] using h.1)
  · apply (div_lt_iff₀ hp).mpr
    simpa [pow_succ,mul_comm] using h.2

/-- The ordinary nonnegative-integer bit length, including its zero convention. -/
def pairLogBitLength (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.log2 + 1

/-- The exponent uses precisely the producer's bit-length difference and one-step correction. -/
theorem pairLogExponent_bitLength (x : ℚ) (hx : 1 ≤ x) :
    pairLogExponent x =
      let d := pairLogBitLength x.num.toNat - pairLogBitLength x.den
      if x < (2 : ℚ)^d then d-1 else d := by
  have hn : 0 < x.num := Rat.num_pos.mpr (lt_of_lt_of_le (by norm_num) hx)
  have hp : x.num.toNat ≠ 0 := by omega
  have hq : x.den ≠ 0 := ne_of_gt x.den_pos
  simp [pairLogExponent,pairLogBitLength,hp,hq]

/-- Rational series cap before the dyadic ceiling, with a general truncation length. -/
def pairLogUpperRational (x : ℚ) (terms : ℕ) : ℚ :=
  (pairLogExponent x : ℚ) * pairAtanhLogUpper 2 terms +
    pairAtanhLogUpper (pairLogReducedArgument x) terms

theorem pairLogUpperRational_bound (x : ℚ) (hx : 1 ≤ x) (terms : ℕ) :
    Real.log (x : ℝ) ≤ (pairLogUpperRational x terms : ℝ) := by
  let k := pairLogExponent x
  let z := pairLogReducedArgument x
  have hz : 1 ≤ z := (pairLogReducedArgument_bounds x hx).1
  have hzR : (0 : ℝ) < z := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ)<1) hz)
  have heQ : x = (2 : ℚ)^k * z := by
    dsimp [z,k,pairLogReducedArgument]
    field_simp
  have heR : (x : ℝ) = (2 : ℝ)^k * (z : ℝ) := by exact_mod_cast heQ
  have hl : Real.log (x : ℝ) = (k : ℝ)*Real.log 2 + Real.log (z : ℝ) := by
    rw [heR,Real.log_mul (by positivity) (ne_of_gt hzR),Real.log_pow]
  have htwo := (pairAtanhLogBounds 2 (by norm_num) terms).2
  have hnorm := (pairAtanhLogBounds z hz terms).2
  calc
    Real.log (x : ℝ) = (k : ℝ)*Real.log 2 + Real.log (z : ℝ) := hl
    _ ≤ (k : ℝ)*(pairAtanhLogUpper 2 terms : ℝ) +
      (pairAtanhLogUpper z terms : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left htwo (by positivity)) hnorm
    _ = (pairLogUpperRational x terms : ℝ) := by simp [pairLogUpperRational,k,z]

theorem pairLogUpperRational_nonneg (x : ℚ) (hx : 1 ≤ x) (terms : ℕ) :
    0 ≤ pairLogUpperRational x terms := by
  have h := (Real.log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast hx)).trans
    (pairLogUpperRational_bound x hx terms)
  exact_mod_cast h

/-- The actual 24-term producer cap, rounded upward to the requested dyadic precision. -/
def pairLogUpperNumerator (x : ℚ) (bits : ℕ) : ℤ :=
  ⌈(2 : ℚ)^bits * pairLogUpperRational x 24⌉

theorem pairLogUpperNumerator_nonneg (x : ℚ) (hx : 1 ≤ x) (bits : ℕ) :
    0 ≤ pairLogUpperNumerator x bits := by
  exact Int.ceil_nonneg (mul_nonneg (by positivity) (pairLogUpperRational_nonneg x hx 24))

/-- Integer acceptance is exactly the upper-grid comparison, not a floating-point approximation. -/
theorem pairLogUpperNumerator_le_iff (x : ℚ) (bits : ℕ) (j : ℤ) :
    pairLogUpperNumerator x bits ≤ j ↔
      pairLogUpperRational x 24 ≤ (j : ℚ)/(2 : ℚ)^bits := by
  rw [pairLogUpperNumerator,Int.ceil_le,le_div_iff₀ (by positivity : (0:ℚ)<2^bits)]
  rw [mul_comm ((2:ℚ)^bits)]

theorem pairLogUpperNumerator_rounds_up (x : ℚ) (bits : ℕ) :
    pairLogUpperRational x 24 ≤ (pairLogUpperNumerator x bits : ℚ)/(2 : ℚ)^bits :=
  (pairLogUpperNumerator_le_iff x bits (pairLogUpperNumerator x bits)).mp le_rfl

theorem pairLogUpperNumerator_rounding_error (x : ℚ) (bits : ℕ) :
    (pairLogUpperNumerator x bits : ℚ)/(2 : ℚ)^bits <
      pairLogUpperRational x 24 + 1/(2 : ℚ)^bits := by
  apply (div_lt_iff₀ (by positivity : (0:ℚ)<2^bits)).mpr
  have h := Int.ceil_lt_add_one ((2 : ℚ)^bits * pairLogUpperRational x 24)
  dsimp only [pairLogUpperNumerator]
  calc
    _ < (2 : ℚ)^bits * pairLogUpperRational x 24 + 1 := h
    _ = _ := by field_simp

theorem pairLogUpperNumerator_bound (x : ℚ) (hx : 1 ≤ x) (bits : ℕ) :
    Real.log (x : ℝ) ≤ (pairLogUpperNumerator x bits : ℝ)/(2 : ℝ)^bits := by
  have h := pairLogUpperNumerator_rounds_up x bits
  have hR : (pairLogUpperRational x 24 : ℝ) ≤
      (pairLogUpperNumerator x bits : ℝ)/(2 : ℝ)^bits := by exact_mod_cast h
  exact (pairLogUpperRational_bound x hx 24).trans hR

theorem pairLogUpperNumerator_one (bits : ℕ) : pairLogUpperNumerator 1 bits = 0 := by
  simp [pairLogUpperNumerator,pairLogUpperRational,pairLogReducedArgument,
    pairLogExponent,pairAtanhLogUpper,pairAtanhLogLower,pairAtanhLogRemainder]

end Qatlib.QuantumParameterGeneration
