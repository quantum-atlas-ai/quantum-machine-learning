module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSamplingConfidence
public import QuantumMachineLearning.QuantumParameterGeneration.PairLogBounds
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

/-!
# Integer square-root rounding and outward rational concentration radii

The valid-input algorithm is the same ceil-div, integer-square-root and
one-step correction used by qatlas_exact_stopping.sqrt_upper. The signed
checked entry point makes its domain failures explicit. No square-root
correctness or outward-rounding hypothesis is supplied by callers.
-/

def pairCeilDiv (a b : ℕ) : ℕ := a ⌈/⌉ b

theorem pairCeilDiv_le_iff (a b k : ℕ) (hb : 0 < b) :
    pairCeilDiv a b ≤ k ↔ a ≤ b * k := ceilDiv_le_iff_le_mul hb

theorem pairCeilDiv_int (a b : ℕ) (hb : 0 < b) :
    (pairCeilDiv a b : ℤ) = - (-(a : ℤ) / (b : ℤ)) := by
  have hbI : (0 : ℤ) < b := by exact_mod_cast hb
  have hneg : (-(a : ℤ) / (b : ℤ)) ≤ 0 :=
    Int.ediv_nonpos_of_nonpos_of_neg (by omega) hbI
  have hk : 0 ≤ - (-(a : ℤ) / (b : ℤ)) := by omega
  have hcast : ((- (-(a : ℤ) / (b : ℤ))).toNat : ℤ) =
      - (-(a : ℤ) / (b : ℤ)) := Int.toNat_of_nonneg hk
  apply le_antisymm
  · have hdiv := Int.ediv_mul_le (-(a : ℤ)) (ne_of_gt hbI)
    have hi : (a : ℤ) ≤ b * ((- (-(a : ℤ) / (b : ℤ))).toNat : ℤ) := by
      rw [hcast]
      nlinarith
    have hn : a ≤ b * (- (-(a : ℤ) / (b : ℤ))).toNat := by exact_mod_cast hi
    have hh := (pairCeilDiv_le_iff a b _ hb).2 hn
    have hhI : (pairCeilDiv a b : ℤ) ≤
        ((- (-(a : ℤ) / (b : ℤ))).toNat : ℤ) := by exact_mod_cast hh
    rwa [hcast] at hhI
  · have hn := (pairCeilDiv_le_iff a b (pairCeilDiv a b) hb).1 le_rfl
    have hi : (a : ℤ) ≤ b * (pairCeilDiv a b : ℤ) := by exact_mod_cast hn
    have he : -(pairCeilDiv a b : ℤ) ≤ -(a : ℤ) / (b : ℤ) := by
      apply (Int.le_ediv_iff_mul_le hbI).2
      nlinarith
    omega

def pairCeilSqrt (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  if s * s < n then s + 1 else s

theorem pairCeilSqrt_le_iff (n k : ℕ) :
    pairCeilSqrt n ≤ k ↔ n ≤ k * k := by
  unfold pairCeilSqrt
  dsimp only
  split_ifs with h
  · constructor
    · intro hk
      exact (Nat.lt_succ_sqrt n).le.trans (Nat.mul_self_le_mul_self hk)
    · intro hk
      have hs : Nat.sqrt n < k := by
        by_contra hn
        have hle : k ≤ Nat.sqrt n := by omega
        have hs := Nat.mul_self_le_mul_self hle
        omega
      omega
  · have he : n = Nat.sqrt n * Nat.sqrt n :=
      le_antisymm (Nat.le_of_not_gt h) (Nat.sqrt_le n)
    constructor
    · intro hk
      rw [he]
      exact Nat.mul_self_le_mul_self hk
    · intro hk
      rw [he] at hk
      exact Nat.mul_self_le_mul_self_iff.mp hk

def pairSqrtUpper (a b scale : ℕ) : ℕ :=
  pairCeilSqrt (pairCeilDiv (a * scale ^ 2) b)

theorem pairSqrtUpper_le_iff (a b scale k : ℕ) (hb : 0 < b) :
    pairSqrtUpper a b scale ≤ k ↔ a * scale ^ 2 ≤ b * k ^ 2 := by
  rw [pairSqrtUpper,pairCeilSqrt_le_iff,pairCeilDiv_le_iff _ _ _ hb]
  simp only [pow_two]

theorem pairSqrtUpper_square (a b scale : ℕ) (hb : 0 < b) :
    a * scale ^ 2 ≤ b * (pairSqrtUpper a b scale) ^ 2 :=
  (pairSqrtUpper_le_iff a b scale _ hb).1 le_rfl

theorem pairSqrtUpper_square_real (a b scale : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    (a : ℝ) / b ≤ ((pairSqrtUpper a b scale : ℝ) / scale) ^ 2 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  have hi : (a : ℝ) * (scale : ℝ) ^ 2 ≤ (b : ℝ) * (pairSqrtUpper a b scale : ℝ) ^ 2 := by
    exact_mod_cast pairSqrtUpper_square a b scale hb
  rw [div_pow]
  apply (div_le_div_iff₀ hbR (sq_pos_of_pos hsR)).2
  nlinarith


/-- Exact executable spelling after the Python negative integer division. -/
theorem pairSqrtUpper_eq_python (a b scale : ℕ) (hb : 0 < b) :
    pairSqrtUpper a b scale =
      let target := (- (-((a * scale * scale : ℕ) : ℤ) / (b : ℤ))).toNat
      let s := Nat.sqrt target
      if s * s < target then s + 1 else s := by
  have hc := pairCeilDiv_int (a * scale ^ 2) b hb
  have ht : (- (-((a * scale * scale : ℕ) : ℤ) / (b : ℤ))).toNat =
      pairCeilDiv (a * scale ^ 2) b := by
    rw [show a * scale * scale = a * scale ^ 2 by ring]
    rw [← hc]
    simp
  simp only [ht,pairSqrtUpper,pairCeilSqrt]

/-- The previous natural grid point fails whenever the result is positive. -/
theorem pairSqrtUpper_minimal (a b scale k : ℕ) (hb : 0 < b)
    (hk : k < pairSqrtUpper a b scale) :
    b * k ^ 2 < a * scale ^ 2 := by
  exact lt_of_not_ge (fun h => (not_le_of_gt hk) ((pairSqrtUpper_le_iff a b scale k hb).2 h))

theorem pairSqrtUpper_zero (b scale : ℕ) : pairSqrtUpper 0 b scale = 0 := by
  simp [pairSqrtUpper,pairCeilDiv,pairCeilSqrt]

theorem pairSqrtUpper_pos (a b scale : ℕ) (ha : 0 < a)
    (hb : 0 < b) (hs : 0 < scale) : 0 < pairSqrtUpper a b scale := by
  have h := pairSqrtUpper_square a b scale hb
  have hscaled : 0 < a * scale ^ 2 := mul_pos ha (pow_pos hs _)
  by_contra hn
  have hz : pairSqrtUpper a b scale = 0 := by omega
  simp only [hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  omega

theorem pairSqrtUpper_predecessor (a b scale : ℕ) (ha : 0 < a)
    (hb : 0 < b) (hs : 0 < scale) :
    b * (pairSqrtUpper a b scale - 1) ^ 2 < a * scale ^ 2 :=
  pairSqrtUpper_minimal a b scale _ hb (by
    have := pairSqrtUpper_pos a b scale ha hb hs
    omega)

theorem pairSqrtUpper_exact (a b scale k : ℕ) (hb : 0 < b)
    (h : a * scale ^ 2 = b * k ^ 2) :
    pairSqrtUpper a b scale = k := by
  apply le_antisymm
  · exact (pairSqrtUpper_le_iff a b scale k hb).2 h.le
  · by_contra hn
    have hk : pairSqrtUpper a b scale < k := by omega
    have hsq : (pairSqrtUpper a b scale) ^ 2 < k ^ 2 := by
      simpa only [pow_two] using Nat.mul_self_lt_mul_self hk
    have hm := Nat.mul_lt_mul_of_pos_left hsq hb
    have hi := pairSqrtUpper_square a b scale hb
    omega

theorem pairSqrtUpper_mono_numerator (a c b scale : ℕ) (hb : 0 < b) (h : a ≤ c) :
    pairSqrtUpper a b scale ≤ pairSqrtUpper c b scale := by
  apply (pairSqrtUpper_le_iff _ _ _ _ hb).2
  exact (Nat.mul_le_mul_right _ h).trans (pairSqrtUpper_square c b scale hb)

theorem pairSqrtUpper_antitone_denominator (a b d scale : ℕ) (hb : 0 < b)
    (h : b ≤ d) : pairSqrtUpper a d scale ≤ pairSqrtUpper a b scale := by
  apply (pairSqrtUpper_le_iff _ _ _ _ (hb.trans_le h)).2
  exact (pairSqrtUpper_square a b scale hb).trans (Nat.mul_le_mul_right _ h)

/-- Every nonnegative square-root grid is characterized by the same integer inequality. -/
theorem pairSqrtUpper_le_iff_real (a b scale k : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    pairSqrtUpper a b scale ≤ k ↔ (a : ℝ) / b ≤ ((k : ℝ) / scale) ^ 2 := by
  rw [pairSqrtUpper_le_iff _ _ _ _ hb,div_pow]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  rw [div_le_div_iff₀ hbR (sq_pos_of_pos hsR)]
  norm_cast
  rw [Nat.mul_comm (k ^ 2) b]

theorem pairSqrtUpper_sqrt_le (a b scale : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    Real.sqrt ((a : ℝ) / b) ≤ (pairSqrtUpper a b scale : ℝ) / scale := by
  exact Real.sqrt_le_iff.mpr ⟨by positivity,pairSqrtUpper_square_real a b scale hb hs⟩

/-- The signed input guard corresponds to sqrt_upper's explicit domain rejection. -/
def pairSqrtUpperChecked (a b scale : ℤ) : Option ℕ :=
  if 0 ≤ a ∧ 0 < b ∧ 0 < scale then
    some (pairSqrtUpper a.toNat b.toNat scale.toNat)
  else none

theorem pairSqrtUpperChecked_eq_some (a b scale : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    pairSqrtUpperChecked a b scale = some (pairSqrtUpper a b scale) := by
  simp [pairSqrtUpperChecked,hb,ne_of_gt hs]

theorem pairSqrtUpperChecked_eq_none (a b scale : ℤ) :
    pairSqrtUpperChecked a b scale = none ↔ a < 0 ∨ b ≤ 0 ∨ scale ≤ 0 := by
  simp [pairSqrtUpperChecked]
  omega

/-- A rational, executable version of the returned grid radius. -/
def pairRationalSqrtUpper (a b scale : ℕ) : ℚ :=
  (pairSqrtUpper a b scale : ℚ) / scale

theorem pairRationalSqrtUpper_cast (a b scale : ℕ) :
    (pairRationalSqrtUpper a b scale : ℝ) = (pairSqrtUpper a b scale : ℝ) / scale := by
  simp [pairRationalSqrtUpper]

theorem pairRationalSqrtUpper_nonneg (a b scale : ℕ) :
    0 ≤ pairRationalSqrtUpper a b scale := by
  unfold pairRationalSqrtUpper
  positivity

theorem pairRationalSqrtUpper_bound (a b scale : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    Real.sqrt ((a : ℝ) / b) ≤ (pairRationalSqrtUpper a b scale : ℝ) := by
  rw [pairRationalSqrtUpper_cast]
  exact pairSqrtUpper_sqrt_le a b scale hb hs

theorem pairRationalSqrtUpper_le_iff (a b scale k : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    pairRationalSqrtUpper a b scale ≤ (k : ℚ) / scale ↔
      (a : ℝ) / b ≤ ((k : ℝ) / scale) ^ 2 := by
  have hsQ : (0 : ℚ) < scale := by exact_mod_cast hs
  rw [pairRationalSqrtUpper,div_le_div_iff_of_pos_right hsQ]
  norm_cast
  exact pairSqrtUpper_le_iff_real a b scale k hb hs

/-- General cap/precision form; production uses 48 cap bits and scale 2^24. -/
def pairRadiusFromLogCap (cap n bits scale : ℕ) : ℚ :=
  pairRationalSqrtUpper (2 * cap) (2 ^ bits * n) scale

theorem pairRadiusFromLogCap_nonneg (cap n bits scale : ℕ) :
    0 ≤ pairRadiusFromLogCap cap n bits scale :=
  pairRationalSqrtUpper_nonneg _ _ _

theorem pairRadiusFromLogCap_sqrt_le (cap n bits scale : ℕ)
    (hn : 0 < n) (hs : 0 < scale) :
    Real.sqrt (2 * (cap : ℝ) / ((2 : ℝ) ^ bits * n)) ≤
      (pairRadiusFromLogCap cap n bits scale : ℝ) := by
  have hb : 0 < 2 ^ bits * n := mul_pos (pow_pos (by decide) _) hn
  simpa only [pairRadiusFromLogCap,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    pairRationalSqrtUpper_bound (2 * cap) (2 ^ bits * n) scale hb hs

theorem pairRadiusFromLogCap_dominates (cap n bits scale : ℕ) (x : ℝ)
    (hn : 0 < n) (hs : 0 < scale)
    (hcap : Real.log x ≤ (cap : ℝ) / (2 : ℝ) ^ bits) :
    Real.sqrt (2 * Real.log x / n) ≤ (pairRadiusFromLogCap cap n bits scale : ℝ) := by
  apply le_trans (Real.sqrt_le_sqrt ?_) (pairRadiusFromLogCap_sqrt_le cap n bits scale hn hs)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < (2 : ℝ) ^ bits := pow_pos (by norm_num) _
  apply (div_le_iff₀ hnR).2
  have hc : Real.log x * (2 : ℝ) ^ bits ≤ cap := (le_div_iff₀ hp).1 hcap
  have he : 2 * (cap : ℝ) / ((2 : ℝ) ^ bits * n) * n =
      2 * (cap : ℝ) / (2 : ℝ) ^ bits := by field_simp
  rw [he]
  apply (le_div_iff₀ hp).2
  nlinarith

theorem pairRadiusFromLogCap_antitone_samples (cap n m bits scale : ℕ)
    (hn : 0 < n) (hnm : n ≤ m) :
    pairRadiusFromLogCap cap m bits scale ≤ pairRadiusFromLogCap cap n bits scale := by
  unfold pairRadiusFromLogCap pairRationalSqrtUpper
  apply div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast pairSqrtUpper_antitone_denominator (2 * cap) (2 ^ bits * n)
    (2 ^ bits * m) scale (mul_pos (pow_pos (by decide) _) hn) (Nat.mul_le_mul_left _ hnm)


/-- The production radius: a 48-bit logarithm cap and a 24-bit square-root grid. -/
def pairRationalRadius (n : ℕ) (arg : ℚ) : ℚ :=
  pairRadiusFromLogCap (pairLogUpperNumerator arg 48).toNat n 48 (2 ^ 24)

theorem pairRationalRadius_nonneg (n : ℕ) (arg : ℚ) :
    0 ≤ pairRationalRadius n arg := pairRadiusFromLogCap_nonneg _ _ _ _

/-- The analytic-radius hypothesis is discharged by the actual rational algorithm. -/
theorem pairRationalRadius_dominates (n : ℕ) (arg : ℚ)
    (hn : 0 < n) (harg : 1 ≤ arg) :
    Real.sqrt (2 * Real.log (arg : ℝ) / n) ≤ (pairRationalRadius n arg : ℝ) := by
  apply pairRadiusFromLogCap_dominates _ n 48 (2 ^ 24) (arg : ℝ) hn (by norm_num)
  have hc : (((pairLogUpperNumerator arg 48).toNat : ℕ) : ℝ) =
      (pairLogUpperNumerator arg 48 : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (pairLogUpperNumerator_nonneg arg harg 48)
  rw [hc]
  exact pairLogUpperNumerator_bound arg harg 48

theorem pairRationalRadius_hoeffding (n : ℕ) (arg : ℚ)
    (hn : 0 < n) (harg : 1 ≤ arg) :
    2 * Real.exp (-(n : ℝ) * (pairRationalRadius n arg : ℝ) ^ 2 / 2) ≤
      2 / (arg : ℝ) :=
  pairHoeffdingRadius_bound n hn (arg : ℝ) (pairRationalRadius n arg : ℝ)
    (by exact_mod_cast harg) (pairRationalRadius_dominates n arg hn harg)

theorem pairRationalRadius_one (n : ℕ) : pairRationalRadius n 1 = 0 := by
  simp [pairRationalRadius,pairLogUpperNumerator_one,pairRadiusFromLogCap,
    pairRationalSqrtUpper,pairSqrtUpper_zero]

theorem pairRationalRadius_antitone_samples (n m : ℕ) (arg : ℚ)
    (hn : 0 < n) (hnm : n ≤ m) :
    pairRationalRadius m arg ≤ pairRationalRadius n arg :=
  pairRadiusFromLogCap_antitone_samples _ n m 48 (2 ^ 24) hn hnm

/-- The public radius domain check; an invalid input is not assigned a certified zero radius. -/
def pairRationalRadiusChecked (n : ℤ) (arg : ℚ) : Option ℚ :=
  if 0 < n ∧ 1 ≤ arg then some (pairRationalRadius n.toNat arg) else none

theorem pairRationalRadiusChecked_eq_some (n : ℕ) (arg : ℚ)
    (hn : 0 < n) (harg : 1 ≤ arg) :
    pairRationalRadiusChecked n arg = some (pairRationalRadius n arg) := by
  simp [pairRationalRadiusChecked,hn,harg]

theorem pairRationalRadiusChecked_eq_none (n : ℤ) (arg : ℚ) :
    pairRationalRadiusChecked n arg = none ↔ n ≤ 0 ∨ arg < 1 := by
  simp [pairRationalRadiusChecked,imp_iff_not_or]

end Qatlib.QuantumParameterGeneration
