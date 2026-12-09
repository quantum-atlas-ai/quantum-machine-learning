import QuantumMachineLearning.QuantumParameterGeneration.PairRationalRadius
import Mathlib.Tactic.NormNum.NatSqrt

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Qatlib.QuantumParameterGeneration

/-! Independent consumers: signed ceiling, minimum grid, three rounding branches,
nonbinary scales, rejected inputs and the complete no-extra-radius-premise bound. -/

example (a b : ℕ) (hb : 0 < b) :
    (pairCeilDiv a b : ℤ) = - (-(a : ℤ) / (b : ℤ)) :=
  pairCeilDiv_int a b hb

example (a b scale k : ℕ) (hb : 0 < b) :
    pairSqrtUpper a b scale ≤ k ↔ a * scale ^ 2 ≤ b * k ^ 2 :=
  pairSqrtUpper_le_iff a b scale k hb

example (a b scale : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : 0 < scale) :
    b * (pairSqrtUpper a b scale - 1) ^ 2 < a * scale ^ 2 ∧
      a * scale ^ 2 ≤ b * (pairSqrtUpper a b scale) ^ 2 :=
  ⟨pairSqrtUpper_predecessor a b scale ha hb hs,pairSqrtUpper_square a b scale hb⟩

example (a b scale : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    Real.sqrt ((a : ℝ) / b) ≤ (pairRationalSqrtUpper a b scale : ℝ) :=
  pairRationalSqrtUpper_bound a b scale hb hs

example (a b scale k : ℕ) (hb : 0 < b) (hs : 0 < scale) :
    pairRationalSqrtUpper a b scale ≤ (k : ℚ) / scale ↔
      (a : ℝ) / b ≤ ((k : ℝ) / scale) ^ 2 :=
  pairRationalSqrtUpper_le_iff a b scale k hb hs

-- Negative dividend division is essential for the ceiling, even with positive inputs.
example : pairCeilDiv 17 4 = 5 ∧ - ((-17 : ℤ) / 4) = 5 := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

-- If ceil(target) were replaced by floor(target), this result would incorrectly become 2.
example : pairSqrtUpper 17 4 1 = 3 ∧ (2 : ℚ) ^ 2 < (17 : ℚ) / 4 := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

-- The exact-square branch must not add one.
example : pairSqrtUpper 9 4 2 = 3 ∧ pairRationalSqrtUpper 9 4 2 = 3 / 2 := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

-- A non-square target really takes the increment branch.
example : pairSqrtUpper 2 1 1 = 2 ∧ (1 : ℕ) * 1 < 2 := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

-- These are non-power-of-two denominator/scale consumers.
example : pairSqrtUpper 2 7 3 = 2 ∧ pairRationalSqrtUpper 2 7 3 = 2 / 3 := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

example : pairSqrtUpper 1 9 3 = 1 ∧ pairRationalSqrtUpper 1 9 3 = 1 / 3 := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

example : pairSqrtUpper 0 7 3 = 0 ∧ pairRationalSqrtUpper 0 7 3 = 0 := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

example : pairSqrtUpperChecked (-1) 7 3 = none ∧
    pairSqrtUpperChecked 1 0 3 = none ∧
    pairSqrtUpperChecked 1 7 0 = none := by
  norm_num [pairSqrtUpper,pairCeilSqrt,pairCeilDiv,Nat.ceilDiv_eq_add_pred_div,
    pairRationalSqrtUpper,pairSqrtUpperChecked]

example (a b scale : ℤ) :
    pairSqrtUpperChecked a b scale = none ↔ a < 0 ∨ b ≤ 0 ∨ scale ≤ 0 :=
  pairSqrtUpperChecked_eq_none a b scale

example : pairSqrtUpperChecked 17 4 1 = some 3 := by
  norm_num [pairSqrtUpperChecked,Int.toNat,pairSqrtUpper,pairCeilSqrt,pairCeilDiv,
    Nat.ceilDiv_eq_add_pred_div]

-- In particular, the theorem does not assume a separately certified or supplied cap.
example (n : ℕ) (arg : ℚ) (hn : 0 < n) (harg : 1 ≤ arg) :
    Real.sqrt (2 * Real.log (arg : ℝ) / n) ≤ (pairRationalRadius n arg : ℝ) :=
  pairRationalRadius_dominates n arg hn harg

example (n : ℕ) (arg : ℚ) (hn : 0 < n) (harg : 1 ≤ arg) :
    2 * Real.exp (-(n : ℝ) * (pairRationalRadius n arg : ℝ) ^ 2 / 2) ≤ 2 / (arg : ℝ) :=
  pairRationalRadius_hoeffding n arg hn harg

-- Nonintegral log arguments and non-schedule positive sample sizes are included.
example :
    Real.sqrt (2 * Real.log (7 / 3 : ℝ) / 257) ≤
      (pairRationalRadius 257 (7 / 3) : ℝ) := by
  convert pairRationalRadius_dominates 257 (7 / 3) (by norm_num) (by norm_num) using 1
  norm_num

-- The actual pair-family argument 3600*b is a direct consumer for every positive b.
example (b n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    Real.sqrt (2 * Real.log (3600 * (b : ℝ)) / n) ≤
      (pairRationalRadius n (3600 * (b : ℚ)) : ℝ) := by
  have hbQ : (1 : ℚ) ≤ b := by exact_mod_cast hb
  convert pairRationalRadius_dominates n (3600 * (b : ℚ)) hn (by nlinarith) using 1
  norm_num

example (arg : ℚ) : pairRationalRadius 64 arg ≤ pairRationalRadius 32 arg :=
  pairRationalRadius_antitone_samples 32 64 arg (by decide) (by decide)

example (n : ℕ) : pairRationalRadius n 1 = 0 := pairRationalRadius_one n

example : pairRationalRadiusChecked 0 3600 = none ∧
    pairRationalRadiusChecked (-1) 3600 = none ∧
    pairRationalRadiusChecked 32 (1 / 2) = none := by
  constructor
  · simp [pairRationalRadiusChecked]
  · constructor <;> norm_num [pairRationalRadiusChecked]

example (n : ℕ) (hn : 0 < n) (arg : ℚ) (harg : 1 ≤ arg) :
    pairRationalRadiusChecked n arg = some (pairRationalRadius n arg) :=
  pairRationalRadiusChecked_eq_some n arg hn harg

-- The positive-N assumption is essential to the two-sided tail budget.
example : ¬ (2 * Real.exp (-(0 : ℝ) * (pairRationalRadius 0 2 : ℝ) ^ 2 / 2) ≤
    2 / (2 : ℝ)) := by norm_num

#print axioms pairCeilDiv_int
#print axioms pairSqrtUpper_eq_python
#print axioms pairSqrtUpper_le_iff
#print axioms pairSqrtUpper_predecessor
#print axioms pairSqrtUpper_le_iff_real
#print axioms pairSqrtUpperChecked_eq_none
#print axioms pairRationalRadius_dominates
#print axioms pairRationalRadius_hoeffding
#print axioms pairRationalRadius_antitone_samples

end Qatlib.QuantumParameterGeneration
