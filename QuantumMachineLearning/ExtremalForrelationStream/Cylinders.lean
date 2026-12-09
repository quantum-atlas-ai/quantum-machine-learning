module

public import QuantumMachineLearning.ExtremalForrelationStream.Correlation
import all QuantumMachineLearning.ExtremalForrelationStream.Correlation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section
open scoped BigOperators

def gate {m : ℕ} (k : Key m) (b : Bool) (s : Seed m) : ℚ :=
  if value s k = b then 1 else 0

/-- The half-sum of the signed match and one is the match indicator. -/
theorem gate_sign {m : ℕ} (k : Key m) (b : Bool) (s : Seed m) :
    gate k b s = (1 + signQ b * signQ (value s k)) / 2 := by
  unfold gate
  generalize value s k = v
  cases b <;> cases v <;> norm_num [signQ]

def gated {m : ℕ} (conditions : List (Key m × Bool)) (f : Seed m → ℚ) : Seed m → ℚ :=
  fun s => (conditions.map fun kb => gate kb.1 kb.2 s).prod * f s

/-- An empty list of conditions leaves the integrand unchanged. -/
@[simp] theorem gated_nil {m : ℕ} (f : Seed m → ℚ) : gated [] f = f := by
  funext s
  simp [gated]

def leafCorr {m : ℕ} (conditions : List (Key m × Bool)) (l : List (Key m)) : ℚ :=
  total (gated conditions (fun s => signQ s.sign * signQ (parity (value s) l)))

/-- Adding a condition expands the leaf correlation into two parity sums. -/
theorem leaf_expand {m : ℕ} (k : Key m) (b : Bool)
    (conditions : List (Key m × Bool)) (l : List (Key m)) :
    leafCorr ((k,b) :: conditions) l =
      (leafCorr conditions l + signQ b * leafCorr conditions (k :: l)) / 2 := by
  unfold leafCorr total
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  simp only [gated, List.map_cons, List.prod_cons, parity, List.foldr_cons, signQ_xor,
    gate_sign k b s]
  ring

/-- Swapping two conditions leaves the leaf correlation unchanged. -/
theorem leaf_swap {m : ℕ} (k j : Key m) (b c : Bool) (L : List (Key m × Bool))
    (l : List (Key m)) :
    leafCorr ((k,b) :: (j,c) :: L) l = leafCorr ((j,c) :: (k,b) :: L) l := by
  unfold leafCorr total
  apply Finset.sum_congr rfl
  intro s _
  simp only [gated, List.map_cons, List.prod_cons]
  ring

/-- With no conditions, the leaf correlation is the unrestricted correlation. -/
@[simp] theorem leafCorr_nil {m : ℕ} (l : List (Key m)) : leafCorr [] l = corr l := by
  simp [leafCorr, gated, corr, total]

/-- A nonempty list of conditions bounds the absolute leaf correlation by `1 / (2 * 2^m)` times the seed count. -/
theorem leafCorr_nonempty {m : ℕ} (k : Key m) (b : Bool)
    (conditions : List (Key m × Bool)) (l : List (Key m)) :
    |leafCorr ((k,b) :: conditions) l| ≤ (Fintype.card (Seed m) : ℚ) / (2 * (2 : ℚ)^m) := by
  induction conditions generalizing l with
  | nil =>
    rw [leaf_expand, leafCorr_nil, leafCorr_nil]
    by_cases h : parity Prod.fst l = false
    · rw [corr_zero_even_second l h, zero_add, abs_div, abs_mul, abs_signQ, one_mul,
        abs_of_pos (by norm_num : (0 : ℚ) < 2)]
      linarith [corr_abs_le (k :: l), show (Fintype.card (Seed m) : ℚ) /
        (2 * (2 : ℚ)^m) = (Fintype.card (Seed m) : ℚ) / (2 : ℚ)^m / 2 by ring]
    · have ht : parity Prod.fst (k :: l) = false ∨ k.1 = false := by
        cases hk : k.1 <;> simp_all [parity]
      rcases ht with ht | ht
      · rw [corr_zero_even_second _ ht, mul_zero, add_zero, abs_div,
          abs_of_pos (by norm_num : (0 : ℚ) < 2)]
        linarith [corr_abs_le l, show (Fintype.card (Seed m) : ℚ) /
          (2 * (2 : ℚ)^m) = (Fintype.card (Seed m) : ℚ) / (2 : ℚ)^m / 2 by ring]
      · cases e : parity (fun _ => true) l
        · have e' : parity (fun _ => true) (k :: l) = true := by simp [parity] at e ⊢; simp [e]
          rw [corr_zero_odd_length _ e', mul_zero, add_zero, abs_div,
            abs_of_pos (by norm_num : (0 : ℚ) < 2)]
          linarith [corr_abs_le l, show (Fintype.card (Seed m) : ℚ) /
            (2 * (2 : ℚ)^m) = (Fintype.card (Seed m) : ℚ) / (2 : ℚ)^m / 2 by ring]
        · rw [corr_zero_odd_length _ e, zero_add, abs_div, abs_mul, abs_signQ, one_mul,
            abs_of_pos (by norm_num : (0 : ℚ) < 2)]
          linarith [corr_abs_le (k :: l), show (Fintype.card (Seed m) : ℚ) /
            (2 * (2 : ℚ)^m) = (Fintype.card (Seed m) : ℚ) / (2 : ℚ)^m / 2 by ring]
  | cons kc L ih =>
    rcases kc with ⟨j,c⟩
    rw [leaf_swap, leaf_expand, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    have ht := abs_add_le (leafCorr ((k,b) :: L) l)
      (signQ c * leafCorr ((k,b) :: L) (j :: l))
    rw [abs_mul, abs_signQ, one_mul] at ht
    linarith [ih l, ih (j :: l)]

end

end ExtremalForrelationStream
