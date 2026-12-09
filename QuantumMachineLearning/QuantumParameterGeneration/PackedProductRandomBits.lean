module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Ring

/-!
# A reduced dyadic atom forces a bounded fair-bit exponent

A deterministic map on the uniform finite index of size \(2^b\) assigns
an atom its fiber cardinality divided by \(2^b\). We state exact atom
probabilities by cross multiplication over natural numbers. This finite
counting result does not model the product sampler, a stopped bit stream,
entropy, or a physical random source.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

/-- An odd numerator cannot be represented with a smaller dyadic denominator. -/
theorem packedProduct_dyadic_exponent_le_of_odd_count
    {count numerator K b : ℕ} (hodd : Odd numerator)
    (hatom : count * 2 ^ K = numerator * 2 ^ b) : K ≤ b := by
  by_contra! hlt
  let d : ℕ := K - (b + 1)
  have hK : K = b + (d + 1) := by
    dsimp [d]
    omega
  have hfactor : (2 : ℕ) ^ K = (2 ^ d * 2) * 2 ^ b := by
    calc
      (2 : ℕ) ^ K = 2 ^ (b + (d + 1)) := congrArg (fun k : ℕ => (2 : ℕ) ^ k) hK
      _ = (2 ^ d * 2) * 2 ^ b := by rw [pow_add, pow_succ]; ring
  have hmul : (count * 2 ^ d * 2) * 2 ^ b = numerator * 2 ^ b := by
    calc
      (count * 2 ^ d * 2) * 2 ^ b = count * ((2 ^ d * 2) * 2 ^ b) := by ring
      _ = count * 2 ^ K := by rw [hfactor]
      _ = numerator * 2 ^ b := hatom
  have heven : count * 2 ^ d * 2 = numerator :=
    mul_right_cancel₀ (pow_ne_zero b (by decide : (2 : ℕ) ≠ 0)) hmul
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Fiber count for the deterministic image of a uniform fixed-width bit index. -/
def packedProduct_bitImageAtomCount {α : Type*} [DecidableEq α] {b : ℕ}
    (f : Fin (2 ^ b) → α) (x : α) : ℕ :=
  (Finset.univ.filter (fun i => f i = x)).card

/-- A single prescribed atom of reduced denominator \(2^K\) forces \(K\le b\). -/
theorem packedProduct_bitImage_budget_ge_of_odd_atom
    {α : Type*} [DecidableEq α] {b K numerator : ℕ}
    (f : Fin (2 ^ b) → α) (x : α) (hodd : Odd numerator)
    (hatom : packedProduct_bitImageAtomCount f x * 2 ^ K = numerator * 2 ^ b) :
    K ≤ b :=
  packedProduct_dyadic_exponent_le_of_odd_count hodd hatom

/-- Fixed-batch power specialization. The output type may encode an entire
batch. The hypothesis supplies the mass of one batch atom as the \(L\)-th
power of an odd-numerator dyadic atom; it does not assert or derive iidness
of an arbitrary output law. This statement also allows the empty batch. -/
theorem packedProduct_bitImage_budget_ge_of_odd_atom_power
    {α : Type*} [DecidableEq α] {b K L numerator : ℕ}
    (f : Fin (2 ^ b) → α) (x : α) (hodd : Odd numerator)
    (hatom : packedProduct_bitImageAtomCount f x * (2 ^ K) ^ L =
        numerator ^ L * 2 ^ b) : L * K ≤ b := by
  have hcount : packedProduct_bitImageAtomCount f x * 2 ^ (K * L) =
      numerator ^ L * 2 ^ b := by
    simpa only [pow_mul] using hatom
  calc
    L * K = K * L := Nat.mul_comm _ _
    _ ≤ b := packedProduct_bitImage_budget_ge_of_odd_atom f x (show Odd (numerator ^ L) from hodd.pow) hcount

end Qatlib.QuantumParameterGeneration
