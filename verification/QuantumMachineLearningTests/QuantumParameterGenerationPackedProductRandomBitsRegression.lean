import QuantumMachineLearning.QuantumParameterGeneration.PackedProductRandomBits

/-! Independent type-level consumers of the finite dyadic counting claims. -/

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

example {count a K b : ℕ} (ha : Odd a) (h : count * 2 ^ K = a * 2 ^ b) : K ≤ b :=
  packedProduct_dyadic_exponent_le_of_odd_count ha h

-- Re-state the cardinality directly rather than assuming the wrapper is correct.
example {α : Type*} [DecidableEq α] {b K a : ℕ}
    (f : Fin (2 ^ b) → α) (x : α) (ha : Odd a)
    (h : (Finset.univ.filter (fun i : Fin (2 ^ b) => f i = x)).card * 2 ^ K =
      a * 2 ^ b) : K ≤ b :=
  packedProduct_bitImage_budget_ge_of_odd_atom f x ha h

example {α : Type*} [DecidableEq α] {b K L a : ℕ}
    (f : Fin (2 ^ b) → α) (batch : α) (ha : Odd a)
    (h : (Finset.univ.filter (fun i : Fin (2 ^ b) => f i = batch)).card *
      (2 ^ K) ^ L = a ^ L * 2 ^ b) : L * K ≤ b :=
  packedProduct_bitImage_budget_ge_of_odd_atom_power f batch ha h

-- A concrete complete-record atom for m=1, theta=1/4 has mass 5/128.
example {b : ℕ} (f : Fin (2 ^ b) → Bool)
    (h : (Finset.univ.filter (fun i : Fin (2 ^ b) => f i = true)).card * 128 =
      5 * 2 ^ b) : 7 ≤ b := by
  apply packedProduct_bitImage_budget_ge_of_odd_atom (K := 7) (numerator := 5) f true
  · exact ⟨2, by decide⟩
  · simpa only [packedProduct_bitImageAtomCount, show (2 : ℕ) ^ 7 = 128 by decide] using h

-- At zero bits the bound excludes even a single half-probability atom.
example (f : Fin (2 ^ 0) → Bool)
    (h : (Finset.univ.filter (fun i : Fin (2 ^ 0) => f i = false)).card * 2 ^ 1 =
      1 * 2 ^ 0) : False := by
  have hle : (1 : ℕ) ≤ 0 :=
    packedProduct_bitImage_budget_ge_of_odd_atom (K := 1) (numerator := 1)
      f false ⟨0, by decide⟩ h
  omega

#print axioms packedProduct_dyadic_exponent_le_of_odd_count
#print axioms packedProduct_bitImage_budget_ge_of_odd_atom
#print axioms packedProduct_bitImage_budget_ge_of_odd_atom_power

end Qatlib.QuantumParameterGeneration
