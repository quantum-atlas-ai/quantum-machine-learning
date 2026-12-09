module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.GroupModel

/-!

# Liu's one-based half-exponent convention

Liu--Arunachalam--Temme use exponents `s ∈ {1, ..., M}` and the bit
`s ≤ M/2`.  The aligned-disclosure construction uses `r ∈ {0, ..., M-1}` and
`M/2 ≤ r`.  Multiplying a Liu ciphertext by `g⁻¹` shifts `s = r+1` to `r`;
the two half-exponent bits are therefore complementary.  This file proves
only that representation bridge, not the Blum--Micali reduction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning.PrimeGroup

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration

noncomputable section
@[expose] public section

/-- Liu's one-based exponent representative corresponding to a canonical zero-based exponent. -/
def liuExponent (G : PrimeGroup) (r : Fin G.modulus) : ℕ := r.val + 1

/-- The one-based representative lies in `{1, ..., M}`. -/
theorem liuExponent_bounds (G : PrimeGroup) (r : Fin G.modulus) :
    1 ≤ liuExponent G r ∧ liuExponent G r ≤ G.modulus := by
  exact ⟨Nat.succ_le_succ (Nat.zero_le _), r.isLt⟩

/-- Raising the generator to the one-based representative shifts the canonical ciphertext by `g`. -/
theorem ciphertext_mul_generator (G : PrimeGroup) (r : Fin G.modulus) :
    G.ciphertext r * G.g = G.g ^ liuExponent G r := by
  simp [ciphertext, liuExponent, pow_succ]

/-- Multiplication by `g⁻¹` recovers the zero-based ciphertext from Liu's representative. -/
theorem liuCiphertext_shift (G : PrimeGroup) (r : Fin G.modulus) :
    G.g ^ liuExponent G r * G.g⁻¹ = G.ciphertext r := by
  rw [← ciphertext_mul_generator]
  simp [mul_assoc]

/-- Liu's hard bit is true exactly in the lower one-based half-exponent interval. -/
def liuHalfBit (G : PrimeGroup) (r : Fin G.modulus) : Bool :=
  decide (liuExponent G r ≤ G.modulus / 2)

/-- Liu's lower-half bit is the complement of the construction's upper-half bit. -/
theorem liuHalfBit_eq_not_hiddenBit (G : PrimeGroup) (r : Fin G.modulus) :
    liuHalfBit G r = !G.hiddenBit r := by
  by_cases h : G.modulus / 2 ≤ r.val
  · have hs : ¬ r.val + 1 ≤ G.modulus / 2 := by omega
    simp [liuHalfBit, liuExponent, hiddenBit, h, hs]
  · have hs : r.val + 1 ≤ G.modulus / 2 := by omega
    simp [liuHalfBit, liuExponent, hiddenBit, h, hs]

/-- After the explicit `g⁻¹` shift, Liu's source bit is the complemented ciphertext hard bit. -/
theorem liuHalfBit_eq_not_ciphertextHiddenBit_shift (G : PrimeGroup) (r : Fin G.modulus) :
    liuHalfBit G r = !G.ciphertextHiddenBit (G.g ^ liuExponent G r * G.g⁻¹) := by
  rw [liuCiphertext_shift, liuHalfBit_eq_not_hiddenBit, ciphertextHiddenBit_ciphertext]

end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning.PrimeGroup
