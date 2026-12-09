module

public import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalPauliLearning

/-!
# Conditional Pauli readout on a last fresh copy

If a complete fresh copy is still available when the Pauli label is revealed,
measure that copy with effects `E` and `1 - E`. On the positive alternative
the plus outcome is certain. The maximally mixed input gives both outcomes
with equal probability.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped ComplexOrder

noncomputable section
@[expose] public section

/-- The revealed-label effect on the conditionally available fresh copy. -/
def pauliLastCopyRevealEffect {n : ℕ} (a : NonidentityPauli n) :
    Matrix (Reg n) (Reg n) ℂ :=
  (1 / 2 : ℂ) • (1 + pauliWord a.val)

/-- The revealed-label effect is positive semidefinite. -/
theorem pauliLastCopyRevealEffect_pos {n : ℕ} (a : NonidentityPauli n) :
    (pauliLastCopyRevealEffect a).PosSemidef := by
  have h := (pauli_one_add_pos a.val).smul
    (Complex.zero_le_real.mpr (show 0 ≤ (1 / 2 : ℝ) by norm_num))
  simpa only [pauliLastCopyRevealEffect, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using h

/-- The complementary outcome is also a positive semidefinite effect. -/
theorem pauliLastCopyRevealEffect_complement_pos {n : ℕ} (a : NonidentityPauli n) :
    (1 - pauliLastCopyRevealEffect a).PosSemidef := by
  have h := (pauli_one_sub_pos a.val).smul
    (Complex.zero_le_real.mpr (show 0 ≤ (1 / 2 : ℝ) by norm_num))
  convert h using 1
  ext i j
  simp only [pauliLastCopyRevealEffect, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  split_ifs <;> ring

/-- The real Born rule for the revealed-label effect expands in the Pauli
expectation and the state trace. -/
private theorem pauliLastCopyReveal_born_re {n : ℕ} (a : NonidentityPauli n)
    (ρ : Matrix (Reg n) (Reg n) ℂ) :
    (trace (pauliLastCopyRevealEffect a * ρ)).re =
      (1 / 2 : ℝ) * (ρ.trace.re + (trace (pauliWord a.val * ρ)).re) := by
  have hscale : (1 / 2 : ℂ) = (↑(1 / 2 : ℝ) : ℂ) := by norm_num
  unfold pauliLastCopyRevealEffect
  rw [hscale]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, trace_smul, trace_add,
    smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re]

/-- The plus outcome has real Born probability `1 / 2` on the null state. -/
theorem pauliLastCopyRevealEffect_null_probability {n : ℕ} (a : NonidentityPauli n) :
    (trace (pauliLastCopyRevealEffect a * pauliNullState n)).re = 1 / 2 := by
  have htrace : (pauliNullState n).trace.re = 1 := by
    rw [pauliNullState_trace, Complex.one_re]
  rw [pauliLastCopyReveal_born_re, htrace, pauliNull_expectation]
  norm_num

/-- The plus outcome has real Born probability `1` on the positive signed
alternative state. -/
theorem pauliLastCopyRevealEffect_plus_probability {n : ℕ} (a : NonidentityPauli n) :
    (trace (pauliLastCopyRevealEffect a * pauliAlternativeState a 1)).re = 1 := by
  have htrace : (pauliAlternativeState a (1 : ℝ)).trace.re = 1 := by
    rw [pauliAlternativeState_trace, Complex.one_re]
  rw [pauliLastCopyReveal_born_re, htrace, pauliAlternative_expectation]
  norm_num

/-- With equal priors, guessing the alternative exactly on the plus outcome
has success probability `3 / 4`. -/
theorem pauliLastCopyReveal_equal_prior_success {n : ℕ} (a : NonidentityPauli n) :
    (1 - (trace (pauliLastCopyRevealEffect a * pauliNullState n)).re +
      (trace (pauliLastCopyRevealEffect a * pauliAlternativeState a 1)).re) / 2 = 3 / 4 := by
  rw [pauliLastCopyRevealEffect_null_probability, pauliLastCopyRevealEffect_plus_probability]
  norm_num

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
