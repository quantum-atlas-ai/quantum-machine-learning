module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.BigOperators

/-!
# Two-copy expectation from a common measurement

This is the trace step in Eqs. (E8)–(E10) of arXiv:2101.02464v2 and
Eqs. (D4)–(D6) of arXiv:2112.00778v1. The signed resolution is a matrix
identity to be checked for the chosen measurement and observable. The
observable and input matrix need not be product matrices across qubits.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open scoped BigOperators Kronecker

noncomputable section
@[expose] public section

variable {I O : Type*} [Fintype I] [Fintype O]

/-- A measurement effect's Born weight on the two-copy input. -/
def twoCopyWeight (ρ : Matrix I I ℂ) (effect : Matrix (I × I) (I × I) ℂ) : ℂ :=
  Matrix.trace (effect * (ρ ⊗ₖ ρ))

/-- Weighting the common measurement by its spectral signs gives the square of the one-copy
expectation. The hypothesis expresses the signed resolution of the measured observable. -/
theorem twoCopyWeight_signed_sum (ρ A : Matrix I I ℂ)
    (effect : O → Matrix (I × I) (I × I) ℂ) (sign : O → ℝ)
    (resolution : (∑ o, (sign o : ℂ) • effect o) = A ⊗ₖ A) :
    (∑ o, (sign o : ℂ) * twoCopyWeight ρ (effect o)) = Matrix.trace (A * ρ) ^ 2 := by
  calc
    (∑ o, (sign o : ℂ) * twoCopyWeight ρ (effect o)) =
        ∑ o, Matrix.trace (((sign o : ℂ) • effect o) * (ρ ⊗ₖ ρ)) := by
      refine Finset.sum_congr rfl (fun o _ => ?_)
      rw [twoCopyWeight, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = Matrix.trace ((∑ o, (sign o : ℂ) • effect o) * (ρ ⊗ₖ ρ)) := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    _ = Matrix.trace (A * ρ) ^ 2 := by
      rw [resolution, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, pow_two]

/-- For a real one-copy expectation, the mean real-valued score is its squared magnitude. -/
theorem twoCopyWeight_real_signed_sum (ρ A : Matrix I I ℂ)
    (effect : O → Matrix (I × I) (I × I) ℂ) (sign : O → ℝ)
    (resolution : (∑ o, (sign o : ℂ) • effect o) = A ⊗ₖ A)
    (hreal : (Matrix.trace (A * ρ)).im = 0) :
    (∑ o, sign o * (twoCopyWeight ρ (effect o)).re) =
      |(Matrix.trace (A * ρ)).re| ^ 2 := by
  have h := congrArg Complex.re (twoCopyWeight_signed_sum ρ A effect sign resolution)
  rw [pow_two, Complex.mul_re, hreal, mul_zero, sub_zero, ← pow_two, ← sq_abs] at h
  simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] using h

end
end
end QuantumMachineLearning.Papers.InformationBounds21
