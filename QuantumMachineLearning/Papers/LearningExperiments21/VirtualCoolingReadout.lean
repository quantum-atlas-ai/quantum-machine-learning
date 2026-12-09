module

public import QuantumMachineLearning.Papers.InformationBounds21.BellExperiment
public import Qatlib.Papers.StateHSP24.MainResults.SourceMultipartite
import Mathlib.Tactic.NoncommRing

/-!
# Two-copy virtual cooling readout

Appendix E of arXiv:2112.00778v1 measures the purity and the observable
weighted quadratic statistic on pairs of copies. The binary effects below
are the Hadamard-test effects of SWAP and of the product of SWAP with
the observable acting on one register.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.StateHSP24.MainResults
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators ComplexOrder Matrix

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The swapped observable on the two-copy basis. Choosing the identity
observable gives the ordinary purity measurement. -/
def coolingUnitary (A : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  swapOpGen I * TensorGate A 1

/-- The right-unitarity equation needed for the binary Hadamard test. -/
theorem coolingUnitary_conjTranspose_mul (A : Matrix I I ℂ) (hA : Aᴴ * A = 1) :
    (coolingUnitary A)ᴴ * coolingUnitary A = 1 := by
  rw [coolingUnitary, conjTranspose_mul, swapOpGen_conjTranspose,
    mul_assoc, ← mul_assoc (swapOpGen I), swapOpGen_mul_self, one_mul,
    tensorGate_conjTranspose, conjTranspose_one, tensorGate_mul, hA, one_mul,
    tensorGate_one]

/-- The two Hadamard-test effects, whose associated outcomes have scores ±1. -/
def coolingEffect (U : Matrix (I × I) (I × I) ℂ) (positive : Bool) :
    Matrix (I × I) (I × I) ℂ :=
  (1 / 4 : ℂ) •
    (if positive then (1 + U)ᴴ * (1 + U) else (1 - U)ᴴ * (1 - U))

theorem coolingEffect_pos (U : Matrix (I × I) (I × I) ℂ) (b : Bool) :
    (coolingEffect U b).PosSemidef := by
  cases b <;> apply PosSemidef.smul (posSemidef_conjTranspose_mul_self _) <;>
    norm_num [Complex.nonneg_iff]

private theorem coolingEffect_true (U : Matrix (I × I) (I × I) ℂ) (hU : Uᴴ * U = 1) :
    coolingEffect U true = (1 / 4 : ℂ) • (1 + 1 + (U + Uᴴ)) := by
  simp only [coolingEffect, ↓reduceIte, conjTranspose_add, conjTranspose_one,
    add_mul, mul_add, one_mul, mul_one, hU]
  abel

private theorem coolingEffect_false (U : Matrix (I × I) (I × I) ℂ) (hU : Uᴴ * U = 1) :
    coolingEffect U false = (1 / 4 : ℂ) • (1 + 1 - (U + Uᴴ)) := by
  simp only [coolingEffect, Bool.false_eq_true, ↓reduceIte, conjTranspose_sub,
    conjTranspose_one, sub_mul, mul_sub, one_mul, mul_one, hU]
  abel

theorem coolingEffect_sum (U : Matrix (I × I) (I × I) ℂ) (hU : Uᴴ * U = 1) :
    coolingEffect U false + coolingEffect U true = 1 := by
  rw [coolingEffect_false U hU, coolingEffect_true U hU]
  module

theorem coolingEffect_diff (U : Matrix (I × I) (I × I) ℂ) (hU : Uᴴ * U = 1) :
    coolingEffect U true - coolingEffect U false = (1 / 2 : ℂ) • (U + Uᴴ) := by
  rw [coolingEffect_false U hU, coolingEffect_true U hU]
  module

/-- The positive, normalized outcome law of the actual two-copy test. -/
def coolingLaw (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (U : Matrix (I × I) (I × I) ℂ) (hU : Uᴴ * U = 1) : FinDist Bool where
  prob b := (trace (coolingEffect U b * TensorGate ρ ρ)).re
  nonneg b := trace_mul_nonneg (coolingEffect_pos U b)
    (BornBridge.posSemidef_tensorGate hρ hρ)
  sum_one := by
    rw [Fintype.sum_bool, ← Complex.add_re, ← trace_add, ← add_mul,
      add_comm (coolingEffect U true), coolingEffect_sum U hU, one_mul]
    simp [TensorGate, trace_kronecker, htr]

/-- The signed Born mean of the Hadamard test is the real part of the
unitary expectation. -/
theorem coolingLaw_expect (ρ : Matrix I I ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (U : Matrix (I × I) (I × I) ℂ) (hU : Uᴴ * U = 1) :
    (coolingLaw ρ hρ htr U hU).expect (fun b => if b then 1 else -1) =
      (trace (U * TensorGate ρ ρ)).re := by
  let D := TensorGate ρ ρ
  have hD : Dᴴ = D := by
    change (TensorGate ρ ρ)ᴴ = TensorGate ρ ρ
    rw [tensorGate_conjTranspose, hρ.1.eq]
  have hreal : (trace (Uᴴ * D)).re = (trace (U * D)).re := by
    rw [trace_mul_comm Uᴴ D, show D * Uᴴ = (U * D)ᴴ by rw [conjTranspose_mul, hD],
      trace_conjTranspose]
    exact Complex.conj_re _
  have hdiff := coolingEffect_diff U hU
  change (∑ b : Bool, (trace (coolingEffect U b * D)).re * (if b then 1 else -1)) = _
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
  rw [← sub_eq_add_neg, ← Complex.sub_re, ← trace_sub, ← sub_mul, hdiff,
    Matrix.smul_mul, add_mul, trace_smul, trace_add, smul_eq_mul, Complex.mul_re,
    Complex.add_re, hreal]
  norm_num
  ring

/-- The measured trace is precisely the real quadratic statistic in Appendix E. -/
theorem coolingLaw_quadratic_mean (ρ A : Matrix I I ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (hA : Aᴴ * A = 1) :
    (coolingLaw ρ hρ htr (coolingUnitary A) (coolingUnitary_conjTranspose_mul A hA)).expect
      (fun b => if b then 1 else -1) = (trace (A * (ρ * ρ))).re := by
  rw [coolingLaw_expect, coolingUnitary, mul_assoc, tensorGate_mul, one_mul,
    trace_swapOpGen_tensorGate, mul_assoc]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
