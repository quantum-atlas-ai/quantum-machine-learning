import QuantumMachineLearning.QuantumBoltzmannTraining.PositivePhaseFamily

/-! Strict consumer for the scalar / finite-dimensional core of Proposition 21 and the scalar
kernel bound of Theorem 20(a) of the research draft. Each `example` restates
the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.PositivePhaseFamilyRegression

open Real
open QuantumMachineLearning.QuantumBoltzmannTraining.PositivePhaseFamily

example (w : ℝ) : ptrH (outer (psi0 w) (psi1 w)) 0 0 = -(√(1 - w) * √w) :=
  ptrH_outer_psi0_psi1_00 w

example (w : ℝ) : ptrH (outer (psi0 w) (psi1 w)) 1 1 = √w * √(1 - w) :=
  ptrH_outer_psi0_psi1_11 w

example (w : ℝ) : ptrH (outer (psi0 w) (psi1 w)) 0 1 = 0 := ptrH_outer_psi0_psi1_01 w

example (w : ℝ) : ptrH (outer (psi0 w) (psi1 w)) 1 0 = 0 := ptrH_outer_psi0_psi1_10 w

example (w p : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ptrH (sigmaUnnorm w p) 0 0 = 1 - w + p * (1 + w) := sigmaV_unnorm_00 hw0 hw1 p

example (w p : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ptrH (sigmaUnnorm w p) 1 1 = w + p * (2 - w) := sigmaV_unnorm_11 hw0 hw1 p

example (w p : ℝ) : ptrH (sigmaUnnorm w p) 0 1 = 0 := sigmaV_unnorm_01 w p

example (w p : ℝ) : ptrH (sigmaUnnorm w p) 1 0 = 0 := sigmaV_unnorm_10 w p

example (Λ : ℝ) (hΛ : Λ ≠ 0) :
    ∫ u in (0 : ℝ)..1, exp (-Λ * (1 - u)) = (1 - exp (-Λ)) / Λ := duhamel_integral hΛ

example (w : ℝ) (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) :
    w + w ^ 2 * (2 - w) ≤ 1 - w + w ^ 2 * (1 + w) := sigmaV_small_le_large hw0 hw

example (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    1 / (2 * w) ≤ famKappa w ∧ famKappa w ≤ 1 / w := famKappa_bounds hw0 hw

example (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 8) :
    1 / (2 * √w * (-log w)) ≤ famNorm w := famNorm_ge hw0 hw

example (w : ℝ) (hw0 : 0 < w) (hw : w ≤ 1 / 8) :
    √(famKappa w) / (2 * log (2 * famKappa w)) ≤ famNorm w := famNorm_lower hw0 hw

example (w : ℝ) : famNorm w
    = 2 * (1 - w ^ 2) * (√w * √(1 - w)) / ((-2 * log w) * (w + w ^ 2 * (2 - w))) := rfl

example (w : ℝ) : famKappa w = (1 + 3 * w ^ 2) / (w + w ^ 2 * (2 - w)) := rfl

example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : √(a * b) * |log a - log b| ≤ |a - b| :=
  sqrt_mul_abs_log_sub_le ha hb

end QuantumMachineLearningTests.QuantumBoltzmannTraining.PositivePhaseFamilyRegression
