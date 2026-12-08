import QuantumMachineLearning.QuantumBoltzmannTraining.HiddenUnitSlice

/-! Strict consumer for the symmetric-slice algebra of the mixed-phase hidden-unit
counterexample (the research draft, Proposition 8). Each `example` restates
the literal type independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.HiddenUnitSliceRegression

open QuantumMachineLearning.QuantumBoltzmannTraining

example (x : ℝ) : Real.tanh (2 * x) = 2 * Real.tanh x / (1 + Real.tanh x ^ 2) :=
  tanh_two_mul_eq x

example (ρ ψ : ℝ) (hψ : 0 < ψ) :
    (1 + ρ) / 2 * Real.tanh (2 * ψ) - Real.tanh ψ = 0 ↔ Real.tanh ψ ^ 2 = ρ :=
  sliceGradient_eq_zero_iff ρ hψ

example (ρ c w : ℝ) (hw : 0 < w) (hcw : 0 < c * w)
    (hmix : (1 + ρ) / 2 * Real.tanh (2 * w) = Real.tanh (c * w))
    (hstat : (1 + ρ) / 2 * Real.tanh (2 * (c * w)) - Real.tanh (c * w) = 0) : c = 1 :=
  mixed_fixed_point_stationary_imp ρ c w hw hcw hmix hstat

/-- Concrete instance: with `ρ = 3/5`, a mixed fixed point at temperature factor `c = 6/5`
cannot be stationary for the realised likelihood. -/
example (w : ℝ) (hw : 0 < w)
    (hmix : (1 + 3 / 5 : ℝ) / 2 * Real.tanh (2 * w) = Real.tanh (6 / 5 * w)) :
    sliceGradient (3 / 5) (6 / 5 * w) ≠ 0 := by
  intro h
  have := mixed_fixed_point_stationary_imp (3 / 5) (6 / 5) w hw (by positivity) hmix h
  norm_num at this

end QuantumMachineLearningTests.QuantumBoltzmannTraining.HiddenUnitSliceRegression
