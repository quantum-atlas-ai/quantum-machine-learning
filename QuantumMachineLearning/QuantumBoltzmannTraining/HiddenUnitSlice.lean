module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!

# Symmetric-slice algebra for the mixed-phase hidden-unit counterexample

Research draft `closed-loop-calibration`,
Proposition 8. On the flip/exchange-symmetric slice of a 2-visible, 1-hidden ±1 RBM with
data correlation `ρ`, the realised log-likelihood gradient is
`G(ψ) = (1+ρ)/2 * tanh (2ψ) - tanh ψ`, and a mixed-loop fixed point with temperature factor
`c` satisfies `(1+ρ)/2 * tanh (2w) = tanh (c w)`.

Proved here (pure real-analysis facts about `tanh`; the reduction from the RBM expectations to
these scalar equations is in the research draft and is not formalized):

* `tanh_two_mul_eq` — `tanh (2x) = 2 tanh x / (1 + tanh x ^ 2)`.
* `sliceGradient_eq_zero_iff` — for `ψ > 0`, `G(ψ) = 0 ↔ tanh ψ ^ 2 = ρ`.
* `mixed_fixed_point_stationary_imp` — if `w > 0`, the mixed fixed-point equation holds, and the
  realised point `c * w` is stationary, then `c = 1`.

Not covered: existence/nonexistence of mixed roots, the Jacobian stability analysis, and the
RBM moment computations.
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

open Real

/-- Double-angle formula `tanh (2x) = 2 tanh x / (1 + tanh x ^ 2)`. -/
theorem tanh_two_mul_eq (x : ℝ) : tanh (2 * x) = 2 * tanh x / (1 + tanh x ^ 2) := by
  have hc := cosh_pos x
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_two_mul, cosh_two_mul]
  have h2 : 0 < cosh x ^ 2 + sinh x ^ 2 := by positivity
  field_simp

/-- `tanh` is positive on positive reals. -/
theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.mpr hx) (cosh_pos x)

/-- Realised slice gradient `(1+ρ)/2 * tanh (2ψ) - tanh ψ`. -/
noncomputable def sliceGradient (ρ ψ : ℝ) : ℝ := (1 + ρ) / 2 * tanh (2 * ψ) - tanh ψ

/-- Factorization `G(ψ) = tanh ψ * ((1+ρ)/(1 + tanh ψ ^ 2) - 1)`. -/
theorem sliceGradient_eq (ρ ψ : ℝ) :
    sliceGradient ρ ψ = tanh ψ * ((1 + ρ) / (1 + tanh ψ ^ 2) - 1) := by
  unfold sliceGradient
  rw [tanh_two_mul_eq]
  have h : 0 < 1 + tanh ψ ^ 2 := by positivity
  field_simp

/-- For `ψ > 0` the realised slice gradient vanishes iff `tanh ψ ^ 2 = ρ`. -/
theorem sliceGradient_eq_zero_iff (ρ : ℝ) {ψ : ℝ} (hψ : 0 < ψ) :
    sliceGradient ρ ψ = 0 ↔ tanh ψ ^ 2 = ρ := by
  have ht := tanh_pos_of_pos hψ
  have h : 0 < 1 + tanh ψ ^ 2 := by positivity
  rw [sliceGradient_eq, mul_eq_zero, sub_eq_zero, div_eq_one_iff_eq h.ne']
  constructor
  · rintro (h0 | h1)
    · exact absurd h0 ht.ne'
    · linarith
  · intro h1; right; linarith

/-- A mixed-loop fixed point `(1+ρ)/2 * tanh (2w) = tanh (c w)` with `w > 0` whose realised point
`c * w > 0` is a stationary point of the realised slice likelihood forces `c = 1`. -/
theorem mixed_fixed_point_stationary_imp (ρ c w : ℝ) (hw : 0 < w) (hcw : 0 < c * w)
    (hmix : (1 + ρ) / 2 * tanh (2 * w) = tanh (c * w))
    (hstat : sliceGradient ρ (c * w) = 0) : c = 1 := by
  have hρ : tanh (c * w) ^ 2 = ρ := (sliceGradient_eq_zero_iff ρ hcw).mp hstat
  set s := tanh (c * w) with hs
  set t := tanh w with ht
  have hs1 : |s| < 1 := abs_tanh_lt_one _
  have ht1 : |t| < 1 := abs_tanh_lt_one _
  have h1t : 0 < 1 + t ^ 2 := by positivity
  rw [tanh_two_mul_eq, ← hρ] at hmix
  have key : (t - s) * (1 - s * t) = 0 := by
    field_simp at hmix
    linear_combination hmix
  have hst : s * t < 1 := by
    have : |s * t| < 1 := by
      rw [abs_mul]
      calc |s| * |t| ≤ |s| * 1 := by gcongr
        _ < 1 := by linarith
    exact (abs_lt.mp this).2
  have hts : t = s := by
    rcases mul_eq_zero.mp key with h | h
    · linarith
    · linarith
  have : w = c * w := tanh_injective hts
  have hw0 : w ≠ 0 := hw.ne'
  have : (c - 1) * w = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hw0

end QuantumMachineLearning.QuantumBoltzmannTraining
