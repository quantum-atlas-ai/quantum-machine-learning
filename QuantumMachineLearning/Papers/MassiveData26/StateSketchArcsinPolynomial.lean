module

public import Qatlib.Concepts.RiskEstimation.PolyRotation.PolyRotationTaylorBiasQuan
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Odd polynomial approximation of `arcsin / 2`

This module isolates the polynomial used in Lemma D.25 after (372) in Zhao et al.,
`arXiv:2604.07639v2`.  The polynomial is half of the odd partial arcsine series through
degree `2 * u + 1`.

## Main statements

* `stateSketchArcsinPolynomial_eval_neg`: the polynomial evaluation is odd.
* `stateSketchArcsinPolynomial_natDegree_le`: the natural degree is at most `2 * u + 1`.
* `stateSketchArcsinPolynomial_abs_eval_le_one`: the evaluation is bounded by one on `[-1, 1]`.
* `stateSketchArcsinPolynomial_approx_arcsin_half`: the polynomial uniformly approximates
  `arcsin / 2` on `[-sin 1, sin 1]` with geometric rate on that smaller interval.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.RiskEstimation.PolyReadout
open Qatlib.Concepts.RiskEstimation.PolyRotation (riskArcsinTail_nonneg riskPolyRotationTaylorBias)
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- Half of the odd arcsine-series partial sum through degree `2 * u + 1`. -/
noncomputable def stateSketchArcsinPolynomial (u : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (u + 1),
    Polynomial.C ((1 / 2 : ℝ) * riskArcsinCoeff j) * Polynomial.X ^ (2 * j + 1)

/-- Twice the polynomial evaluation is the ordinary odd arcsine partial sum. -/
theorem stateSketchArcsinPolynomial_double_eval (u : ℕ) (x : ℝ) :
    2 * (stateSketchArcsinPolynomial u).eval x =
      ∑ j ∈ Finset.range (u + 1), riskArcsinCoeff j * x ^ (2 * j + 1) := by
  simp only [stateSketchArcsinPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The polynomial evaluation is odd. -/
theorem stateSketchArcsinPolynomial_eval_neg (u : ℕ) (x : ℝ) :
    (stateSketchArcsinPolynomial u).eval (-x) =
      -(stateSketchArcsinPolynomial u).eval x := by
  have h : 2 * (stateSketchArcsinPolynomial u).eval (-x) =
      -(2 * (stateSketchArcsinPolynomial u).eval x) := by
    rw [stateSketchArcsinPolynomial_double_eval, stateSketchArcsinPolynomial_double_eval,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hodd : Odd (2 * j + 1) := ⟨j, by omega⟩
    rw [hodd.neg_pow]
    ring
  linarith

/-- The polynomial has natural degree at most `2 * u + 1`. -/
theorem stateSketchArcsinPolynomial_natDegree_le (u : ℕ) :
    (stateSketchArcsinPolynomial u).natDegree ≤ 2 * u + 1 := by
  unfold stateSketchArcsinPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le _
  intro j hj
  have hju : j ≤ u := by
    simp only [Finset.mem_range] at hj
    omega
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_C, zero_add]
  exact (Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X, Nat.mul_one]; omega))

/-- The arcsine coefficients are nonnegative. -/
private theorem stateSketchArcsinCoeff_nonneg (j : ℕ) : 0 ≤ riskArcsinCoeff j := by
  unfold riskArcsinCoeff
  positivity

/-- The coefficient sum is at most `π / 2`. -/
private theorem stateSketchArcsinPolynomial_coeff_sum_le (u : ℕ) :
    ∑ j ∈ Finset.range (u + 1), riskArcsinCoeff j ≤ Real.pi / 2 := by
  have htail := riskArcsinTail_nonneg u
  unfold riskArcsinTail at htail
  linarith

/-- Twice the polynomial evaluation is bounded by `π / 2` on `[-1, 1]`. -/
theorem stateSketchArcsinPolynomial_abs_double_eval_le (u : ℕ) (x : ℝ)
    (hx : |x| ≤ 1) :
    |2 * (stateSketchArcsinPolynomial u).eval x| ≤ Real.pi / 2 := by
  rw [stateSketchArcsinPolynomial_double_eval]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (stateSketchArcsinPolynomial_coeff_sum_le u))
  rw [abs_mul, abs_of_nonneg (stateSketchArcsinCoeff_nonneg j), ← pow_abs]
  exact mul_le_of_le_one_right (stateSketchArcsinCoeff_nonneg j)
    (pow_le_one₀ (abs_nonneg x) hx)

/-- The polynomial evaluation is bounded by one on `[-1, 1]`. -/
theorem stateSketchArcsinPolynomial_abs_eval_le_one (u : ℕ) (x : ℝ)
    (hx : |x| ≤ 1) :
    |(stateSketchArcsinPolynomial u).eval x| ≤ 1 := by
  have hdouble := stateSketchArcsinPolynomial_abs_double_eval_le u x hx
  rw [abs_mul, abs_two] at hdouble
  have hpi := Real.pi_lt_four
  nlinarith

/-- Twice the scaled payoff Taylor polynomial is twice the state-sketch polynomial. -/
theorem stateSketchArcsinPolynomial_sinTaylor (u : ℕ) (c y : ℝ) :
    2 * (c * riskSinTaylor u c y) =
      2 * (stateSketchArcsinPolynomial u).eval (2 * c * (y - 1 / 2)) := by
  rw [riskSinTaylor, stateSketchArcsinPolynomial_double_eval, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold riskArcsinCoeff
  have hfour : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
    rw [pow_mul]
    norm_num
  rw [mul_pow, mul_pow, pow_succ, pow_succ, ← hfour]
  field_simp
  ring

/-- The shifted squared sine satisfies the elementary half-angle identity. -/
private theorem stateSketchArcsin_sin_square_quarter_shift (a : ℝ) :
    Real.sin (a + Real.pi / 4) ^ 2 = (1 + Real.sin (2 * a)) / 2 := by
  rw [Real.sin_sq_eq_half_sub,
    show 2 * (a + Real.pi / 4) = 2 * a + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two]
  ring

/-- A uniform inverse-sine constant for angles in the two intervals used in D.25. -/
def stateSketchArcsinApproxFactor : ℝ :=
  Real.pi / (4 * Real.cos ((Real.pi / 2 + 1) / 2))

private theorem stateSketchArcsin_angle_diff_le {a b e : ℝ}
    (ha : |a| ≤ Real.pi / 2) (hb : |b| ≤ 1)
    (hsin : |Real.sin a - Real.sin b| ≤ e) :
    |a - b| / 2 ≤ stateSketchArcsinApproxFactor * e := by
  let m := (Real.pi / 2 + 1) / 2
  let c := Real.cos m
  have hp := Real.pi_gt_three
  have hm : m < Real.pi / 2 := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := by dsimp [m]; positivity
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, hm⟩
  have hmid : |(a + b) / 2| ≤ m := by
    rw [abs_div, abs_two, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    exact (abs_add_le a b).trans (add_le_add ha hb)
  have hhalf : |(a - b) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_two, div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
    have h := abs_add_le a (-b)
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (by linarith)
  have hcos : c ≤ Real.cos ((a + b) / 2) :=
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (show m ≤ Real.pi by linarith) hmid).trans_eq (Real.cos_abs _)
  have hlinear : (2 * c * |a - b|) / Real.pi ≤ e := by
    calc
      (2 * c * |a - b|) / Real.pi =
          (2 * c) * (2 / Real.pi * |(a - b) / 2|) := by
        rw [abs_div, abs_two]
        ring
      _ ≤ (2 * c) * |Real.sin ((a - b) / 2)| :=
        mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hhalf) (by positivity)
      _ ≤ (2 * Real.cos ((a + b) / 2)) * |Real.sin ((a - b) / 2)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ = |Real.sin a - Real.sin b| := by
        rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two, abs_of_nonneg (hc.le.trans hcos)]
        ring
      _ ≤ e := hsin
  have hprod := (div_le_iff₀ Real.pi_pos).mp hlinear
  calc
    |a - b| / 2 = (2 * c * |a - b|) / (4 * c) := by
      apply (eq_div_iff (show 4 * c ≠ 0 by positivity)).2
      ring
    _ ≤ (e * Real.pi) / (4 * c) := div_le_div_of_nonneg_right hprod (by positivity)
    _ = stateSketchArcsinApproxFactor * e := by
      change _ = Real.pi / (4 * c) * e
      ring

/-- The state-sketch polynomial approximates `arcsin / 2` uniformly on `[-sin 1, sin 1]`. -/
theorem stateSketchArcsinPolynomial_approx_arcsin_half (u : ℕ) (x : ℝ)
    (hx : |x| ≤ Real.sin 1) :
    |(stateSketchArcsinPolynomial u).eval x - Real.arcsin x / 2| ≤
      stateSketchArcsinApproxFactor * (riskArcsinTail u * Real.sin 1 ^ (2 * u + 3)) := by
  let c := Real.sin 1
  have hp := Real.pi_gt_three
  have hc : 0 < c := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
  have hc1 : c ≤ 1 := Real.sin_le_one 1
  have hxa : |x| ≤ 1 := hx.trans hc1
  have hs : Real.arcsin c = 1 := Real.arcsin_sin (by linarith) (by linarith)
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  have hb : |Real.arcsin x| ≤ 1 := by
    have hu := Real.arcsin_le_arcsin hxhi
    have hl := Real.arcsin_le_arcsin (show -x ≤ c by linarith)
    rw [hs] at hu
    rw [Real.arcsin_neg, hs] at hl
    exact abs_le.mpr ⟨by linarith, hu⟩
  let y := 1 / 2 + x / (2 * c)
  have hden : 0 < 2 * c := by positivity
  have hy0 : 0 ≤ y := by
    have h := (le_div_iff₀ hden).mpr (show (-1 / 2 : ℝ) * (2 * c) ≤ x by linarith)
    dsimp [y]
    linarith
  have hy1 : y ≤ 1 := by
    have h := (div_le_iff₀ hden).mpr (show x ≤ (1 / 2 : ℝ) * (2 * c) by linarith)
    dsimp [y]
    linarith
  have hxy : 2 * c * (y - 1 / 2) = x := by
    calc
      2 * c * (y - 1 / 2) = (2 * c) * (x / (2 * c)) := by dsimp [y]; ring
      _ = x := mul_div_cancel₀ x hden.ne'
  have haffine : c * (y - 1 / 2) = x / 2 := by linarith
  have hpe : c * riskSinTaylor u c y = (stateSketchArcsinPolynomial u).eval x := by
    have htwo := stateSketchArcsinPolynomial_sinTaylor u c y
    rw [hxy] at htwo
    linarith
  have hbias := riskPolyRotationTaylorBias u c y hc hc1 hy0 hy1
  change |Real.sin (c * riskSinTaylor u c y + Real.pi / 4) ^ 2 -
    (c * (y - 1 / 2) + 1 / 2)| ≤ riskArcsinTail u * c ^ (2 * u + 3) / 2 at hbias
  rw [hpe, haffine, stateSketchArcsin_sin_square_quarter_shift] at hbias
  have habs :
      |Real.sin (2 * (stateSketchArcsinPolynomial u).eval x) - x| ≤
        riskArcsinTail u * c ^ (2 * u + 3) := by
    rw [show (1 + Real.sin (2 * (stateSketchArcsinPolynomial u).eval x)) / 2 -
        (x / 2 + 1 / 2) = (Real.sin (2 * (stateSketchArcsinPolynomial u).eval x) - x) / 2 by ring,
      abs_div, abs_two] at hbias
    linarith
  have hsinx : Real.sin (Real.arcsin x) = x := Real.sin_arcsin (abs_le.mp hxa).1 (abs_le.mp hxa).2
  have hangle := stateSketchArcsin_angle_diff_le (e := riskArcsinTail u * c ^ (2 * u + 3))
    (stateSketchArcsinPolynomial_abs_double_eval_le u x hxa) hb (by rw [hsinx]; exact habs)
  rw [show (stateSketchArcsinPolynomial u).eval x - Real.arcsin x / 2 =
      (2 * (stateSketchArcsinPolynomial u).eval x - Real.arcsin x) / 2 by ring,
    abs_div, abs_two]
  exact hangle

/-- The polynomial applied to the sine of a bounded angle approximates half that angle. -/
theorem stateSketchArcsinPolynomial_approx_sine (u : ℕ) (a : ℝ) (ha : |a| ≤ 1) :
    |(stateSketchArcsinPolynomial u).eval (Real.sin a) - a / 2| ≤
      stateSketchArcsinApproxFactor * (riskArcsinTail u * Real.sin 1 ^ (2 * u + 3)) := by
  have hπ := Real.pi_gt_three
  have hab := abs_le.mp ha
  have hal : -(Real.pi / 2) ≤ a := by linarith [hab.1]
  have har : a ≤ Real.pi / 2 := by linarith [hab.2]
  have hsin : |Real.sin a| ≤ Real.sin 1 := by
    refine abs_le.mpr ⟨?_, Real.sin_le_sin_of_le_of_le_pi_div_two hal (by linarith) hab.2⟩
    rw [← Real.sin_neg]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) har hab.1
  simpa only [Real.arcsin_sin hal har] using
    stateSketchArcsinPolynomial_approx_arcsin_half u (Real.sin a) hsin

/-- Applied coordinatewise to the sine encoding, the polynomial approximates the half-diagonal
block in operator norm. -/
theorem stateSketchArcsinPolynomial_diagonal_error {I : Type*} [Fintype I] [DecidableEq I]
    (u : ℕ) (a : I → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ‖(diagonal fun i => (((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ)) -
      (1 / 2 : ℂ) • (diagonal fun i => (a i : ℂ))‖ ≤
      stateSketchArcsinApproxFactor * (riskArcsinTail u * Real.sin 1 ^ (2 * u + 3)) := by
  have hm : 0 < Real.cos ((Real.pi / 2 + 1) / 2) := by
    have hp := Real.pi_gt_three
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hbound : 0 ≤ stateSketchArcsinApproxFactor *
      (riskArcsinTail u * Real.sin 1 ^ (2 * u + 3)) := by
    unfold stateSketchArcsinApproxFactor
    have htail := riskArcsinTail_nonneg u
    have hsin := (Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1)
      (by linarith [Real.pi_gt_three])).le
    positivity
  rw [← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg hbound]
  intro i
  change ‖(((stateSketchArcsinPolynomial u).eval (Real.sin (a i)) : ℝ) : ℂ) -
    (1 / 2 : ℂ) * (a i : ℂ)‖ ≤ _
  rw [show (1 / 2 : ℂ) * (a i : ℂ) = ((a i / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact stateSketchArcsinPolynomial_approx_sine u (a i) (ha i)

end
end
end QuantumMachineLearning.Papers.MassiveData26
