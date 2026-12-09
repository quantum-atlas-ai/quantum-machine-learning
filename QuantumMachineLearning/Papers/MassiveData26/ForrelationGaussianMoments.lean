module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPhi
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Absolute moments of the standard Gaussian

The absolute moment recurrence supplies the normal characteristic
function estimate used in the bound (2.3) of arXiv:2008.07003v3.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Set
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)

noncomputable section
@[expose] public section

/-- The absolute moment of natural order of a standard real Gaussian. -/
def forrelationGaussianAbsMoment (n : ℕ) : ℝ :=
  ∫ x, |x| ^ n ∂(gaussianReal 0 1)

/-- Every natural absolute moment is integrable. -/
theorem forrelation_gaussian_abs_pow_integrable (n : ℕ) :
    Integrable (fun x : ℝ => |x| ^ n) (gaussianReal 0 1) := by
  have h : MemLp id (n : ENNReal) (gaussianReal 0 1) := by
    exact memLp_id_gaussianReal' (p := (n : ENNReal)) (by simp)
  simpa only [id_eq, Real.norm_eq_abs] using h.integrable_norm_pow'

private theorem gaussian_abs_moment_eq_gamma (n : ℕ) :
    forrelationGaussianAbsMoment n =
      (Real.sqrt (2 * Real.pi))⁻¹ * ((1 / 2 : ℝ) ^ (-((n : ℝ) + 1) / 2) *
        Real.Gamma (((n : ℝ) + 1) / 2)) := by
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  let f (x : ℝ) := x ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2)
  have hn : (-1 : ℝ) < (n : ℝ) := by
    linarith only [show (0 : ℝ) ≤ n by positivity]
  have hgamma := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n : ℝ))
    (b := 1 / 2) (by norm_num) hn (by norm_num)
  simp only [Real.rpow_natCast, Real.rpow_two] at hgamma
  unfold forrelationGaussianAbsMoment
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  calc
    _ = ∫ x : ℝ, c * f |x| := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        simp only [smul_eq_mul, forrelation_standard_pdf_eq_density, gaussDensity, c, f, sq_abs]
        rw [show -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 by ring]
        ring
    _ = c * (2 * ∫ x in Ioi (0 : ℝ), f x) := by
      rw [integral_const_mul, integral_comp_abs]
    _ = _ := by rw [show (∫ x in Ioi (0 : ℝ), f x) = _ from hgamma]; ring

/-- Gaussian absolute moments satisfy the recurrence at all natural orders. -/
theorem forrelation_gaussian_abs_moment_succ_succ (n : ℕ) :
    forrelationGaussianAbsMoment (n + 2) = ((n : ℝ) + 1) * forrelationGaussianAbsMoment n := by
  rw [gaussian_abs_moment_eq_gamma, gaussian_abs_moment_eq_gamma]
  push_cast
  let a := ((n : ℝ) + 1) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have he : -((n : ℝ) + 2 + 1) / 2 = -a + -1 := by dsimp [a]; ring
  have hg : ((n : ℝ) + 2 + 1) / 2 = a + 1 := by dsimp [a]; ring
  rw [he, hg, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_neg_one, Real.Gamma_add_one ha.ne']
  dsimp [a]
  ring

private theorem gaussian_abs_moment_zero : forrelationGaussianAbsMoment 0 = 1 := by
  simp [forrelationGaussianAbsMoment]

private theorem gaussian_abs_moment_one_le : forrelationGaussianAbsMoment 1 ≤ 1 := by
  have h₂ : forrelationGaussianAbsMoment 2 = 1 := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add, one_mul, gaussian_abs_moment_zero] using
      forrelation_gaussian_abs_moment_succ_succ 0
  let μ := gaussianReal 0 1
  have hpoly : Integrable (fun x : ℝ => |x| ^ 2) μ :=
    forrelation_gaussian_abs_pow_integrable 2
  have h := integral_mono (forrelation_gaussian_abs_pow_integrable 1)
    ((hpoly.add (integrable_const (1 : ℝ))).div_const 2)
    (fun x => by
      change |x| ^ 1 ≤ (|x| ^ 2 + 1) / 2
      rw [pow_one]
      nlinarith only [sq_nonneg (|x| - 1)])
  change forrelationGaussianAbsMoment 1 ≤ ∫ x, (|x| ^ 2 + 1) / 2 ∂μ at h
  rw [integral_div, integral_add hpoly (integrable_const _)] at h
  change forrelationGaussianAbsMoment 1 ≤ (forrelationGaussianAbsMoment 2 + ∫ _ : ℝ, (1 : ℝ) ∂μ) / 2 at h
  simpa [h₂, μ] using h

/-- The absolute moment of order `n` is bounded by the square root of `n!`. -/
theorem forrelation_gaussian_abs_moment_le_sqrt_factorial (n : ℕ) :
    forrelationGaussianAbsMoment n ≤ Real.sqrt (n.factorial : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gaussian_abs_moment_zero]
  | one => simpa using gaussian_abs_moment_one_le
  | more n h₀ _ =>
    rw [forrelation_gaussian_abs_moment_succ_succ]
    refine (mul_le_mul_of_nonneg_left h₀ (by positivity)).trans ?_
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by positivity), Nat.factorial_succ (n + 1), Nat.factorial_succ n]
    push_cast
    have h : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
      nlinarith only [show (0 : ℝ) ≤ n by positivity]
    calc
      _ ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring

/-- The factorial bound in equation (2.3), expressed using real powers. -/
theorem forrelation_sqrt_factorial_le_rpow (n : ℕ) :
    Real.sqrt (n.factorial : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := by
  calc
    _ ≤ Real.sqrt ((n : ℝ) ^ n) := Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le_pow n)
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
