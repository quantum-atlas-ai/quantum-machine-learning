module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Foundations.PhaseGeometry.PhaseTaylor
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring

/-!

# The variance bound for diagonal phase sketches

For equation (150) of arXiv:2604.07639v2, average the exact random
diagonal phase matrices and bound the difference from the phase of the
mean angle by the largest coordinate variance divided by two.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor
open scoped Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- The first-order random phase perturbation cancels in expectation. -/
theorem phase_expect_error {X : Type} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    ‖(∑ x, (p.prob x : ℂ) * phase (f x)) - phase (p.expect f)‖ ≤ p.variance f / 2 := by
  let μ := p.expect f
  let tangent := phase μ * Complex.I
  have hmass : (∑ x, (p.prob x : ℂ)) = 1 := by exact_mod_cast p.sum_one
  have hcenter : (∑ x, p.prob x * (f x - μ)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
    exact sub_self μ
  have hcenterC : (∑ x, (p.prob x : ℂ) * ((f x - μ : ℝ) : ℂ)) = 0 := by
    exact_mod_cast hcenter
  have hlin : (∑ x, (p.prob x : ℂ) * ((f x - μ) • tangent)) = 0 := by
    simp only [Complex.real_smul, ← mul_assoc, ← Finset.sum_mul, hcenterC, zero_mul]
  have hconstant : (∑ x, (p.prob x : ℂ) * phase μ) = phase μ := by
    rw [← Finset.sum_mul, hmass, one_mul]
  have heq : (∑ x, (p.prob x : ℂ) * phase (f x)) - phase μ =
      ∑ x, (p.prob x : ℂ) * (phase (f x) - phase μ - (f x - μ) • tangent) := by
    rw [← hconstant]
    simp only [mul_sub, Finset.sum_sub_distrib, hlin, sub_zero, hconstant]
  change ‖(∑ x, (p.prob x : ℂ) * phase (f x)) - phase μ‖ ≤ p.variance f / 2
  rw [heq]
  calc
    _ ≤ ∑ x, ‖(p.prob x : ℂ) * (phase (f x) - phase μ - (f x - μ) • tangent)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ x, p.prob x * ((f x - μ) ^ 2 / 2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg x)]
      have ht := norm_phase_taylor μ (f x - μ)
      rw [show μ + (f x - μ) = f x by ring] at ht
      exact mul_le_mul_of_nonneg_left ht (p.nonneg x)
    _ = _ := by
      simp only [FinDist.variance, FinDist.expect, mul_div_assoc, Finset.sum_div, μ]

/-- The mean random diagonal unitary differs in operator norm from the
unitary using the mean angles by at most half the uniform variance bound. -/
theorem mean_diagonal_phase_variance {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (p : FinDist X) (angle : X → I → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hvar : ∀ i, p.variance (fun x => angle x i) ≤ v) :
    ‖(∑ x, (p.prob x : ℂ) • Matrix.diagonal (fun i => phase (angle x i))) -
      Matrix.diagonal (fun i => phase (p.expect (fun x => angle x i)))‖ ≤ v / 2 := by
  let difference (i : I) : ℂ := (∑ x, (p.prob x : ℂ) * phase (angle x i)) -
    phase (p.expect (fun x => angle x i))
  have heq : (∑ x, (p.prob x : ℂ) • Matrix.diagonal (fun i => phase (angle x i))) -
      Matrix.diagonal (fun i => phase (p.expect (fun x => angle x i))) =
        Matrix.diagonal difference := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.sum_apply, difference]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne, hij]
  rw [heq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ v / 2)]
  intro i
  exact (phase_expect_error p (fun x => angle x i)).trans (div_le_div_of_nonneg_right (hvar i) (by norm_num))

/-- Independent records reduce the phase sketch's operator error by the
sample length. Each basis state uses its own payoff on the same record. -/
theorem iid_diagonal_phase_variance {X I : Type} [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] {L : ℕ} (hL : 0 < L)
    (p : FinDist X) (payoff : X → I → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hvar : ∀ i, p.variance (fun x => payoff x i) ≤ v) :
    ‖(∑ w : Fin L → X, (p.probOf w : ℂ) •
      Matrix.diagonal (fun i => phase (FinDist.avg (fun x => payoff x i) w))) -
      Matrix.diagonal (fun i => phase (p.expect (fun x => payoff x i)))‖ ≤
        v / (L : ℝ) / 2 := by
  let law : FinDist (Fin L → X) := independentSampleLaw (fun _ => p)
  let angle (w : Fin L → X) (i : I) := FinDist.avg (fun x => payoff x i) w
  have hlaw (w : Fin L → X) : law.prob w = p.probOf w := rfl
  have hmean (i : I) : law.expect (fun w => angle w i) = p.expect (fun x => payoff x i) :=
    p.expect_avg _ hL
  have havgVar (i : I) : law.variance (fun w => angle w i) ≤ v / (L : ℝ) := by
    rw [FinDist.variance, hmean i]
    exact (le_of_eq (p.expect_avg_sub_sq (fun x => payoff x i) hL)).trans
      (div_le_div_of_nonneg_right (hvar i) (by positivity))
  have h := mean_diagonal_phase_variance law angle
    (div_nonneg hv (by positivity : 0 ≤ (L : ℝ))) havgVar
  simpa only [hmean, hlaw, angle] using h

private theorem point_payoff_variance_le {I : Type} [Fintype I] [DecidableEq I]
    (p : FinDist I) (i : I) (a : ℝ) :
    p.variance (fun x => if x = i then a else 0) ≤ p.prob i * a ^ 2 := by
  rw [FinDist.variance_eq_expect_sq_sub]
  have hs : p.expect (fun x => (if x = i then a else 0) ^ 2) = p.prob i * a ^ 2 := by
    simp [FinDist.expect, apply_ite (fun z : ℝ => z ^ 2), mul_ite]
  rw [hs]
  exact sub_le_self _ (sq_nonneg _)

/-- The sparse point-address payoffs have the desired coordinate mean
and variance at most pmax times the squared scale. -/
theorem point_phase_payoff_moments {I : Type} [Fintype I] [DecidableEq I]
    (p : FinDist I) (signal : I → ℝ) (t pmax : ℝ)
    (hp : ∀ i, p.prob i ≤ pmax) (hs : ∀ i, |signal i| ≤ 1) :
    let payoff (x i : I) := if x = i then t * signal i else 0
    (∀ i, p.expect (fun x => payoff x i) = t * p.prob i * signal i) ∧
    (∀ i, p.variance (fun x => payoff x i) ≤ pmax * t ^ 2) := by
  let payoff (x i : I) := if x = i then t * signal i else 0
  have hmean (i : I) : p.expect (fun x => payoff x i) = t * p.prob i * signal i := by
    simp [FinDist.expect, payoff, mul_ite]
    ring
  have hvar (i : I) : p.variance (fun x => payoff x i) ≤ pmax * t ^ 2 := by
    refine (point_payoff_variance_le p i (t * signal i)).trans ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg (signal i)) (hs i) 2
    rw [sq_abs, one_pow] at hsq
    rw [mul_pow]
    calc
      _ ≤ p.prob i * t ^ 2 := by
        rw [← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (p.nonneg i) (sq_nonneg t)) hsq
      _ ≤ _ := mul_le_mul_of_nonneg_right (hp i) (sq_nonneg t)
  exact ⟨hmean, hvar⟩

/-- For the one-address rotations of D.12, the averaged unitary error
has the sparse factor pmax. The input record is sampled from the actual
finite product law. -/
theorem point_oracle_mean_phase_error {I : Type} [Fintype I] [DecidableEq I] {L : ℕ}
    (hL : 0 < L) (p : FinDist I) (signal : I → ℝ) (t pmax : ℝ)
    (hpmax : 0 ≤ pmax) (hp : ∀ i, p.prob i ≤ pmax) (hs : ∀ i, |signal i| ≤ 1) :
    let payoff (x i : I) := if x = i then t * signal i else 0
    ‖(∑ w : Fin L → I, (p.probOf w : ℂ) •
      Matrix.diagonal (fun i => phase (FinDist.avg (fun x => payoff x i) w))) -
      Matrix.diagonal (fun i => phase (t * p.prob i * signal i))‖ ≤
        pmax * t ^ 2 / (L : ℝ) / 2 := by
  let payoff (x i : I) := if x = i then t * signal i else 0
  obtain ⟨hmeanRaw, hvar⟩ := point_phase_payoff_moments p signal t pmax hp hs
  have hmean (i : I) : p.expect (fun x => payoff x i) = t * p.prob i * signal i := hmeanRaw i
  change ‖(∑ w : Fin L → I, (p.probOf w : ℂ) •
    Matrix.diagonal (fun i => phase (FinDist.avg (fun x => payoff x i) w))) -
    Matrix.diagonal (fun i => phase (t * p.prob i * signal i))‖ ≤ pmax * t ^ 2 / (L : ℝ) / 2
  simpa only [hmean] using
    iid_diagonal_phase_variance hL p payoff (mul_nonneg hpmax (sq_nonneg t)) hvar

end
end
end QuantumMachineLearning.Papers.MassiveData26
