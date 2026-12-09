module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianVector
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationMeasureRounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Gaussian positive distribution of Figure 1

Each link uses one independent Gaussian row and its transpose-matrix
transform. The covariance bound for a single link factors over all
links before the signs are rounded.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.KForrelation20.MainResults (forrK)

noncomputable section
@[expose] public section

/-- The chained means from independent Gaussian rows in Figure 1. -/
def forrelationGaussianMeans {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (record : Fin k → EuclideanSpace ℝ (Fin N)) : Fin (k + 1) → Fin N → ℝ :=
  forrelationChainedMeans
    (fun j i => forrelationGaussianPhi (record j i))
    (fun j i => forrelationGaussianPhi (forrelationGaussianRight H (record j) i))

/-- The chained means can be rounded coordinate by coordinate. -/
theorem forrelationGaussianMeans_bound {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    ∀ j i, |forrelationGaussianMeans H record j i| ≤ 1 :=
  forrelationChainedMeans_bound _ _ (fun _ _ => (forrelationGaussianPhi_abs_le _).trans (by norm_num))
    (fun _ _ => (forrelationGaussianPhi_abs_le _).trans (by norm_num))

private theorem right_measurable {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    Measurable (fun x : EuclideanSpace ℝ (Fin N) => forrelationGaussianRight H x i) := by
  unfold forrelationGaussianRight
  apply Finset.measurable_sum
  intro j _
  exact (PiLp.continuous_apply 2 _ j).measurable.const_mul _

/-- Each chained mean is a measurable function of the Gaussian record. -/
theorem forrelationGaussianMeans_measurable {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin (k + 1)) (i : Fin N) :
    Measurable (fun record : Fin k → EuclideanSpace ℝ (Fin N) => forrelationGaussianMeans H record j i) := by
  have hproj (l : Fin k) : Measurable (fun r : Fin k → EuclideanSpace ℝ (Fin N) => r l) :=
    measurable_pi_apply l
  unfold forrelationGaussianMeans forrelationChainedMeans
  apply Measurable.mul
  · split_ifs with h
    · exact forrelationGaussianPhi_continuous.measurable.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).measurable.comp (hproj ⟨j.val, h⟩))
    · exact measurable_const
  · split_ifs with h
    · exact forrelationGaussianPhi_continuous.measurable.comp
        ((right_measurable H i).comp (hproj ⟨j.val - 1, by omega⟩))
    · exact measurable_const

/-- The positive sign distribution of Figure 1, with one independent
Gaussian row per link. -/
def forrelationGaussianPositive {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    FinDist (Fin (k + 1) → Fin N → Bool) :=
  forrelationMeasureRound (Measure.pi (fun _ : Fin k => stdGaussian (EuclideanSpace ℝ (Fin N))))
    (forrelationGaussianMeans H) (forrelationGaussianMeans_bound H) (forrelationGaussianMeans_measurable H)

set_option maxHeartbeats 750000 in
/-- The source Gaussian distribution has the positive Forrelation
expectation used in Theorem 3.1. -/
theorem forrelation_gaussian_positive_mean {N k : ℕ} (hN : 1 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) :
    (1 / 32 : ℝ) ^ k ≤ (forrelationGaussianPositive H k).expect (forrK (k + 1) H) := by
  let γ := stdGaussian (EuclideanSpace ℝ (Fin N))
  let μ := Measure.pi (fun _ : Fin k => γ)
  let term (a : Fin (k + 1) → Fin N) (j : Fin k) (x : EuclideanSpace ℝ (Fin N)) :=
    forrelationGaussianPhi (x (a j.castSucc)) * H (a j.castSucc) (a j.succ) *
      forrelationGaussianPhi (forrelationGaussianRight H x (a j.succ))
  have hpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hbounded (i j : Fin N) : |H i j| ≤ 1 := by
    have hinv : (N : ℝ)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_one hpos).mpr hN'.le
    by_contra! h
    have hh : 1 < |H i j| ^ 2 := by nlinarith only [h, sq_nonneg (|H i j| - 1)]
    rw [sq_abs, hflat] at hh
    exact (not_lt_of_ge hinv) hh
  have hpath (record : Fin k → EuclideanSpace ℝ (Fin N)) :
      realForrelation H (forrelationGaussianMeans H record) =
        (N : ℝ)⁻¹ * ∑ a : Fin (k + 1) → Fin N, ∏ j, term a j (record j) := by
    unfold realForrelation
    congr 1
    exact Finset.sum_congr rfl fun a _ => forrelation_chained_path H _ _ a
  have hterm (a : Fin (k + 1) → Fin N) (j : Fin k) (x : EuclideanSpace ℝ (Fin N)) :
      |term a j x| ≤ 1 := by
    simp only [term, abs_mul]
    have hleft := (forrelationGaussianPhi_abs_le (x (a j.castSucc))).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hright := (forrelationGaussianPhi_abs_le (forrelationGaussianRight H x (a j.succ))).trans
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hmiddle := mul_le_mul hleft (hbounded (a j.castSucc) (a j.succ)) (abs_nonneg _) zero_le_one
    exact (mul_le_mul (hmiddle.trans_eq (one_mul _)) hright (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have htmeas (a : Fin (k + 1) → Fin N) (j : Fin k) : Measurable (term a j) := by
    unfold term
    exact ((forrelationGaussianPhi_continuous.measurable.comp (PiLp.continuous_apply 2 _ _).measurable).mul_const _).mul
      (forrelationGaussianPhi_continuous.measurable.comp (right_measurable H _))
  have hpathint (a : Fin (k + 1) → Fin N) :
      Integrable (fun record => ∏ j, term a j (record j)) μ := by
    apply Integrable.of_bound (C := 1)
    · exact (Finset.measurable_prod _ (fun j _ => (htmeas a j).comp (measurable_pi_apply j))).aestronglyMeasurable
    · apply ae_of_all
      intro record
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hterm a j (record j))).trans_eq
        Finset.prod_const_one
  have hexpect : (forrelationGaussianPositive H k).expect (forrK (k + 1) H) =
      (N : ℝ)⁻¹ * ∑ a : Fin (k + 1) → Fin N, ∏ j, ∫ x, term a j x ∂γ := by
    unfold forrelationGaussianPositive
    rw [forrelation_measure_round_expect]
    change (∫ record, realForrelation H (forrelationGaussianMeans H record) ∂μ) = _
    rw [integral_congr_ae (ae_of_all _ hpath), integral_const_mul,
      integral_finsetSum _ (fun a _ => hpathint a)]
    congr 1
    exact Finset.sum_congr rfl fun a _ => integral_fintype_prod_eq_prod (term a)
  rw [hexpect]
  calc
    _ = (N : ℝ)⁻¹ * (N : ℝ) ^ (k + 1) * ((N : ℝ)⁻¹ / 32) ^ k := by
      have h : (N : ℝ) ≠ 0 := hpos.ne'
      simp only [pow_succ, div_pow, inv_pow, one_pow]
      field_simp
    _ = (N : ℝ)⁻¹ * ∑ _ : Fin (k + 1) → Fin N, ((N : ℝ)⁻¹ / 32) ^ k := by
      simp [mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro a _
      have hp : (∏ _ : Fin k, (N : ℝ)⁻¹ / 32) = ((N : ℝ)⁻¹ / 32) ^ k :=
        Finset.prod_const _ |>.trans (by simp only [Finset.card_univ, Fintype.card_fin])
      rw [← hp]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
        have h := forrelation_gaussian_link_moment hN H horth hflat (a j.castSucc) (a j.succ)
        simpa only [hflat, term, γ] using h

/-- The actual positive law puts probability at least six times the
promise threshold on inputs above that threshold, as in Theorem 3.1. -/
theorem forrelation_gaussian_positive_high_mass {N k : ℕ} (hN : 1 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) :
    let δ := ((32 : ℝ) ^ (k + 1))⁻¹
    6 * δ ≤ ∑ z, if δ ≤ forrK (k + 1) H z then (forrelationGaussianPositive H k).prob z else 0 := by
  dsimp only
  apply forrelation_high_mass_of_mean H horth _ (by positivity)
  have he : (32 : ℝ) * ((32 : ℝ) ^ (k + 1))⁻¹ = (1 / 32 : ℝ) ^ k := by
    rw [pow_succ, _root_.mul_inv_rev, _root_.one_div_pow]
    calc
      _ = ((32 : ℝ) * (32 : ℝ)⁻¹) * ((32 : ℝ) ^ k)⁻¹ := by rw [mul_assoc]
      _ = _ := by norm_num [one_div]
  rw [he]
  exact forrelation_gaussian_positive_mean hN H horth hflat

end
end
end QuantumMachineLearning.Papers.MassiveData26
