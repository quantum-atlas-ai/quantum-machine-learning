module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianCorrelation
public import Qatlib.Papers.RydbergMaxCut26.Rounding.JointTransport
import Mathlib.Tactic.Linarith

/-!
# Gaussian coordinates of the source Forrelation input

A single standard Gaussian row is paired with its transpose-matrix
transform. The covariance between a coordinate and a transformed
coordinate is the corresponding entry of the orthogonal matrix.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace NNReal
open Qatlib.Papers.RydbergMaxCut26.Rounding.GaussianJoint
  (row_pair_preserving residualDirection residual_geometry)
open Qatlib.Papers.RydbergMaxCut26.Rounding.GaussianMatrix (row_projection_covariance)

noncomputable section
@[expose] public section

/-- The transformed Gaussian vector in one link of the source input law. -/
def forrelationGaussianRight {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (j : Fin N) : ℝ :=
  ∑ i, H i j * x i

/-- A column of the matrix as a Gaussian projection direction. -/
def forrelationColumn {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (j : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => H i j)

private theorem forrelation_col_inner {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (j : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (forrelationColumn H j) x = forrelationGaussianRight H x j := by
  simp [forrelationColumn, forrelationGaussianRight, PiLp.inner_apply, mul_comm]

private theorem forrelation_column_unit {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (j : Fin N) : ‖forrelationColumn H j‖ = 1 := by
  have hh := congrFun (congrFun horth j) j
  have hnorm : ‖forrelationColumn H j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, forrelation_col_inner]
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, forrelationGaussianRight,
      forrelationColumn, WithLp.ofLp_toLp] using hh
  rw [← Real.sqrt_sq (norm_nonneg _), hnorm, Real.sqrt_one]

private theorem forrelation_basis_col {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    inner ℝ (EuclideanSpace.basisFun (Fin N) ℝ i) (forrelationColumn H j) = H i j := by
  exact EuclideanSpace.basisFun_inner (Fin N) ℝ (forrelationColumn H j) i

/-- The projection directions of the two Gaussian blocks in Figure 1. -/
def forrelationGaussianPairDirection {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    Fin N ⊕ Fin N → EuclideanSpace ℝ (Fin N) :=
  Sum.elim (EuclideanSpace.basisFun (Fin N) ℝ) (forrelationColumn H)

theorem forrelation_pair_direction_inl {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (forrelationGaussianPairDirection H (Sum.inl i)) x = x i :=
  EuclideanSpace.basisFun_inner (Fin N) ℝ x i

theorem forrelation_pair_direction_inr {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (j : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (forrelationGaussianPairDirection H (Sum.inr j)) x = forrelationGaussianRight H x j :=
  forrelation_col_inner H j x

theorem forrelation_pair_direction_unit {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (i : Fin N ⊕ Fin N) : ‖forrelationGaussianPairDirection H i‖ = 1 := by
  cases i with
  | inl i => exact (EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one i
  | inr i => exact forrelation_column_unit H horth i

theorem forrelation_pair_direction_orth_left {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    {i j : Fin N} (hne : i ≠ j) :
    inner ℝ (forrelationGaussianPairDirection H (Sum.inl i))
      (forrelationGaussianPairDirection H (Sum.inl j)) = 0 := by
  have h := (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin N) ℝ).orthonormal) i j
  simpa only [forrelationGaussianPairDirection, Sum.elim_inl, ite_eq_right hne] using h

theorem forrelation_pair_direction_orth_right {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) {i j : Fin N} (hne : i ≠ j) :
    inner ℝ (forrelationGaussianPairDirection H (Sum.inr i))
      (forrelationGaussianPairDirection H (Sum.inr j)) = 0 := by
  have h := congrFun (congrFun horth i) j
  rw [Matrix.one_apply_ne hne] at h
  rw [forrelation_pair_direction_inr]
  simpa [forrelationGaussianPairDirection, forrelationGaussianRight, forrelationColumn, Matrix.mul_apply] using h

theorem forrelation_pair_direction_cross {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    inner ℝ (forrelationGaussianPairDirection H (Sum.inl i))
      (forrelationGaussianPairDirection H (Sum.inr j)) = H i j :=
  forrelation_basis_col H i j

/-- The linear realization yields the cross-covariance of Figure 1. -/
theorem forrelation_gaussian_cross_covariance {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) :
    cov[fun x : EuclideanSpace ℝ (Fin N) => x i, fun x => forrelationGaussianRight H x j;
      stdGaussian (EuclideanSpace ℝ (Fin N))] = H i j := by
  have h := row_projection_covariance (EuclideanSpace.basisFun (Fin N) ℝ i) (forrelationColumn H j)
  rw [forrelation_basis_col] at h
  simpa only [EuclideanSpace.basisFun_inner, forrelation_col_inner] using h

/-- The Gaussian moment in the actual orthogonal-matrix pair of Figure 1.
The strict size assumption covers the normalized Hadamard matrices of order at least two. -/
theorem forrelation_gaussian_link_moment {N : ℕ} (hN : 1 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹) (i j : Fin N) :
    H i j ^ 2 / 32 ≤ ∫ x : EuclideanSpace ℝ (Fin N),
      forrelationGaussianPhi (x i) * H i j * forrelationGaussianPhi (forrelationGaussianRight H x j)
      ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) := by
  let u := EuclideanSpace.basisFun (Fin N) ℝ i
  let v := forrelationColumn H j
  let ρ := H i j
  have hu : ‖u‖ = 1 := (EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one i
  have hv : ‖v‖ = 1 := forrelation_column_unit H horth j
  have ht : inner ℝ u v = ρ := forrelation_basis_col H i j
  have hNreal : (1 : ℝ) < N := by exact_mod_cast hN
  have hρ : |ρ| < 1 := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) h 2
    rw [one_pow, sq_abs] at hsq
    change (1 : ℝ) ≤ H i j ^ 2 at hsq
    rw [hflat] at hsq
    have hinv : (N : ℝ)⁻¹ < 1 := by
      rw [← one_div]
      exact (div_lt_one (by linarith)).mpr hNreal
    exact (not_le.mpr hinv) hsq
  let w := residualDirection u v
  obtain ⟨hw, huw, hvrecon⟩ := residual_geometry u v hu hv (by rwa [ht])
  rw [ht] at hvrecon
  let project := fun x : EuclideanSpace ℝ (Fin N) => (inner ℝ u x, inner ℝ w x)
  let γ := gaussianReal 0 1
  have hpres : MeasurePreserving project (stdGaussian (EuclideanSpace ℝ (Fin N))) (γ.prod γ) :=
    row_pair_preserving u w hu hw huw
  let f := fun q : ℝ × ℝ => forrelationGaussianPhi q.1 *
    forrelationGaussianPhi (ρ * q.1 + Real.sqrt (1 - ρ ^ 2) * q.2)
  have hf : Measurable f := by
    exact (forrelationGaussianPhi_continuous.measurable.comp measurable_fst).mul
      (forrelationGaussianPhi_continuous.measurable.comp (by fun_prop))
  have hpoint (x : EuclideanSpace ℝ (Fin N)) : f (project x) =
      forrelationGaussianPhi (x i) * forrelationGaussianPhi (forrelationGaussianRight H x j) := by
    have hleft : inner ℝ u x = x i := EuclideanSpace.basisFun_inner (Fin N) ℝ x i
    have hright : ρ * inner ℝ u x + Real.sqrt (1 - ρ ^ 2) * inner ℝ w x =
        forrelationGaussianRight H x j := by
      rw [← forrelation_col_inner H j x]
      change _ = inner ℝ v x
      rw [hvrecon, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    dsimp [f, project]
    rw [hright, hleft]
  have haverage : (∫ q, f q ∂(γ.prod γ)) =
      ∫ x : EuclideanSpace ℝ (Fin N),
        forrelationGaussianPhi (x i) * forrelationGaussianPhi (forrelationGaussianRight H x j)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) := by
    rw [← hpres.map_eq, integral_map hpres.measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ hpoint)
  have h := forrelation_gaussian_pair_correlation hρ.le
  change ρ ^ 2 / 32 ≤ ρ * ∫ q, f q ∂(γ.prod γ) at h
  rw [haverage, ← integral_const_mul] at h
  exact h.trans_eq (integral_congr_ae (ae_of_all _ fun x => by
    change ρ * (_ * _) = (_ * ρ) * _
    ac_rfl))

end
end
end QuantumMachineLearning.Papers.MassiveData26
