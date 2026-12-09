module

public import QuantumMachineLearning.Papers.MassiveData26.CloseIsometryTransport
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!

# Concrete polar factors for near-identity transports

This file constructs the positive square root and unitary polar factor used by
`CloseIsometryTransport`.  The construction is a square-matrix SVD.  If

`M = V D Wᴴ`, where `D` is the diagonal of square roots of the eigenvalues of `Mᴴ M`,

then `S = W D Wᴴ` is the positive square root and `U = V Wᴴ` is unitary, with `U S = M`.
This construction does not require `M` to be invertible.

The norm estimate is proved spectrally.  For an eigenvector `v` of `Mᴴ M` with eigenvalue `λ`,
the identity `S² = Mᴴ M` gives `‖M v‖ = √λ`.  The reverse triangle inequality then gives
`|√λ - 1| ≤ ‖(M - 1)v‖ ≤ ‖M - 1‖`.  The isometric matrix functional calculus turns these
pointwise spectral bounds into `‖S - 1‖ ≤ ‖M - 1‖`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Foundations.PureStateMath.BornBridge (toEuclidean_fromVec)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

noncomputable section
@[expose] public section

/-- The Gram matrix of a square complex matrix is nonnegative. -/
@[nolint unusedArguments]
private theorem gram_nonneg {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    0 ≤ Mᴴ * M :=
  (Matrix.posSemidef_conjTranspose_mul_self M).nonneg

/-- The Hermitian square-root eigenbasis of the Gram matrix. -/
@[nolint unusedArguments]
private theorem gram_isHermitian {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    (Mᴴ * M).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self M

/-- The polar factor constructed from the square-matrix SVD is unitary. -/
private theorem polarFactor_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (V W : Matrix.unitaryGroup n ℂ) :
    ((V.val * W.valᴴ)ᴴ * (V.val * W.valᴴ) = 1) ∧
      ((V.val * W.valᴴ) * (V.val * W.valᴴ)ᴴ = 1) := by
  constructor
  · calc
      (V.val * W.valᴴ)ᴴ * (V.val * W.valᴴ)
          = W.val * (V.valᴴ * V.val) * W.valᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = 1 := by
            rw [show V.valᴴ * V.val = 1 from V.prop.1, Matrix.mul_one,
              show W.val * W.valᴴ = 1 from W.prop.2]
  · calc
      (V.val * W.valᴴ) * (V.val * W.valᴴ)ᴴ
          = V.val * (W.valᴴ * W.val) * V.valᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = 1 := by
            rw [show W.valᴴ * W.val = 1 from W.prop.1, Matrix.mul_one,
              show V.val * V.valᴴ = 1 from V.prop.2]

/-- The concrete SVD gives a polar factorization of every square matrix. -/
private theorem polarFactor_exists {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    let S := CFC.sqrt (Mᴴ * M)
    ∃ U : Matrix n n ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * S = M := by
  intro S
  obtain ⟨V, W, hsvd⟩ := Matrix.exists_svd_sqrt_eigenvalues M
  refine ⟨V.val * W.valᴴ, (polarFactor_unitary V W).1, (polarFactor_unitary V W).2, ?_⟩
  let hH := gram_isHermitian M
  let D : Matrix n n ℂ :=
    Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i) : ℂ))
  have hV : V.valᴴ * V.val = 1 := V.prop.1
  have hM' : M = V.val * D * W.valᴴ := hsvd
  have hW : W.valᴴ * W.val = 1 := by
    exact W.prop.1
  have hDstar : Dᴴ = D := by
    dsimp only [D]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    exact Complex.conj_ofReal _
  have hDpsd : D.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i => by
      change (0 : ℂ) ≤ (Real.sqrt (hH.eigenvalues i) : ℂ)
      exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _)
  have hTpsd : (W.val * D * W.valᴴ).PosSemidef :=
    hDpsd.mul_mul_conjTranspose_same W.val
  have hAeq : Mᴴ * M = W.val * (D * D) * W.valᴴ := by
    calc
      Mᴴ * M = (W.val * Dᴴ * V.valᴴ) * (V.val * D * W.valᴴ) := by
                rw [hM']
                simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                  Matrix.mul_assoc]
      _ = W.val * Dᴴ * (V.valᴴ * V.val) * D * W.valᴴ := by
                simp only [Matrix.mul_assoc]
      _ = W.val * Dᴴ * D * W.valᴴ := by rw [hV, Matrix.mul_one]
      _ = W.val * (D * D) * W.valᴴ := by rw [hDstar, Matrix.mul_assoc W.val D D]
  have hTsquare : (W.val * D * W.valᴴ) * (W.val * D * W.valᴴ) = Mᴴ * M := by
    calc
      (W.val * D * W.valᴴ) * (W.val * D * W.valᴴ)
          = W.val * D * (W.valᴴ * W.val) * D * W.valᴴ := by
            simp only [Matrix.mul_assoc]
      _ = W.val * (D * D) * W.valᴴ := by
            rw [hW, Matrix.mul_one, Matrix.mul_assoc W.val D D]
      _ = Mᴴ * M := by rw [← hAeq]
  have hsqrt : S = W.val * D * W.valᴴ :=
    CFC.sqrt_unique hTsquare hTpsd.nonneg
  calc
    (V.val * W.valᴴ) * S
        = (V.val * W.valᴴ) * (W.val * D * W.valᴴ) := by rw [hsqrt]
    _ = V.val * (W.valᴴ * W.val) * D * W.valᴴ := by simp only [Matrix.mul_assoc]
    _ = V.val * D * W.valᴴ := by rw [hW, Matrix.mul_one]
    _ = M := hM'.symm

/-- The positive square root fixes every matrix fixed by its square. -/
private theorem sqrt_mul_of_sq_mul_eq {n k : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (X : Matrix n k ℂ)
    (hX : CFC.sqrt A * CFC.sqrt A * X = X) : CFC.sqrt A * X = X := by
  let S := CFC.sqrt A
  have hplus : IsUnit (S + 1) :=
    (IsStrictlyPositive.nonneg_add (CFC.sqrt_nonneg A) isStrictlyPositive_one).isUnit
  obtain ⟨u, hu⟩ := hplus
  have hpoly : (S + 1) * (S - 1) = S * S - 1 := by
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hfix : (S * S) * X = X := hX
  have hzero : (S + 1) * ((S - 1) * X) = 0 := by
    rw [← Matrix.mul_assoc, hpoly, Matrix.sub_mul, Matrix.one_mul, hfix, sub_self]
  have hi : (↑u⁻¹ : Matrix n n ℂ) * (S + 1) = 1 := by
    rw [← hu]
    exact Units.inv_mul u
  have hsub : (S - 1) * X = 0 := by
    calc
      _ = (↑u⁻¹ : Matrix n n ℂ) * ((S + 1) * ((S - 1) * X)) := by
        rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
      _ = 0 := by rw [hzero, Matrix.mul_zero]
  rw [Matrix.sub_mul, Matrix.one_mul] at hsub
  exact sub_eq_zero.mp hsub

/-- The positive square root is within the operator-norm distance of the identity. -/
@[nolint unusedArguments]
private theorem sqrt_norm_sub_one_le {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    ‖CFC.sqrt (Mᴴ * M) - 1‖ ≤ ‖M - 1‖ := by
  let hH := gram_isHermitian M
  let A := Mᴴ * M
  have hA : 0 ≤ A := gram_nonneg M
  have hsqrt : CFC.sqrt A = cfc Real.sqrt A := by
    rw [CFC.sqrt_eq_real_sqrt A hA, cfcₙ_eq_cfc (by fun_prop) (by simp)]
  have hsub : CFC.sqrt A - 1 = cfc (fun x : ℝ ↦ Real.sqrt x - 1) A := by
    calc
      CFC.sqrt A - 1 = cfc Real.sqrt A - cfc (fun _ : ℝ ↦ (1 : ℝ)) A := by
        rw [hsqrt, cfc_const_one ℝ A]
      _ = cfc (fun x : ℝ ↦ Real.sqrt x - 1) A := by
        exact (cfc_sub Real.sqrt (fun _ ↦ (1 : ℝ)) A (by fun_prop)
          (continuousOn_const)).symm
  rw [hsub]
  refine norm_cfc_le (norm_nonneg _) ?_
  intro x hx
  rw [hH.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  let v : EuclideanSpace ℂ n := hH.eigenvectorBasis i
  have hv : ‖toEuclidean_fromVec v.ofLp‖ = 1 := by
    change ‖v‖ = 1
    exact hH.eigenvectorBasis.orthonormal.norm_eq_one i
  have hnormM : ‖toEuclidean_fromVec (M *ᵥ v.ofLp)‖ = Real.sqrt (hH.eigenvalues i) := by
    have hinner : ‖toEuclidean_fromVec (M *ᵥ v.ofLp)‖ ^ 2 = hH.eigenvalues i := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      change RCLike.re (star (M *ᵥ v.ofLp) ⬝ᵥ (M *ᵥ v.ofLp)) = hH.eigenvalues i
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]
      exact (hH.eigenvalues_eq i).symm
    rw [← hinner, Real.sqrt_sq (norm_nonneg _)]
  have hdiff : ‖toEuclidean_fromVec ((M - 1) *ᵥ v.ofLp)‖ ≤ ‖M - 1‖ := by
    have h := l2_norm_mulVec_fromVec_le (M - 1) v.ofLp
    simpa [hv] using h
  have hrev : |Real.sqrt (hH.eigenvalues i) - 1| ≤
      ‖toEuclidean_fromVec ((M - 1) *ᵥ v.ofLp)‖ := by
    have h := abs_norm_sub_norm_le (toEuclidean_fromVec (M *ᵥ v.ofLp))
      (toEuclidean_fromVec v.ofLp)
    have hsub : toEuclidean_fromVec (M *ᵥ v.ofLp) - toEuclidean_fromVec v.ofLp =
        toEuclidean_fromVec ((M - 1) *ᵥ v.ofLp) := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    rw [hsub, hnormM, hv] at h
    exact h
  rw [Real.norm_eq_abs]
  exact hrev.trans hdiff

/-- A concrete `PolarFactor` exists for every nonempty square matrix. -/
private theorem polarFactor_nonempty {n k : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype k] [DecidableEq k] (M : Matrix n n ℂ) :
    Nonempty (PolarFactor (n := n) (k := k) M) := by
  obtain ⟨U, hU1, hU2, hUS⟩ := polarFactor_exists M
  refine ⟨?_⟩
  exact
    { abs := CFC.sqrt (Mᴴ * M)
      polar := U
      abs_nonneg := CFC.sqrt_nonneg (Mᴴ * M)
      abs_isSelfAdjoint := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (Mᴴ * M))
      abs_mul_abs := CFC.sqrt_mul_sqrt_self (Mᴴ * M) (gram_nonneg M)
      abs_mul_of_abs_mul_abs_mul_eq := fun X hX ↦
        sqrt_mul_of_sq_mul_eq (Mᴴ * M) X hX
      polar_mul_abs := hUS
      polar_unitary := ⟨hU1, hU2⟩
      abs_norm_sub_one_le := sqrt_norm_sub_one_le M }

/-- Near-identity unitary transport with no polar-factor hypothesis. -/
theorem closeIsometry_transport {n k : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {V W : Matrix n k ℂ} {e : ℝ}
    (hV : IsometryMatrix V) (hW : IsometryMatrix W)
    (he : ‖W - V‖ ≤ e) :
    ∃ U : Matrix n n ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U * V = W ∧ ‖U - 1‖ ≤ 4 * e := by
  let M := transportMatrix V W
  exact closeIsometry_transport_of_polar hV hW he (Classical.choice (polarFactor_nonempty M))

end
end
end QuantumMachineLearning.Papers.MassiveData26
