module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchInteractionScale
public import Qatlib.Foundations.PureStateMath.Qubit

/-!
# The normalized diagonal target and heralded state in D.25

Equation (372) uses the signed normalized Walsh transform together with the
actual squared-norm estimate. On the flattening and norm-estimation event the
diagonal is a contraction. Its half, applied to the uniform state, gives the
state and success weight in (374) and (375).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube boolSign)
open Qatlib.Foundations.PureStateMath (Normalized Uniform)
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- The entries of the diagonal in (372) before application of the phase. -/
def stateSketchPreparationAngle (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (B ell : ℝ) : Fin (2 ^ n) → ℝ :=
  fun i => Real.sqrt ((2 : ℝ) ^ n / (4 * B * ell)) * stateSketchSignedHadamard n b x i

/-- The exact diagonal matrix to encode in D.25. -/
def stateSketchPreparationDiagonal (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (B ell : ℝ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diagonal fun i => (stateSketchPreparationAngle n b x B ell i : ℂ)

/-- The normalized signed Walsh amplitudes whose preparation is heralded. -/
def stateSketchNormalizedWalsh (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) : Fin (2 ^ n) → ℂ :=
  fun i => ((stateSketchSignedHadamard n b x i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ)

/-- The normalized diagonal entries are the angles of the original phase query. -/
theorem state_sketch_preparation_angle_eq (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) {B ell : ℝ} (hB : 0 < B)
    (i : Fin (2 ^ n)) :
    stateSketchPreparationAngle n b x B ell i =
      stateSketchInteractionTime n B ell / Real.sqrt ((2 : ℝ) ^ n) *
        stateSketchSignedHadamard n b x i := by
  have hN : 0 < (2 : ℝ) ^ n := by positivity
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.2 hN
  rw [stateSketchPreparationAngle, stateSketchInteractionTime, ite_eq_right hB.ne',
    Real.sqrt_div hN.le]
  congr 1
  rw [div_div, mul_comm (Real.sqrt (4 * B * ell)), ← div_div]
  have h : (2 : ℝ) ^ n / Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt ((2 : ℝ) ^ n) :=
    (div_eq_iff hs.ne').2 (Real.mul_self_sqrt hN.le).symm
  rw [h]

/-- The flattening threshold and lower norm estimate imply the norm bound (370). -/
theorem state_sketch_preparation_angle_abs_le_one (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) {B ell : ℝ}
    (hb : 0 < ∑ j, b j ^ 2) (hB : (∑ j, b j ^ 2) / 2 ≤ B) (hell : 0 < ell)
    (i : Fin (2 ^ n)) (hflat : |stateSketchSignedHadamard n b x i| ≤
      Real.sqrt (2 * ell * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n))) :
    |stateSketchPreparationAngle n b x B ell i| ≤ 1 := by
  let N : ℝ := (2 : ℝ) ^ n
  let s : ℝ := ∑ j, b j ^ 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < s := hb
  have hB' : s / 2 ≤ B := hB
  have hpos : 0 < B := by linarith
  have hden : 0 < 4 * B * ell := by positivity
  have hflatSq : (stateSketchSignedHadamard n b x i) ^ 2 ≤ 2 * ell * (s / N) := by
    have h := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).2 hflat
    rw [sq_abs, Real.sq_sqrt (by positivity)] at h
    exact h
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  dsimp only [stateSketchPreparationAngle]
  change |Real.sqrt (N / (4 * B * ell)) * stateSketchSignedHadamard n b x i| ^ 2 ≤ 1 ^ 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), one_pow]
  calc
    N / (4 * B * ell) * stateSketchSignedHadamard n b x i ^ 2 ≤
        N / (4 * B * ell) * (2 * ell * (s / N)) :=
      mul_le_mul_of_nonneg_left hflatSq (by positivity)
    _ = (2 * ell * s) / (4 * B * ell) := by
      field_simp [hN.ne', hden.ne']
    _ ≤ 1 := by
      apply (div_le_iff₀ hden).2
      have hm := mul_le_mul_of_nonneg_right (show s ≤ 2 * B by linarith) hell.le
      nlinarith

/-- The matrix in (372) is a contraction on the joint success event. -/
theorem state_sketch_preparation_diagonal_norm_le_one (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) {B ell : ℝ}
    (hb : 0 < ∑ j, b j ^ 2) (hB : (∑ j, b j ^ 2) / 2 ≤ B) (hell : 0 < ell)
    (hflat : ∀ i, |stateSketchSignedHadamard n b x i| ≤
      Real.sqrt (2 * ell * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n))) :
    ‖stateSketchPreparationDiagonal n b x B ell‖ ≤ 1 := by
  rw [stateSketchPreparationDiagonal, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact state_sketch_preparation_angle_abs_le_one n b x hb hB hell i (hflat i)

/-- The heralded signed Walsh vector has unit norm. -/
theorem state_sketch_normalized_walsh (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (hb : 0 < ∑ j, b j ^ 2) :
    Normalized (stateSketchNormalizedWalsh n b x) := by
  unfold Normalized stateSketchNormalizedWalsh
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hb.le]
  rw [← Finset.sum_div, state_sketch_hadamard_norm_sq, div_self hb.ne']

/-- The inverse Walsh matrix followed by the same signs decodes the heralded amplitudes. -/
theorem state_sketch_decode_normalized_walsh (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) :
    (diagonal (fun i => (boolSign (x i) : ℂ))) *ᵥ
        (((forrelationHadamard n)ᵀ).map Complex.ofReal *ᵥ stateSketchNormalizedWalsh n b x) =
      (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ)) := by
  let H := forrelationHadamard n
  let y (i : Fin (2 ^ n)) := boolSign (x i) * b i
  let s := Real.sqrt (∑ j, b j ^ 2)
  have hy : Hᵀ *ᵥ (H *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, forrelationHadamard_orthogonal, Matrix.one_mulVec]
  have hscaled : Hᵀ *ᵥ (fun i => (H *ᵥ y) i / s) = (fun i => y i / s) := by
    simp only [div_eq_inv_mul]
    change Hᵀ *ᵥ (s⁻¹ • (H *ᵥ y)) = s⁻¹ • y
    rw [Matrix.mulVec_smul, hy]
  funext i
  rw [Matrix.mulVec_diagonal]
  have hcomplex := RingHom.map_mulVec Complex.ofRealHom Hᵀ
    (fun j => (H *ᵥ y) j / s) i
  change ((Hᵀ *ᵥ (fun j => (H *ᵥ y) j / s)) i : ℂ) =
    (Hᵀ.map Complex.ofReal *ᵥ (Complex.ofReal ∘ fun j => (H *ᵥ y) j / s)) i at hcomplex
  change ((boolSign (x i) : ℝ) : ℂ) *
    (Hᵀ.map Complex.ofReal *ᵥ (Complex.ofReal ∘ fun j => (H *ᵥ y) j / s)) i =
      ((b i / s : ℝ) : ℂ)
  rw [← hcomplex, hscaled, ← Complex.ofReal_mul]
  congr 1
  dsimp only [y]
  cases x i <;> simp [boolSign, neg_div]

/-- Applying the exact half-diagonal block to the uniform input gives (374). -/
theorem state_sketch_preparation_half_diagonal_apply (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) {B ell : ℝ}
    (hb : 0 < ∑ j, b j ^ 2) (hB : 0 < B) (hell : 0 < ell) :
    ((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell) *ᵥ (Uniform (Fin (2 ^ n))) =
      ((Real.sqrt (∑ j, b j ^ 2) / (2 * Real.sqrt (4 * B * ell)) : ℝ) : ℂ) •
        stateSketchNormalizedWalsh n b x := by
  have hN : 0 < (2 : ℝ) ^ n := by positivity
  have hs : 0 < Real.sqrt (∑ j, b j ^ 2) := Real.sqrt_pos.2 hb
  have hN' : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.2 hN
  have hd : 0 < Real.sqrt (4 * B * ell) := Real.sqrt_pos.2 (by positivity)
  funext i
  rw [stateSketchPreparationDiagonal, ← Matrix.diagonal_smul, Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, Uniform, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    stateSketchNormalizedWalsh, stateSketchPreparationAngle, Real.sqrt_div hN.le]
  push_cast
  field_simp [hs.ne', hN'.ne', hd.ne']

/-- The heralding probability of the exact half-diagonal block is (375). -/
theorem state_sketch_preparation_success_probability (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) {B ell : ℝ}
    (hb : 0 < ∑ j, b j ^ 2) (hB : 0 < B) (hell : 0 < ell) :
    (∑ i, ‖(((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell) *ᵥ
      (Uniform (Fin (2 ^ n)))) i‖ ^ 2) = (∑ j, b j ^ 2) / (16 * B * ell) := by
  rw [state_sketch_preparation_half_diagonal_apply n b x hb hB hell]
  simp_rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
  rw [← Finset.mul_sum, state_sketch_normalized_walsh n b x hb, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt hb.le, Real.sq_sqrt (by positivity)]
  ring

/-- Bounds from the preprocessing event give a known initial success-probability floor. -/
theorem state_sketch_preparation_success_probability_bounds (n : ℕ)
    (b : Fin (2 ^ n) → ℝ) {B ell : ℝ} (hb : 0 < ∑ j, b j ^ 2) (hell : 0 < ell)
    (hlo : (∑ j, b j ^ 2) / 2 ≤ B) (hhi : B ≤ 3 * (∑ j, b j ^ 2) / 2) :
    1 / (24 * ell) ≤ (∑ j, b j ^ 2) / (16 * B * ell) ∧
      (∑ j, b j ^ 2) / (16 * B * ell) ≤ 1 / (8 * ell) := by
  let s : ℝ := ∑ j, b j ^ 2
  have hs : 0 < s := hb
  have hB : 0 < B := by change s / 2 ≤ B at hlo; linarith
  change 1 / (24 * ell) ≤ s / (16 * B * ell) ∧ s / (16 * B * ell) ≤ 1 / (8 * ell)
  have h₁ : 0 < 24 * ell := by positivity
  have h₂ : 0 < 16 * B * ell := by positivity
  have h₃ : 0 < 8 * ell := by positivity
  constructor
  · apply (div_le_div_iff₀ h₁ h₂).2
    nlinarith [mul_le_mul_of_nonneg_right hhi hell.le]
  · apply (div_le_div_iff₀ h₂ h₃).2
    nlinarith [mul_le_mul_of_nonneg_right hlo hell.le]

end
end
end QuantumMachineLearning.Papers.MassiveData26
