module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ControlledFourier
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedScoreComplexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# From Fourier mass to the signed complexity of the actual score class

The common feature consists of the coordinate tensor powers of the input
with geometric scaling. The atom coefficients use the exponential Taylor
series. This realizes the paper's representation in mathlib's `lp` space.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι]

/-- The degree-\(k\) coordinate tensor space over a finite input index. -/
abbrev TensorCoordinates (ι : Type*) (k : ℕ) := EuclideanSpace ℂ (Fin k → ι)

/-- The common Hilbert feature space contains one tensor space per degree. -/
noncomputable abbrev FourierFeatureSpace (ι : Type*) [Fintype ι] := lp (TensorCoordinates ι) 2

/-- Coordinates of the pure tensor power, including the constant at degree zero. -/
noncomputable def tensorCoordinates (k : ℕ) (x : EuclideanSpace ℝ ι) :
    TensorCoordinates ι k :=
  WithLp.toLp 2 (fun word : Fin k → ι => ∏ j, ((x (word j) : ℝ) : ℂ))

/-- The pairing of two coordinate tensor powers is the corresponding power of
their original Euclidean pairing. -/
theorem tensorCoordinates_inner (k : ℕ) (x y : EuclideanSpace ℝ ι) :
    inner ℂ (tensorCoordinates k x) (tensorCoordinates k y) = (inner ℝ x y : ℂ) ^ k := by
  classical
  rw [tensorCoordinates, tensorCoordinates, EuclideanSpace.inner_toLp_toLp,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, star_trivial, star_prod, Complex.star_def,
    Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin k) a => (↑(y a) : ℂ) * ↑(x a))]
  simp

/-- The tensor power preserves the expected power of the Euclidean norm. -/
theorem norm_tensorCoordinates (k : ℕ) (x : EuclideanSpace ℝ ι) :
    ‖tensorCoordinates k x‖ = ‖x‖ ^ k := by
  have h := tensorCoordinates_inner k x x
  rw [real_inner_self_eq_norm_sq, ← Complex.ofReal_pow] at h
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h]
  change Real.sqrt ((‖x‖ ^ 2) ^ k) = ‖x‖ ^ k
  rw [← pow_mul, Nat.mul_comm 2 k, pow_mul, Real.sqrt_sq (by positivity)]

/-- Degree components of the common input feature. -/
noncomputable def inputFeaturePart (R : ℝ) (x : EuclideanSpace ℝ ι) (k : ℕ) :
    TensorCoordinates ι k :=
  ((R⁻¹ ^ k : ℝ) : ℂ) • tensorCoordinates k x

/-- Degree components of the Taylor coefficient for one Fourier atom. -/
noncomputable def frequencyPart (R : ℝ) (w : EuclideanSpace ℝ ι) (k : ℕ) :
    TensorCoordinates ι k :=
  ((↑R * Complex.I) ^ k / (k.factorial : ℂ)) • tensorCoordinates k w

/-- The norm of a degree component of the input feature is geometrically scaled. -/
theorem norm_inputFeaturePart {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖inputFeaturePart R x k‖ = (R⁻¹ * ‖x‖) ^ k := by
  simp [inputFeaturePart, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hR, norm_tensorCoordinates, mul_pow]

/-- The norm of a frequency component is a term in a scalar exponential series. -/
theorem norm_frequencyPart {R : ℝ} (hR : 0 ≤ R) (w : EuclideanSpace ℝ ι) (k : ℕ) :
    ‖frequencyPart R w k‖ = (R * ‖w‖) ^ k / (k.factorial : ℝ) := by
  simp [frequencyPart, norm_smul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hR, norm_tensorCoordinates, mul_pow]
  ring

/-- The sum of the norms of the frequency components equals the exponential weight. -/
theorem frequency_norm_hasSum {R : ℝ} (hR : 0 ≤ R) (w : EuclideanSpace ℝ ι) :
    HasSum (fun k => ‖frequencyPart R w k‖) (Real.exp (R * ‖w‖)) := by
  simp only [norm_frequencyPart hR]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (NormedSpace.expSeries_div_summable (R * ‖w‖)).hasSum

/-- The coefficient of one plane wave belongs to the common Hilbert space. -/
noncomputable def frequencyFeature {R : ℝ} (hR : 0 ≤ R) (w : EuclideanSpace ℝ ι) :
    FourierFeatureSpace ι :=
  ⟨frequencyPart R w, Memℓp.of_exponent_ge
    (memℓp_gen (p := 1) (by simpa using (frequency_norm_hasSum hR w).summable))
    (by norm_num)⟩

/-- The feature of a point in the unit ball belongs to the same Hilbert space. -/
noncomputable def inputFeature {R : ℝ} (hR : 1 < R) (x : EuclideanSpace ℝ ι)
    (hx : ‖x‖ ≤ 1) : FourierFeatureSpace ι :=
  ⟨inputFeaturePart R x, memℓp_gen (by
    have hinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
    have hxR : R⁻¹ * ‖x‖ < 1 := (mul_le_of_le_one_right (by positivity) hx).trans_lt hinv
    have hq : (R⁻¹ * ‖x‖) ^ 2 < 1 := pow_lt_one₀ (by positivity) hxR (by decide)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two,
      norm_inputFeaturePart (zero_le_one.trans hR.le)]
    convert summable_geometric_of_lt_one (by positivity) hq using 1
    funext k
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul])⟩

/-- The coefficient vector of a plane wave has norm at most its exponential weight. -/
theorem norm_frequencyFeature {R : ℝ} (hR : 0 ≤ R) (w : EuclideanSpace ℝ ι) :
    ‖frequencyFeature hR w‖ ≤ Real.exp (R * ‖w‖) := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (Real.exp_nonneg _)
  intro s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  change (∑ k ∈ s, ‖frequencyPart R w k‖ ^ 2) ≤ Real.exp (R * ‖w‖) ^ 2
  calc
    _ ≤ (∑ k ∈ s, ‖frequencyPart R w k‖) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      rw [← (frequency_norm_hasSum hR w).tsum_eq]
      exact (frequency_norm_hasSum hR w).summable.sum_le_tsum s fun _ _ => norm_nonneg _

/-- Every unit-ball input has feature norm bounded by the same geometric constant. -/
theorem norm_inputFeature {R : ℝ} (hR : 1 < R) (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ 1) :
    ‖inputFeature hR x hx‖ ≤ Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR.le
  have hinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hsq : R⁻¹ ^ 2 < 1 := pow_lt_one₀ (by positivity) hinv (by decide)
  have hs : Summable (fun k : ℕ => (R⁻¹ ^ 2) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hsq
  have hC : 0 ≤ (1 - R⁻¹ ^ 2)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hsq.le)
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (Real.sqrt_nonneg _)
  intro s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sq_sqrt hC]
  change (∑ k ∈ s, ‖inputFeaturePart R x k‖ ^ 2) ≤ _
  calc
    _ ≤ ∑ k ∈ s, (R⁻¹ ^ 2) ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_inputFeaturePart hR₀]
      calc
        _ = ((R⁻¹ * ‖x‖) ^ 2) ^ k := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
        _ ≤ _ := by
          gcongr
          exact mul_le_of_le_one_right (by positivity) hx
    _ ≤ _ := by
      rw [← tsum_geometric_of_lt_one (by positivity) hsq]
      exact hs.sum_le_tsum s (fun _ _ => by positivity)

/-- The common input feature pairs with a frequency feature to give the exact plane wave. -/
theorem inner_input_frequency {R : ℝ} (hR : 1 < R) (x w : EuclideanSpace ℝ ι)
    (hx : ‖x‖ ≤ 1) :
    inner ℂ (inputFeature hR x hx) (frequencyFeature (zero_le_one.trans hR.le) w) =
      rotationPhase (inner ℝ w x) := by
  rw [lp.inner_eq_tsum, rotationPhase, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  apply tsum_congr
  intro k
  change inner ℂ (inputFeaturePart R x k) (frequencyPart R w k) = _
  rw [inputFeaturePart, frequencyPart, inner_smul_left, inner_smul_right, tensorCoordinates_inner,
    real_inner_comm x w]
  rw [Complex.conj_ofReal]
  simp only [Complex.ofReal_pow, Complex.ofReal_inv]
  have hn : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans hR))
  field_simp [hn]
  ring_nf
  rw [← mul_pow, mul_inv_cancel₀ hn, one_pow, one_mul]

/-- The Fourier coefficients combine the frequency features in their common Hilbert space. -/
noncomputable def atomsFeature {R : ℝ} (hR : 0 ≤ R) (p : FourierAtoms (EuclideanSpace ℝ ι)) :
    FourierFeatureSpace ι :=
  (p.map fun a => a.1 • frequencyFeature hR a.2).sum

/-- The norm of the combined coefficient vector is bounded by the Fourier mass. -/
theorem norm_atomsFeature {R : ℝ} (hR : 0 ≤ R) (p : FourierAtoms (EuclideanSpace ℝ ι)) :
    ‖atomsFeature hR p‖ ≤ fourierMass R p := by
  induction p with
  | nil => simp [atomsFeature, fourierMass]
  | cons a p ih =>
    simp only [atomsFeature, fourierMass, List.map_cons, List.sum_cons] at ih ⊢
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_frequencyFeature hR a.2) (norm_nonneg _)

/-- The pairing with the combined coefficient vector evaluates the entire finite expansion. -/
theorem inner_input_atoms {R : ℝ} (hR : 1 < R) (x : EuclideanSpace ℝ ι) (hx : ‖x‖ ≤ 1)
    (p : FourierAtoms (EuclideanSpace ℝ ι)) :
    inner ℂ (inputFeature hR x hx) (atomsFeature (zero_le_one.trans hR.le) p) =
      evalFourier p x := by
  induction p with
  | nil => simp [atomsFeature, evalFourier]
  | cons a p ih =>
    simp only [atomsFeature, evalFourier, List.map_cons, List.sum_cons] at ih ⊢
    rw [inner_add_right, inner_smul_right, inner_input_frequency hR x a.2 hx, ih]

/-- A uniform weighted plane-wave representation bounds the actual signed
complexity on any unit-ball record, including a class of paired differences. -/
public theorem empiricalSignedComplexity_fourier_le
    {n : ℕ} (hn : 0 < n) {R A : ℝ} (hR : 1 < R) (hA : 0 ≤ A)
    (scores : Set (EuclideanSpace ℝ ι → ℝ)) (hne : scores.Nonempty)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hrep : ∀ f ∈ scores, ∃ p : FourierAtoms (EuclideanSpace ℝ ι),
      fourierMass R p ≤ A ∧ ∀ i, f (x i) = (evalFourier p (x i)).re) :
    empiricalSignedComplexity scores x ≤ A * Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n := by
  let : InnerProductSpace ℝ (FourierFeatureSpace ι) := InnerProductSpace.complexToReal
  have hR₀ : 0 ≤ R := zero_le_one.trans hR.le
  apply empiricalSignedComplexity_le_of_feature hn scores hne x
    (fun i => inputFeature hR (x i) (hx i)) hA (Real.sqrt_nonneg _)
    (fun i => norm_inputFeature hR (x i) (hx i)) ?_
  intro f hf
  obtain ⟨p, hmass, heval⟩ := hrep f hf
  refine ⟨atomsFeature hR₀ p, (norm_atomsFeature hR₀ p).trans hmass, ?_⟩
  intro i
  rw [heval i]
  change _ = (inner ℂ (inputFeature hR (x i) (hx i)) (atomsFeature hR₀ p)).re
  rw [inner_input_atoms hR (x i) (hx i) p]

/-- The class fixes the number of controls and the common budgets while
allowing the target rotation, signed controlled angles, Euclidean weights
and the affine head to vary jointly. -/
@[expose] public def coupledScoreClass (ι : Type*) [Fintype ι] (m : ℕ) (r Λ : ℝ) :
    Set (EuclideanSpace ℝ ι → ℝ) :=
  { f | ∃ (targetGate : ℝ) (targetWeight : EuclideanSpace ℝ ι)
      (controls : List (ControlledRotation (EuclideanSpace ℝ ι))) (slope bias : ℝ),
    |targetGate| ≤ r ∧ ‖targetWeight‖ ≤ r ∧ controls.length = m ∧
    (∀ c ∈ controls, ‖c.1‖ ≤ r) ∧ couplingMass controls ≤ Λ ∧
    slope ∈ Set.Icc (1 / 2) 1 ∧ bias ∈ Set.Icc (-(1 / 4)) (1 / 4) ∧
    f = controlledRotationScore (Real.pi / 4) targetGate targetWeight controls slope bias }

/-- A width- and dimension-independent bound for the signed empirical
complexity of the controlled-rotation and affine-head class on every
deterministic unit-ball sample. -/
public theorem empiricalSignedComplexity_coupledScore_le
    {n m : ℕ} (hn : 0 < n) {r Λ R : ℝ} (hr : 0 ≤ r) (hΛ : 0 ≤ Λ) (hR : 1 < R)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1) :
    empiricalSignedComplexity (coupledScoreClass ι m r Λ) x ≤
      (1 / 4 + Real.exp (R * r) * Real.exp (Real.exp (R * r) * Λ / 2)) *
        Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n := by
  let : InnerProductSpace ℝ (FourierFeatureSpace ι) :=
    InnerProductSpace.complexToReal
  have hR₀ : 0 ≤ R := zero_le_one.trans hR.le
  have hne : (coupledScoreClass ι m r Λ).Nonempty := by
    let controls := List.replicate m ((0 : EuclideanSpace ℝ ι), (0 : ℝ))
    refine ⟨_, 0, 0, controls, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simpa using hr
    · simpa using hr
    · simp [controls]
    · rintro c hc
      have h : c = ((0 : EuclideanSpace ℝ ι), (0 : ℝ)) := List.eq_of_mem_replicate hc
      simpa [h] using hr
    · simpa [couplingMass, controls, List.map_replicate] using hΛ
    · norm_num
    · norm_num
  refine empiricalSignedComplexity_le_of_feature hn _ hne x
    (fun i => inputFeature hR (x i) (hx i)) (by positivity) (Real.sqrt_nonneg _)
    (fun i => norm_inputFeature hR (x i) (hx i)) ?_
  rintro f ⟨a, w, controls, slope, bias, _, hw, _, hc, hΛ', hs, hb, rfl⟩
  obtain ⟨p, hEval, hMass⟩ := controlledRotationScore_fourier hR₀ (Real.pi / 4) a w hw
    controls hc slope bias
  refine ⟨atomsFeature hR₀ p, (norm_atomsFeature hR₀ p).trans (hMass.trans ?_), ?_⟩
  · have hb' : |bias| ≤ 1 / 4 := abs_le.mpr hb
    have hs' : |slope| ≤ 1 := (abs_of_nonneg (by linarith [hs.1])).trans_le hs.2
    calc
      _ ≤ 1 / 4 + 1 * Real.exp (R * r) * Real.exp (Real.exp (R * r) * Λ / 2) := by
        gcongr
      _ = _ := by rw [one_mul]
  · intro i
    rw [hEval]
    change _ = (inner ℂ (inputFeature hR (x i) (hx i)) (atomsFeature hR₀ p)).re
    rw [inner_input_atoms hR (x i) (hx i) p]

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
