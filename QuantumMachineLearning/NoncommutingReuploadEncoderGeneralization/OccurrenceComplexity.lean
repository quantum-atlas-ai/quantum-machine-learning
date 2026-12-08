module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.FourierScoreComplexity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Substituting trainable affine rows into occurrence-angle Fourier modes

The frequencies live in the formal angle coordinates. A training-selected
row matrix can tie arbitrary pairs of occurrences. Neither the Fourier
coefficients nor the rows have to be common to distinct score functions.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- Complex amplitudes with a signed integer frequency per upload occurrence. -/
public abbrev OccurrenceAtoms (m : ℕ) := List (ℂ × (Fin m → ℤ))

/-- Absolute frequency degree, as a real number in the exponential weight. -/
@[expose] public noncomputable def occurrenceDegree {m : ℕ} (ν : Fin m → ℤ) : ℝ :=
  ∑ j, |(ν j : ℝ)|

/-- Exponential Fourier mass before tying the encoder weights. -/
@[expose] public noncomputable def occurrenceMass {m : ℕ} (t : ℝ) (p : OccurrenceAtoms m) : ℝ :=
  (p.map fun a => ‖a.1‖ * Real.exp (t * occurrenceDegree a.2)).sum

/-- The scalar measured expectation in symbolic angle coordinates. -/
@[expose] public noncomputable def occurrenceScore {m : ℕ} (p : OccurrenceAtoms m)
    (z : Fin m → ℝ) : ℝ :=
  ((p.map fun a => a.1 * rotationPhase (∑ j, (a.2 j : ℝ) * z j)).sum).re

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Each integer frequency pulls back through the same trained affine encoder.
Contributions from its biases are pure phases. -/
@[expose] public noncomputable def affineAtoms {m : ℕ} (p : OccurrenceAtoms m)
    (w : Fin m → E) (b : Fin m → ℝ) : FourierAtoms E :=
  p.map fun a => (a.1 * rotationPhase (∑ j, (a.2 j : ℝ)*b j), ∑ j, (a.2 j : ℝ) • w j)

/-- The pullback agrees with the original symbolic score for every input. -/
public theorem affineAtoms_eval {m : ℕ} (p : OccurrenceAtoms m) (w : Fin m → E)
    (b : Fin m → ℝ) (x : E) :
    (evalFourier (affineAtoms p w b) x).re =
      occurrenceScore p (fun j => inner ℝ (w j) x + b j) := by
  have h (ν : Fin m → ℤ) : (∑ j, (ν j : ℝ)*b j) + inner ℝ (∑ j, (ν j : ℝ) • w j) x =
      ∑ j, (ν j : ℝ)*(inner ℝ (w j) x + b j) := by
    simp only [sum_inner, real_inner_smul_left, mul_add, Finset.sum_add_distrib]
    exact add_comm _ _
  unfold evalFourier affineAtoms occurrenceScore
  congr 1
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  change (a.1 * rotationPhase _) * rotationPhase _ = a.1 * rotationPhase _
  have hadd (u v : ℝ) : rotationPhase (u+v) = rotationPhase u * rotationPhase v := by
    simp only [rotationPhase, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [mul_assoc, ← hadd, h]

/-- Training each row inside a radius-r Euclidean ball moves any degree-d
frequency by norm at most r*d. Arbitrary biases leave its mass unchanged. -/
public theorem affineAtoms_mass {m : ℕ} (p : OccurrenceAtoms m) (w : Fin m → E)
    (b : Fin m → ℝ) {R r : ℝ} (hR : 0 ≤ R) (hw : ∀ j, ‖w j‖ ≤ r) :
    fourierMass R (affineAtoms p w b) ≤ occurrenceMass (R*r) p := by
  have hf (ν : Fin m → ℤ) : ‖∑ j, (ν j : ℝ) • w j‖ ≤ r * occurrenceDegree ν := by
    calc
      _ ≤ ∑ j, ‖(ν j : ℝ) • w j‖ := norm_sum_le _ _
      _ ≤ ∑ j, |(ν j : ℝ)| * r := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm, occurrenceDegree]
  induction p with
  | nil => simp [affineAtoms, fourierMass, occurrenceMass]
  | cons a p ih =>
    change ‖a.1 * rotationPhase _‖ * Real.exp _ + fourierMass R (affineAtoms p w b) ≤
      ‖a.1‖ * Real.exp _ + occurrenceMass (R*r) p
    have hu (z : ℝ) : ‖rotationPhase z‖ = 1 := by simp [rotationPhase, Complex.norm_exp, Complex.mul_re]
    rw [norm_mul, hu, mul_one, mul_assoc R r]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hf a.2) hR)) (norm_nonneg _)) ih

/-- Uniform signed complexity of jointly trained arbitrary symbolic scores and
affine encoding rows on every nonempty deterministic unit-ball sample. -/
public theorem empiricalSignedComplexity_occurrence_le {ι : Type*} [Fintype ι]
    {n m : ℕ} (hn : 0 < n) {R r A : ℝ} (hR : 1 < R) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (x : Fin n → EuclideanSpace ℝ ι) (hx : ∀ i, ‖x i‖ ≤ 1) :
    empiricalSignedComplexity
      {f | ∃ (p : OccurrenceAtoms m) (w : Fin m → EuclideanSpace ℝ ι) (b : Fin m → ℝ),
        occurrenceMass (R*r) p ≤ A ∧ (∀ j, ‖w j‖ ≤ r) ∧
        f = fun y => occurrenceScore p (fun j => inner ℝ (w j) y + b j)} x ≤
      A * Real.sqrt ((1 - R⁻¹ ^ 2)⁻¹) / Real.sqrt n := by
  apply empiricalSignedComplexity_fourier_le hn hR hA
  · refine ⟨_, [], 0, 0, ?_, ?_, rfl⟩
    · simpa [occurrenceMass] using hA
    · simpa using fun _ : Fin m => hr
  · exact hx
  · rintro f ⟨p, w, b, hp, hw, rfl⟩
    exact ⟨affineAtoms p w b, (affineAtoms_mass p w b (zero_le_one.trans hR.le) hw).trans hp,
      fun i => (affineAtoms_eval p w b (x i)).symm⟩

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
