module

public import Qatlib.Concepts.BlockEncoding.LCU
public import Qatlib.Foundations.PhaseGeometry.PhaseTaylor
import Qatlib.Foundations.PureStateMath.Qubit
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Exact sine encoding from the forward and inverse phase queries

After (372) of arXiv:2604.07639v2, select on the data register the inverse
phase on the false branch and the forward phase on the true branch. The two
preparation frames give the coefficients `I/2` and `-I/2` respectively.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.Execution.WorkspaceCP (ProjectedUnitaryEncoding)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase norm_phase)
open Qatlib.Concepts.BlockEncoding.LCU
  (lcuBilinearMatrix lcuBilinearMatrix_eq_sum lcuBilinear_projectedUnitaryEncoding
    prepareLift select)
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable section
@[expose] public section

/-- The norm-one frames use equal branch magnitudes. -/
def stateSketchSinePreparationScale : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- The equal-superposition amplitude on each selection branch. -/
def stateSketchSineLeftAmplitude : Bool → ℂ := fun _ => stateSketchSinePreparationScale

/-- The branch amplitudes implementing the signed sine combination. -/
def stateSketchSineRightAmplitude : Bool → ℂ
  | false => Complex.I * stateSketchSinePreparationScale
  | true => -(Complex.I * stateSketchSinePreparationScale)

/-- The inverse and forward diagonal phases selected on the two branches. -/
def stateSketchSineSelection (a : α → ℝ) : Bool → Matrix α α ℂ
  | false => diagonal fun i => phase (-a i)
  | true => diagonal fun i => phase (a i)

/-- The frame for preparing the equal superposition. -/
def stateSketchSineLeftFrame : Matrix (Bool × α) α ℂ :=
  prepareLift stateSketchSineLeftAmplitude

/-- The frame for preparing the equal superposition with relative sign and phase. -/
def stateSketchSineRightFrame : Matrix (Bool × α) α ℂ :=
  prepareLift stateSketchSineRightAmplitude

private theorem sum_sine_branches {R : Type*} [AddCommMonoid R] (g : Bool → R) :
    (∑ b, g b) = g false + g true := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by
    ext b
    cases b <;> simp
  rw [hu, Finset.sum_insert (by simp), Finset.sum_singleton]

private theorem sine_scale_star_mul_self :
    star stateSketchSinePreparationScale * stateSketchSinePreparationScale = 1 / 2 := by
  have h : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  calc
    star stateSketchSinePreparationScale * stateSketchSinePreparationScale =
        (((1 / Real.sqrt 2 : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp [stateSketchSinePreparationScale, pow_two]
    _ = 1 / 2 := by rw [h]; norm_num

private theorem sine_right_star_mul_self (b : Bool) :
    star (stateSketchSineRightAmplitude b) * stateSketchSineRightAmplitude b = 1 / 2 := by
  have hi : star Complex.I * Complex.I = 1 := by
    simp
  have hj : star (Complex.I * stateSketchSinePreparationScale) *
      (Complex.I * stateSketchSinePreparationScale) = 1 / 2 := by
    calc
      star (Complex.I * stateSketchSinePreparationScale) * (Complex.I * stateSketchSinePreparationScale) =
          (star Complex.I * Complex.I) * (star stateSketchSinePreparationScale * stateSketchSinePreparationScale) := by
        rw [star_mul]
        ring
      _ = 1 / 2 := by rw [hi, sine_scale_star_mul_self, one_mul]
  cases b
  · exact hj
  · simpa only [stateSketchSineRightAmplitude, star_neg, neg_mul_neg] using hj

private def sineCoefficient : Bool → ℂ
  | false => Complex.I / 2
  | true => -(Complex.I / 2)

private theorem sine_amplitude_product (b : Bool) :
    star (stateSketchSineLeftAmplitude b) * stateSketchSineRightAmplitude b = sineCoefficient b := by
  have h : star stateSketchSinePreparationScale * (Complex.I * stateSketchSinePreparationScale) = Complex.I / 2 := by
    calc
      star stateSketchSinePreparationScale * (Complex.I * stateSketchSinePreparationScale) =
          Complex.I * (star stateSketchSinePreparationScale * stateSketchSinePreparationScale) := by ring
      _ = Complex.I / 2 := by rw [sine_scale_star_mul_self]; ring
  cases b
  · exact h
  · simpa only [stateSketchSineLeftAmplitude, stateSketchSineRightAmplitude, sineCoefficient, mul_neg] using
      congrArg Neg.neg h

private theorem sine_phase_combination (x : ℝ) :
    (Complex.I / 2) * phase (-x) + (-(Complex.I / 2)) * phase x =
      (Real.sin x : ℂ) := by
  simp only [phase, Complex.ofReal_neg, Complex.ofReal_sin, Complex.sin]
  rw [mul_comm Complex.I (-(x : ℂ)), mul_comm Complex.I (x : ℂ)]
  ring

omit [Fintype α] in
private theorem sine_lcu_eq_diagonal (a : α → ℝ) :
    lcuBilinearMatrix stateSketchSineLeftAmplitude stateSketchSineRightAmplitude (stateSketchSineSelection a) =
      (diagonal fun i => (Real.sin (a i) : ℂ)) := by
  rw [lcuBilinearMatrix_eq_sum _ _ _ _ sine_amplitude_product, sum_sine_branches]
  ext i j
  change (Complex.I / 2) • (diagonal fun q => phase (-a q)) i j +
    (-(Complex.I / 2)) • (diagonal fun q => phase (a q)) i j =
      (diagonal fun q => (Real.sin (a q) : ℂ)) i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, smul_eq_mul]
    exact sine_phase_combination (a i)
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The sine diagonal is the exact compression of phase selection between the two frames. -/
theorem stateSketchSine_projectedUnitaryEncoding (a : α → ℝ) :
    ProjectedUnitaryEncoding
      (diagonal fun i => (Real.sin (a i) : ℂ))
      (select (stateSketchSineSelection a))
      stateSketchSineLeftFrame stateSketchSineRightFrame := by
  have hleft : ∑ b, star (stateSketchSineLeftAmplitude b) * stateSketchSineLeftAmplitude b = 1 := by
    rw [sum_sine_branches]
    change star stateSketchSinePreparationScale * stateSketchSinePreparationScale +
      star stateSketchSinePreparationScale * stateSketchSinePreparationScale = 1
    rw [sine_scale_star_mul_self]
    norm_num
  have hright : ∑ b, star (stateSketchSineRightAmplitude b) * stateSketchSineRightAmplitude b = 1 := by
    rw [sum_sine_branches, sine_right_star_mul_self, sine_right_star_mul_self]
    norm_num
  have hselect : ∀ b, stateSketchSineSelection a b ∈ Matrix.unitaryGroup α ℂ := by
    intro b
    cases b
    · exact Qatlib.Foundations.PureStateMath.diagonal_mem_unitaryGroup _ fun i => norm_phase (-a i)
    · exact Qatlib.Foundations.PureStateMath.diagonal_mem_unitaryGroup _ fun i => norm_phase (a i)
  have h := lcuBilinear_projectedUnitaryEncoding
    stateSketchSineLeftAmplitude stateSketchSineRightAmplitude (stateSketchSineSelection a) hleft hright hselect
  rwa [sine_lcu_eq_diagonal a] at h

/-- The selection matrix is one positively controlled forward query and one negatively
controlled inverse query on the same control bit. -/
theorem stateSketchSine_select_eq_controlled_phases (a : α → ℝ) :
    select (stateSketchSineSelection a) =
      (diagonal fun p : Bool × α => phase (if p.1 then a p.2 else 0)) *
      (diagonal fun p : Bool × α => phase (if p.1 then 0 else -a p.2)) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext ⟨b, i⟩ ⟨c, j⟩
  by_cases hbc : b = c
  · subst c
    by_cases hij : i = j
    · subst j
      cases b <;> simp [select, stateSketchSineSelection]
    · have hp : (b, i) ≠ (b, j) := fun h => hij (congrArg Prod.snd h)
      rw [Matrix.diagonal_apply_ne _ hp]
      simp only [select, Matrix.of_apply, ite_true]
      cases b <;> exact Matrix.diagonal_apply_ne _ hij
  · have hp : (b, i) ≠ (c, j) := fun h => hbc (congrArg Prod.fst h)
    rw [Matrix.diagonal_apply_ne _ hp]
    simp [select, hbc]

end
end
end QuantumMachineLearning.Papers.MassiveData26
