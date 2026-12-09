module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchControlledPhase
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSampledSineWord
public import Mathlib.Logic.Equiv.Bool

/-!

# Single-control phase interface for sampled sine primitives

Each chronological sine primitive is one controlled diagonal phase on the
data register, lifted through the two inert outer registers of the CPP
compiler. The control basis is selected by the XOR of the adjoint and
chronological-position flags: `second = false` uses the negative phase and
`second = true` uses the positive phase. In particular, no second control
bit is introduced by the lift.

The positive branch (`adjoint = false`, `second = true`) agrees with the
existing `Fin (2 * N)` controlled-angle ordering. Thus an angle produced by
the controlled phase budget can be substituted directly for `a`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open scoped Kronecker
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)

noncomputable section
@[expose] public section

/-- The signed angle of one sampled sine primitive at a Boolean control and
data basis state. The active control value is the XOR of the adjoint and
chronological-position flags. -/
def sampledSineSingleControlAngle {α : Type} (a : α → ℝ) (adjoint second : Bool)
    (p : Bool × α) : ℝ :=
  if p.1 = Bool.xor adjoint second then
    if second then a p.2 else -a p.2
  else 0

/-- The single controlled diagonal phase represented by a sampled sine
primitive before its CPP lift. -/
def sampledSineSingleControlPhase {α : Type} [DecidableEq α]
    (a : α → ℝ) (adjoint second : Bool) :
    Matrix (Bool × α) (Bool × α) ℂ :=
  diagonal fun p => phase (sampledSineSingleControlAngle a adjoint second p)

/-- Negating a real phase angle gives the complex-conjugate phase. -/
private theorem sampledSine_phase_neg_eq_star (t : ℝ) :
    phase (-t) = star (phase t) := by
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
    mul_neg, neg_mul]

/-- Both the positive and negative Boolean-control branches, including their
adjoints, are the same signed single-control diagonal. -/
theorem sampledSinePhaseBranch_eq_singleControl {α : Type} [DecidableEq α]
    (a : α → ℝ) (adjoint second : Bool) :
    (let F := diagonal (fun p : Bool × α => phase (if p.1 then a p.2 else 0))
     let B := diagonal (fun p : Bool × α => phase (if p.1 then 0 else -a p.2))
     if adjoint then (if second then Bᴴ else Fᴴ)
     else (if second then F else B)) =
      sampledSineSingleControlPhase a adjoint second := by
  cases adjoint <;> cases second <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, sampledSineSingleControlPhase,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_eq_diagonal_iff]
  all_goals
    rintro ⟨control, i⟩
    cases control <;> simp [sampledSineSingleControlAngle, ← sampledSine_phase_neg_eq_star]

/-- The existing ideal primitive is exactly one controlled diagonal phase
lifted through the family and compiler control registers. -/
theorem sampledSineIdealPrimitive_eq_singleControl {J α : Type}
    [DecidableEq J] [DecidableEq α] (a : α → ℝ) (adjoint second : Bool) :
    sampledSineIdealPrimitive (J := J) a adjoint second =
      sampledSineCPPLift (J := J) (sampledSineSingleControlPhase a adjoint second) := by
  unfold sampledSineIdealPrimitive
  dsimp only
  rw [sampledSinePhaseBranch_eq_singleControl]

/-- Taking the adjoint negates the angle of each primitive while preserving
its active control value. -/
theorem sampledSineIdealPrimitive_conjTranspose {J α : Type}
    [DecidableEq J] [DecidableEq α] (a : α → ℝ) (adjoint second : Bool) :
    (sampledSineIdealPrimitive (J := J) a adjoint second)ᴴ =
      sampledSineIdealPrimitive (J := J) (fun u => -a u) adjoint second := by
  simp only [sampledSineIdealPrimitive_eq_singleControl, sampledSineCPPLift,
    sampledSine_select_const_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  apply congrArg (fun V : Matrix (Bool × α) (Bool × α) ℂ =>
    (1 : Matrix J J ℂ) ⊗ₖ ((1 : Matrix Bool Bool ℂ) ⊗ₖ V))
  unfold sampledSineSingleControlPhase
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_eq_diagonal_iff]
  rintro ⟨control, i⟩
  cases adjoint <;> cases second <;> cases control <;>
    simp [sampledSineSingleControlAngle, ← sampledSine_phase_neg_eq_star]

/-- Boolean control and `Fin N` data coordinates in the existing
`Fin (2 * N)` controlled-angle ordering. -/
def sampledSineControlledIndexEquiv (N : ℕ) :
    Bool × Fin N ≃ Fin (2 * N) :=
  (Equiv.prodCongr finTwoEquiv.symm (Equiv.refl (Fin N))).trans finProdFinEquiv

/-- The positive sampled-sine branch has the same Boolean-basis angle as
the existing `Fin (2 * N)` controlled phase angle. -/
theorem sampledSineControlledPhaseAngle_eq_singleControlAngle {N : ℕ}
    (a : Fin N → ℝ) (control : Bool) (i : Fin N) :
    controlledPhaseAngle a (sampledSineControlledIndexEquiv N (control, i)) =
      sampledSineSingleControlAngle a false true (control, i) := by
  change controlledPhaseAngle a (finProdFinEquiv (finTwoEquiv.symm control, i)) = _
  unfold controlledPhaseAngle
  rw [Equiv.symm_apply_apply]
  cases control <;> rfl

/-- The inverse coordinate form of the controlled-angle identification can
be applied directly at any `Fin (2 * N)` index. -/
theorem sampledSineControlledPhaseAngle_eq_singleControlAngle_symm {N : ℕ}
    (a : Fin N → ℝ) (i : Fin (2 * N)) :
    controlledPhaseAngle a i =
      sampledSineSingleControlAngle a false true
        ((sampledSineControlledIndexEquiv N).symm i) := by
  have h := sampledSineControlledPhaseAngle_eq_singleControlAngle a
    ((sampledSineControlledIndexEquiv N).symm i).1
    ((sampledSineControlledIndexEquiv N).symm i).2
  change controlledPhaseAngle a
      ((sampledSineControlledIndexEquiv N) ((sampledSineControlledIndexEquiv N).symm i)) =
    sampledSineSingleControlAngle a false true ((sampledSineControlledIndexEquiv N).symm i) at h
  rwa [Equiv.apply_symm_apply] at h

/-- Reindexing the existing `Fin (2 * N)` controlled phase diagonal into
Boolean control coordinates gives the positive sampled-sine branch. -/
theorem sampledSineSingleControlPhase_eq_controlledPhaseDiagonal {N : ℕ}
    (a : Fin N → ℝ) :
    sampledSineSingleControlPhase a false true =
      Matrix.reindex (sampledSineControlledIndexEquiv N).symm
        (sampledSineControlledIndexEquiv N).symm
        (diagonal fun i : Fin (2 * N) => phase (controlledPhaseAngle a i)) := by
  unfold sampledSineSingleControlPhase
  ext p q
  by_cases hpq : p = q
  · subst q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.diagonal_apply_eq]
    obtain ⟨control, i⟩ := p
    rw [sampledSineControlledPhaseAngle_eq_singleControlAngle]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Matrix.diagonal_apply_ne _ hpq,
      Matrix.diagonal_apply_ne _ ((sampledSineControlledIndexEquiv N).injective.ne hpq)]

/-- The positive ideal primitive is the lifted existing controlled phase
diagonal, expressed in Boolean control coordinates. -/
theorem sampledSineIdealPrimitive_eq_controlledPhaseDiagonal {J : Type} {N : ℕ}
    [DecidableEq J] (a : Fin N → ℝ) :
    sampledSineIdealPrimitive (J := J) a false true =
      sampledSineCPPLift (J := J)
        (Matrix.reindex (sampledSineControlledIndexEquiv N).symm
          (sampledSineControlledIndexEquiv N).symm
          (diagonal fun i : Fin (2 * N) => phase (controlledPhaseAngle a i))) := by
  rw [sampledSineIdealPrimitive_eq_singleControl,
    sampledSineSingleControlPhase_eq_controlledPhaseDiagonal]

/-- Move the active control value of this primitive to the active numbered
control value. The data coordinate is preserved. -/
def sampledSinePrimitiveIndexEquiv (N : ℕ) (adjoint second : Bool) :
    Bool × Fin N ≃ Fin (2 * N) :=
  (Equiv.prodCongr (if Bool.xor adjoint second then Equiv.refl Bool else Equiv.boolNot)
    (Equiv.refl (Fin N))).trans (sampledSineControlledIndexEquiv N)

/-- All four primitive types use the same numbered controlled-angle
interface, with their own sign and control-coordinate relabelling. -/
theorem sampledSinePrimitiveAngle_eq_controlledPhaseAngle {N : ℕ}
    (a : Fin N → ℝ) (adjoint second control : Bool) (i : Fin N) :
    sampledSineSingleControlAngle a adjoint second (control, i) =
      controlledPhaseAngle (fun u => if second then a u else -a u)
        (sampledSinePrimitiveIndexEquiv N adjoint second (control, i)) := by
  cases adjoint <;> cases second <;> cases control
  all_goals
    change _ = controlledPhaseAngle _ (sampledSineControlledIndexEquiv N (_, i))
    rw [sampledSineControlledPhaseAngle_eq_singleControlAngle]
    rfl

/-- Each ideal primitive is a lifted numbered phase, conjugated by the
basis relabelling for that primitive type. -/
theorem sampledSineIdealPrimitive_eq_reindexedPhase {J : Type} {N : ℕ}
    [DecidableEq J] (a : Fin N → ℝ) (adjoint second : Bool) :
    sampledSineIdealPrimitive (J := J) a adjoint second =
      sampledSineCPPLift (J := J)
        (Matrix.reindex (sampledSinePrimitiveIndexEquiv N adjoint second).symm
          (sampledSinePrimitiveIndexEquiv N adjoint second).symm
          (diagonal fun i : Fin (2 * N) =>
            phase (controlledPhaseAngle (fun u => if second then a u else -a u) i))) := by
  rw [sampledSineIdealPrimitive_eq_singleControl]
  apply congrArg (sampledSineCPPLift (J := J))
  unfold sampledSineSingleControlPhase
  ext p q
  by_cases hpq : p = q
  · subst q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.diagonal_apply_eq]
    obtain ⟨control, i⟩ := p
    rw [sampledSinePrimitiveAngle_eq_controlledPhaseAngle]
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    rw [Matrix.diagonal_apply_ne _ hpq,
      Matrix.diagonal_apply_ne _ ((sampledSinePrimitiveIndexEquiv N adjoint second).injective.ne hpq)]

/-- The target controlled phase from the scheduled phase budget is the
positive sampled-sine branch after reindexing to Boolean control bases. -/
theorem stateSketchControlledTargetPhase_eq_sampledSineSingleControlPhase
    (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ) :
    Matrix.reindex (sampledSineControlledIndexEquiv (2 ^ n)).symm
      (sampledSineControlledIndexEquiv (2 ^ n)).symm
      (diagonal fun i : Fin (2 * 2 ^ n) =>
        phase (stateSketchControlledTargetAngle n b x t i)) =
      sampledSineSingleControlPhase
        (fun u => t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u)
        false true := by
  simpa only [stateSketchControlledTargetAngle] using
    (sampledSineSingleControlPhase_eq_controlledPhaseDiagonal
      (fun u => t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u)).symm

/-- The scheduled budget's controlled target angle is the positive
sampled-sine branch in Boolean coordinates. -/
theorem stateSketchControlledTargetAngle_eq_sampledSineSingleControlAngle
    (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ)
    (i : Fin (2 * 2 ^ n)) :
    stateSketchControlledTargetAngle n b x t i =
      sampledSineSingleControlAngle
        (fun u => t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u)
        false true ((sampledSineControlledIndexEquiv (2 ^ n)).symm i) := by
  exact sampledSineControlledPhaseAngle_eq_singleControlAngle_symm
    (fun u => t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u) i

/-- The averaged controlled sample angle can be substituted into the same
positive sampled-sine Boolean-basis interface. -/
theorem state_sketch_controlled_mean_angle_eq_sampledSineSingleControlAngle
    {L : ℕ} (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ)
    (w : Fin L → Fin (2 ^ n)) (i : Fin (2 * 2 ^ n)) :
    FinDist.avg (fun j => stateSketchControlledPayoff n b x t j i) w =
      sampledSineSingleControlAngle
        (fun u => FinDist.avg (fun j => stateSketchPhasePayoff n b x t j u) w)
        false true ((sampledSineControlledIndexEquiv (2 ^ n)).symm i) := by
  rw [state_sketch_controlled_mean_angle, sampledSineControlledPhaseAngle_eq_singleControlAngle_symm]

end
end
end QuantumMachineLearning.Papers.MassiveData26
