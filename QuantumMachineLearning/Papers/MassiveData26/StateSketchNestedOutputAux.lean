module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedPreparationChannel

/-!

# Pure-state output laws for the nested state sketch

This auxiliary module records the normalization of the physical preparation
input and target, together with the pure density image of an exact numbered
preparation unitary.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch_outerProduct)
open Qatlib.Concepts.BlockEncoding.EncodingCore (IsIsometry.mul)
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QsvtCore.QsVtMain (sourceAverageClean)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open scoped BigOperators

noncomputable section
@[expose] public section

local notation "Data(" n ")" => Fin (2 ^ n)

private theorem normalized_on_isometry {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {F : Matrix H I ℂ} (hF : IsIsometry F) {x : QState I} (hx : Normalized x) :
    Normalized (F *ᵥ x) := by
  apply (normalized_iff_inner_self _).2
  rw [inner_mulVec_left_rect, Matrix.mulVec_mulVec,
    show Fᴴ * F = 1 from hF, Matrix.one_mulVec]
  exact (normalized_iff_inner_self _).1 hx

/-- The data-independent nested preparation input has unit norm. -/
theorem stateSketchNestedPreparationInput_normalized (n : ℕ) :
    Normalized (stateSketchNestedPreparationInput n) := by
  let h := stateSketchSine_projectedUnitaryEncoding (fun _ : Data(n) => (0 : ℝ))
  have hR : IsIsometry (sourceAverageClean (stateSketchSineRightFrame :
      Matrix (Bool × Data(n)) (Data(n)) ℂ) * stateSketchUniformColumn n) :=
    IsIsometry.mul (sourceAverageClean_isometry h.right_isometry)
      (stateSketchUniformColumn_isometry n)
  exact normalized_on_isometry (sourceAverageClean_isometry hR)
    (normalized_ket ())

/-- The phaseless nested preparation target has unit norm for nonzero data. -/
theorem stateSketchNestedPreparationTarget_normalized (n : ℕ) (b : Data(n) → ℝ)
    (hb : 0 < ∑ j, b j ^ 2) :
    Normalized (stateSketchNestedPreparationTarget n b) := by
  have hv : Normalized (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ)) := by
    unfold Normalized
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt hb.le]
    rw [← Finset.sum_div, div_self hb.ne']
  let h := stateSketchSine_projectedUnitaryEncoding (fun _ : Data(n) => (0 : ℝ))
  exact normalized_on_isometry (sourceAverageClean_isometry
    (sourceAverageClean_isometry h.left_isometry)) hv

/-- An exact numbered preparation unitary maps the relabeled input pure
state to the relabeled target pure state. -/
theorem stateSketchNumberedUnitaryChannel_pure_image
    {H : Type} [Fintype H] [DecidableEq H] {D : ℕ} (e : H ≃ Fin D)
    (U : Matrix H H ℂ) (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (input target : QState H) (h : U *ᵥ input = target) :
    (stateSketchNumberedUnitaryChannel e U hU).map
      (outerProduct (relabelState e input)) =
      outerProduct (relabelState e target) := by
  dsimp only [stateSketchNumberedUnitaryChannel]
  rw [conjBranch_outerProduct]
  refine congrArg outerProduct ?_
  change ApplyGate (relabelGate e U) (relabelState e input) = _
  rw [applyGate_relabelGate]
  exact congrArg (relabelState e) h

end
end
end QuantumMachineLearning.Papers.MassiveData26
