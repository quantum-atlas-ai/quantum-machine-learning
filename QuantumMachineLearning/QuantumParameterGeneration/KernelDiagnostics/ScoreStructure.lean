module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
A finite two-coordinate attention-output obstruction: the explicit output has sum one and cannot equal (1,1). No general attention expressivity theorem is claimed.

Preserved from qpg-23 `74eefc930c2f06d59e22d2620990ccdcc4c2856f`, `OPEN-QUESTIONS/quantum-parameter-generation/experiments/qk-lean/L6_ScoreStructure.lean`.
Historical finite checks and scalar identities retain their original mathematical scope.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ScoreStructure

/-- The explicit output of the symmetric two-by-two attention example. -/
def attnOutput (a : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then a else 1 - a

/-- The fixed value vector of the two-coordinate example. -/
def valueVec : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 else 0

/-- The two output coordinates sum to the two value coordinates. -/
theorem attn_sum_conserved (a : ℝ) :
    attnOutput a 0 + attnOutput a 1 = valueVec 0 + valueVec 1 := by
  unfold attnOutput valueVec
  simp

/-- The output of the explicit example cannot have both coordinates equal to one. -/
theorem score_unreachable (a : ℝ) :
    ¬(attnOutput a 0 = 1 ∧ attnOutput a 1 = 1) := by
  intro h
  obtain ⟨h0, h1⟩ := h
  unfold attnOutput at h0 h1
  simp at h0 h1
  linarith

-- R141-C1：公理闭包自证
#print axioms attn_sum_conserved
#print axioms score_unreachable

end QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.ScoreStructure
