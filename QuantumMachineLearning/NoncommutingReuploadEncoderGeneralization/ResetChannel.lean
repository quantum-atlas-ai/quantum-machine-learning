module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

/-!
# The target observable of a reset followed by controlled NOT

The two basis indices are the control and target, respectively. Each Kraus
operator first projects the old target onto a basis value and then writes
the control to the target. The dual action holds as a full matrix identity.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

/-- Two-qubit matrices indexed by the control and the target bits. -/
public abbrev PairOperator := Matrix (Bool × Bool) (Bool × Bool) ℂ

/-- Resetting the old target of value a to zero and copying the control. -/
@[expose] public def resetKraus (a : Bool) : PairOperator := fun o i =>
  if o.1 = i.1 ∧ o.2 = i.1 ∧ i.2 = a then 1 else 0

/-- Pauli Z acting on the control or target wire as selected by the Boolean. -/
@[expose] public def wireZ (target : Bool) : PairOperator := fun i j =>
  if i = j then (if (if target then i.2 else i.1) then -1 else 1) else 0

/-- Heisenberg action of the successful reset-and-copy branch. -/
@[expose] public def copyAdjoint (a : PairOperator) : PairOperator :=
  ∑ bit : Bool, (resetKraus bit).conjTranspose * a * resetKraus bit

/-- The Kraus operators satisfy the trace-preserving completeness equation. -/
public theorem copyAdjoint_one : copyAdjoint 1 = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [copyAdjoint, resetKraus, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_bool, Fintype.sum_prod_type, Matrix.one_apply]

/-- After a successful write, the target Z expectation is the input control
Z expectation, for arbitrary joint control-target states. -/
public theorem copyAdjoint_targetZ : copyAdjoint (wireZ true) = wireZ false := by
  ext ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [copyAdjoint, resetKraus, wireZ, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_bool, Fintype.sum_prod_type]

/-- The dual of the stochastic mixture used by the reset bank. -/
@[expose] public noncomputable def mixedCopyAdjoint (p : ℝ) (a : PairOperator) : PairOperator :=
  ((1-p : ℝ) : ℂ) • a + (p : ℂ) • copyAdjoint a

/-- The matrix recurrence for the measured target, including the no-write branch. -/
public theorem mixedCopy_targetZ (p : ℝ) : mixedCopyAdjoint p (wireZ true) =
    ((1-p : ℝ) : ℂ) • wireZ true + (p : ℂ) • wireZ false := by
  rw [mixedCopyAdjoint, copyAdjoint_targetZ]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
