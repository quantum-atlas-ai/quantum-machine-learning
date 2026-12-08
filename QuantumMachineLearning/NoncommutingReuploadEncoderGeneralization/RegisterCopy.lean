module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ResetChannel
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Reset-and-copy on a full finite control register

The control register may include an arbitrary spectator. A selector gives
the bit of the active control. Both Kraus operators are written as matrices
on the complete register, so off-diagonal input amplitudes are allowed.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Successful reset-and-copy on the entire register, conditional on the
discarded target bit. The control basis word is preserved. -/
@[expose] public def registerKraus (select : C → Bool) (a : Bool) :
    Matrix (C × Bool) (C × Bool) ℂ := fun o i =>
  if o = (i.1,select i.1) ∧ i.2 = a then 1 else 0

/-- The Heisenberg map induced by the two explicit register-sized Kraus operators. -/
@[expose] public noncomputable def registerCopy (select : C → Bool)
    (x : Matrix (C × Bool) (C × Bool) ℂ) : Matrix (C × Bool) (C × Bool) ℂ :=
  ∑ b : Bool, (registerKraus select b).conjTranspose * x * registerKraus select b

/-- Every diagonal observable pulls back by replacing the target bit with the
selected control bit; this is an identity on the full operator, including all
off-diagonal entries. -/
public theorem registerCopy_diagonal (select : C → Bool) (z : C × Bool → ℂ) :
    registerCopy select (Matrix.diagonal z) = Matrix.diagonal (fun i => z (i.1,select i.1)) := by
  classical
  ext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  have term (s : Bool) :
      ((registerKraus select s).conjTranspose * Matrix.diagonal z * registerKraus select s)
        (i,a) (j,b) = if i = j ∧ a = s ∧ b = s then z (j,select j) else 0 := by
    rw [Matrix.mul_apply]
    calc
      _ = (((registerKraus select s).conjTranspose * Matrix.diagonal z) (i,a) (j,select j)) *
          registerKraus select s (j,select j) (j,b) := by
        apply Finset.sum_eq_single (j,select j)
        · intro k _ h
          simp [registerKraus, h]
        · simp
      _ = _ := by
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
        by_cases hij : i = j <;> by_cases ha : a = s <;> by_cases hb : b = s <;>
          simp_all [registerKraus]
        all_goals grind
  simp only [registerCopy, Fintype.sum_bool, Matrix.add_apply, term]
  by_cases hij : i = j <;> cases a <;> cases b <;> simp_all [Matrix.diagonal]

/-- Completeness of the full-register Kraus family, with an arbitrary control
word and arbitrary chosen bit. -/
public theorem registerCopy_one (select : C → Bool) : registerCopy select 1 = 1 := by
  simpa using registerCopy_diagonal select (fun _ => (1:ℂ))

/-- The stochastic channel acts pointwise on diagonal observables according
to both possible writes on the complete register. -/
public theorem registerMixed_diagonal (p : ℝ) (select : C → Bool) (z : C × Bool → ℂ) :
    ((1-p : ℝ) : ℂ) • Matrix.diagonal z + (p : ℂ) • registerCopy select (Matrix.diagonal z) =
      Matrix.diagonal (fun i => ((1-p : ℝ) : ℂ)*z i + (p : ℂ)*z (i.1,select i.1)) := by
  rw [registerCopy_diagonal]
  ext i j
  by_cases h : i=j <;> simp [Matrix.diagonal, h]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
