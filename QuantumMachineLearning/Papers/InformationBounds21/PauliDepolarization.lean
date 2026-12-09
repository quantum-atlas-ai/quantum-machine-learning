module

public import Qatlib.Concepts.PauliClifford.PauliBasis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Pauli depolarization in the learning query argument

The Pauli average provides a finite matrix alternative to the information
bound per returned qubit in Appendix C.1 of arXiv:2101.02464v2. The register
being averaged can be correlated with a separate memory.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (word_resolution)
open scoped BigOperators Kronecker

noncomputable section
@[expose] public section

/-- Averaging conjugation by every Pauli word returns the maximally mixed
matrix with the original trace. The coefficient normalizes the number of words. -/
theorem pauli_conjugate_sum {n : ℕ} (B : Matrix (Reg n) (Reg n) ℂ) :
    let W := Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord (n := n)
    (∑ a, W a * B * W a) = ((2 : ℂ) ^ n * B.trace) • 1 := by
  dsimp only
  let W := Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord (n := n)
  let c := (1 / 2 : ℂ) ^ n
  have hc : (2 : ℂ) ^ n * c = 1 := by rw [← mul_pow]; norm_num
  have h (i j : Reg n) : (∑ a, c * ((W a * B * W a) i j)) = (B.trace • (1 : Matrix (Reg n) (Reg n) ℂ)) i j := by
    calc
      _ = ∑ y, ∑ x, B x y * (∑ a, c * W a i x * W a y j) := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        exact Finset.sum_congr rfl (fun a _ => by ring)
      _ = _ := by
        have hδ (x y : Reg n) : (∑ a, c * W a i x * W a y j) =
            (if y = x then 1 else 0) * (if j = i then 1 else 0) := word_resolution x i y j
        simp_rw [hδ]
        by_cases hij : i = j
        · subst j
          simp [Matrix.trace, Finset.sum_ite_eq]
        · simp [Matrix.trace, hij, Ne.symm hij]
  ext i j
  have hm := congrArg ((2 : ℂ) ^ n * ·) (h i j)
  change (2 : ℂ) ^ n * (∑ a, c * ((W a * B * W a) i j)) =
    (2 : ℂ) ^ n * (B.trace * (1 : Matrix (Reg n) (Reg n) ℂ) i j) at hm
  simp only [Finset.mul_sum, ← mul_assoc, hc, one_mul] at hm
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc] using hm

/-- The memory block of a joint matrix, expressed in the basis of the returned register. -/
def returnedRegisterBlock {n : ℕ} {R : Type*}
    (A : Matrix (Reg n × R) (Reg n × R) ℂ) (r s : R) : Matrix (Reg n) (Reg n) ℂ :=
  fun i j => A (i, r) (j, s)

private theorem returnedRegisterBlock_conjugate {n : ℕ} {R : Type*} [Fintype R]
    [DecidableEq R] (A : Matrix (Reg n × R) (Reg n × R) ℂ)
    (U : Matrix (Reg n) (Reg n) ℂ) (r s : R) :
    returnedRegisterBlock ((U ⊗ₖ (1 : Matrix R R ℂ)) * A * (U ⊗ₖ (1 : Matrix R R ℂ))) r s =
      U * returnedRegisterBlock A r s * U := by
  ext i j
  simp [returnedRegisterBlock, Matrix.mul_apply,
    Matrix.one_apply, Fintype.sum_prod_type, eq_comm, mul_ite]

/-- Averaging only the query output retains the memory marginal. This
identity holds on entangled as well as product inputs. -/
theorem returnedRegister_pauli_conjugate_sum {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix (Reg n × R) (Reg n × R) ℂ) :
    let W := fun a : Fin n → Fin 4 =>
      Qatlib.Concepts.PauliClifford.PauliBasis.pauliWord a ⊗ₖ (1 : Matrix R R ℂ)
    (∑ a, W a * A * W a) = (2 : ℂ) ^ n • ((1 : Matrix (Reg n) (Reg n) ℂ) ⊗ₖ
      fun r s => (returnedRegisterBlock A r s).trace) := by
  dsimp only
  ext ⟨i, r⟩ ⟨j, s⟩
  have h := congrArg (fun B : Matrix (Reg n) (Reg n) ℂ => B i j)
    (pauli_conjugate_sum (returnedRegisterBlock A r s))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  convert h using 1
  · exact Finset.sum_congr rfl (fun a _ =>
      congrArg (fun B : Matrix (Reg n) (Reg n) ℂ => B i j)
        (returnedRegisterBlock_conjugate A _ r s))
  · change (2 : ℂ) ^ n * ((1 : Matrix (Reg n) (Reg n) ℂ) i j *
      (returnedRegisterBlock A r s).trace) = _
    ring

end
end
end QuantumMachineLearning.Papers.InformationBounds21
