module

public import QuantumMachineLearning.Papers.LearningExperiments21.TwoQubitProcessCircuit
public import QuantumMachineLearning.Papers.LearningExperiments21.ConstantProcessLowerBound
public import Qatlib.Concepts.TensorRegisters.RegisterModel.TensorRegistersDefs
import Mathlib.Tactic.FinCases

/-!
# Discarding the input by two-qubit gates

Corollary 2 of arXiv:2112.00778v1 uses two auxiliary n-qubit registers.
This module swaps the n input qubits with the first auxiliary register
using n two-qubit gates, then traces out both auxiliary registers.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg TensorGate tensorGate_apply Ket permMatrix)
open Qatlib.Concepts.CircuitLang.WireReg (reidx_apply)
open Qatlib.Concepts.CircuitLang.WirePerm (permId permComp permConj permBijAct permBijKet matCol)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionReduce)

noncomputable section
@[expose] public section

/-- The three banks contain the system, the replacement register, and the environment. -/
abbrev ProcessWire (n : ℕ) := Fin 3 × Fin n

/-- Product coordinates with the input/output system first and the two ancillas on the right. -/
def processRegisterSplit (n : ℕ) : (ProcessWire n → Bool) ≃ Reg n × (Reg n × Reg n) where
  toFun x := (fun i => x (0, i), fun i => x (1, i), fun i => x (2, i))
  invFun x w := if w.1 = 0 then x.1 w.2 else if w.1 = 1 then x.2.1 w.2 else x.2.2 w.2
  left_inv x := by
    funext w
    obtain ⟨bank, i⟩ := w
    fin_cases bank <;> rfl
  right_inv x := by
    rfl

/-- Swap one system wire with the matching replacement wire. -/
def inputSwapGate {n : ℕ} (i : Fin n) : TwoQubitProcessGate (ProcessWire n) :=
  swapProcessGate (0, i) (1, i) (fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h))

private theorem swap_process_wire {n : ℕ} (i j : Fin n) (b : Fin 3) :
    Equiv.swap ((0 : Fin 3), i) (1, i) (b, j) =
      (if j = i then Equiv.swap (0 : Fin 3) 1 b else b, j) := by
  by_cases hij : j = i
  · subst j
    fin_cases b
    · change Equiv.swap ((0 : Fin 3), i) (1, i) (0, i) =
        (if i = i then Equiv.swap (0 : Fin 3) 1 0 else 0, i)
      rw [Equiv.swap_apply_left, ite_eq_left rfl, Equiv.swap_apply_left]
    · change Equiv.swap ((0 : Fin 3), i) (1, i) (1, i) =
        (if i = i then Equiv.swap (0 : Fin 3) 1 1 else 1, i)
      rw [Equiv.swap_apply_right, ite_eq_left rfl, Equiv.swap_apply_right]
    · change Equiv.swap ((0 : Fin 3), i) (1, i) (2, i) =
        (if i = i then Equiv.swap (0 : Fin 3) 1 2 else 2, i)
      have h₀ : ((2 : Fin 3), i) ≠ (0, i) :=
        fun h => (by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h)
      have h₁ : ((2 : Fin 3), i) ≠ (1, i) :=
        fun h => (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst h)
      rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁, ite_eq_left rfl,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
  · have h₀ : (b, j) ≠ ((0 : Fin 3), i) := fun h => hij (congrArg Prod.snd h)
    have h₁ : (b, j) ≠ ((1 : Fin 3), i) := fun h => hij (congrArg Prod.snd h)
    rw [Equiv.swap_apply_of_ne_of_ne h₀ h₁, ite_eq_right hij]

private theorem inputSwapGates_matrix {n : ℕ} (sites : List (Fin n)) (h : sites.Nodup) :
    twoQubitProcessWord (sites.map inputSwapGate) =
      permMatrix (fun x : ProcessWire n → Bool => fun w =>
        x (if w.2 ∈ sites then Equiv.swap (0 : Fin 3) 1 w.1 else w.1, w.2)) := by
  induction sites with
  | nil =>
    simp only [List.map_nil, twoQubitProcessWord, List.not_mem_nil, ite_false]
    exact permId.symm
  | cons i tail ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons, twoQubitProcessWord, ih ht, inputSwapGate, swapProcessGate_matrix, permComp]
    congr 1
    funext x w
    obtain ⟨bank, j⟩ := w
    simp only [Function.comp_apply, swap_process_wire, List.mem_cons]
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj]

/-- One SWAP per system qubit. -/
def inputSwapWord (n : ℕ) : List (TwoQubitProcessGate (ProcessWire n)) :=
  (List.finRange n).map inputSwapGate

@[simp] theorem inputSwapWord_length (n : ℕ) : (inputSwapWord n).length = n := by
  simp [inputSwapWord]

private def swapSystemBank {n : ℕ} : (ProcessWire n → Bool) ≃ (ProcessWire n → Bool) where
  toFun x w := x (Equiv.swap (0 : Fin 3) 1 w.1, w.2)
  invFun x w := x (Equiv.swap (0 : Fin 3) 1 w.1, w.2)
  left_inv x := by funext w; simp
  right_inv x := by funext w; simp

private theorem inputSwapWord_matrix (n : ℕ) :
    twoQubitProcessWord (inputSwapWord n) = permMatrix (@swapSystemBank n) := by
  rw [inputSwapWord, inputSwapGates_matrix _ (List.nodup_finRange _)]
  simp [swapSystemBank]

private theorem split_swapSystemBank {n : ℕ} (a : Reg n) (be : Reg n × Reg n) :
    swapSystemBank.symm ((processRegisterSplit n).symm (a, be)) =
      (processRegisterSplit n).symm (be.1, a, be.2) := by
  apply (processRegisterSplit n).injective
  rfl

private theorem perm_conjugation {I : Type*} [Fintype I] [DecidableEq I] (e : I ≃ I)
    (M : Matrix I I ℂ) (x y : I) :
    (permMatrix e * M * (permMatrix e).conjTranspose) x y = M (e.symm x) (e.symm y) := by
  rw [permConj]
  calc
    _ = ((permMatrix e * M * permMatrix e.symm) *ᵥ Ket y) x :=
      (congrFun (matCol _ y) x).symm
    _ = M (e.symm x) (e.symm y) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        show permMatrix e.symm *ᵥ Ket y = Ket (e.symm y) from permBijKet e.symm y, matCol]
      exact permBijAct e _ x

/-- After the n physical SWAPs and discarding both ancilla registers, the channel
is the replacer for the first marginal of the original joint ancilla state. -/
theorem inputSwapWord_replacer {n : ℕ} (A : Matrix (Reg n) (Reg n) ℂ)
    (R : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ) :
    let e := processRegisterSplit n
    let U := twoQubitProcessWord (inputSwapWord n)
    partitionReduce e (U * Matrix.reindex e.symm e.symm (TensorGate A R) * U.conjTranspose) =
      constantOutputProcess R.traceRight A := by
  dsimp only
  rw [inputSwapWord_matrix]
  ext x y
  simp only [partitionReduce, Matrix.traceRight, Matrix.of_apply, reidx_apply,
    perm_conjugation, split_swapSystemBank, Equiv.symm_symm, Equiv.apply_symm_apply,
    tensorGate_apply, constantOutputProcess, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.smul_apply, smul_eq_mul, Matrix.trace]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.diag_apply]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
