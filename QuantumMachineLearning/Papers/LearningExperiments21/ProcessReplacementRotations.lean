module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessAncillaPreparation
public import Qatlib.Concepts.TensorRegisters.RegisterModel.TensorRegisters
public import Qatlib.Concepts.InstrumentCore.PovmBridge.MeasurementNetwork
import Mathlib.Tactic.FinCases

/-!
# Local basis rotations on the replacement register

A one-qubit rotation on a replacement wire is implemented by a genuine
two-qubit unitary on that wire and its environment partner, with the
identity on the partner. The word implements their tensor product on
the replacement bank even when that bank is entangled with the environment.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath
  (Reg TensorGate tensorGate_apply tensorGate_mul tensorGate_one tensorGate_unitary
    tensorGate_conjTranspose Ket TensorState ApplyGate applyGate_tensorGate)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Concepts.InstrumentCore.PovmBridge (conjugate_outerProduct)
open Qatlib.Concepts.CircuitLang.WireReg (reidx_apply reidxMul reidxOne)
open Qatlib.Concepts.TensorRegisters.RegisterModel (productMatrix productMatrix_mul productMatrix_one)

noncomputable section
@[expose] public section

/-- Lift a replacement-register matrix while keeping the other two banks unchanged. -/
def processReplacementLift {n : ℕ} (R : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (ProcessWire n → Bool) (ProcessWire n → Bool) ℂ :=
  let e := processRegisterSplit n
  Matrix.reindex e.symm e.symm (TensorGate 1 (TensorGate R 1))

private theorem processReplacementLift_mul {n : ℕ} (R S : Matrix (Reg n) (Reg n) ℂ) :
    processReplacementLift R * processReplacementLift S = processReplacementLift (R * S) := by
  unfold processReplacementLift
  rw [← reidxMul, tensorGate_mul, tensorGate_mul, Matrix.one_mul]

private theorem processReplacementLift_one (n : ℕ) :
    processReplacementLift (1 : Matrix (Reg n) (Reg n) ℂ) = 1 := by
  unfold processReplacementLift
  rw [tensorGate_one, tensorGate_one, reidxOne]

/-- The designated replacement wire carries the rotation and the environment partner is untouched. -/
def replacementRotationGate {n : ℕ} (i : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    TwoQubitProcessGate (ProcessWire n) :=
  pairedProcessGate i ⟨TensorGate U.val 1, tensorGate_unitary U.property (Submonoid.one_mem _)⟩

private theorem singleProductMatrix_apply {n : ℕ} (i : Fin n) (U : Matrix Bool Bool ℂ) (x y : Reg n) :
    productMatrix (Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) i U) x y =
      (if ∀ j : Fin n, j ≠ i → x j = y j then 1 else 0) * U (x i) (y i) := by
  unfold productMatrix
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  by_cases h : ∀ j : Fin n, j ≠ i → x j = y j
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji, Matrix.one_apply, ite_eq_left (h j hji)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, hji, hxy⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      (by rw [Function.update_of_ne hji, Matrix.one_apply_ne hxy])

private theorem replacementRotationGate_matrix {n : ℕ} (i : Fin n) (U : Matrix.unitaryGroup Bool ℂ) :
    (replacementRotationGate i U).matrix =
      processReplacementLift
        (productMatrix (Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) i U.val)) := by
  ext x y
  rw [TwoQubitProcessGate.matrix_apply]
  let a := processRegisterSplit n x
  let b := processRegisterSplit n y
  let same : Prop := ∀ w : ProcessWire n, w ≠ (1, i) → w ≠ (2, i) → x w = y w
  let outside : Prop := ∀ j : Fin n, j ≠ i → a.2.1 j = b.2.1 j
  have hsame : same ∧ x (2, i) = y (2, i) ↔ a.1 = b.1 ∧ outside ∧ a.2.2 = b.2.2 := by
    constructor
    · rintro ⟨h, he⟩
      refine ⟨funext fun j => ?_, fun j hj => ?_, funext fun j => ?_⟩
      · exact h (0, j) (fun eq => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst eq))
          (fun eq => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst eq))
      · exact h (1, j) (fun eq => hj (congrArg Prod.snd eq))
          (fun eq => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst eq))
      · by_cases hj : j = i
        · subst j
          exact he
        · exact h (2, j) (fun eq => (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst eq))
            (fun eq => hj (congrArg Prod.snd eq))
    · rintro ⟨hs, hr, he⟩
      refine ⟨?_, congrFun he i⟩
      rintro ⟨bank, j⟩ hj hk
      fin_cases bank
      · exact congrFun hs j
      · exact hr j (fun eq => hj (by subst j; rfl))
      · exact congrFun he j
  change (if same then (1 : ℂ) else 0) *
      TensorGate U.val 1 (x (1, i), x (2, i)) (y (1, i), y (2, i)) = _
  unfold processReplacementLift
  simp only [reidx_apply, Equiv.symm_symm]
  change _ = TensorGate (1 : Matrix (Reg n) (Reg n) ℂ)
    (TensorGate (productMatrix (Function.update (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) i U.val))
      (1 : Matrix (Reg n) (Reg n) ℂ)) (a.1, (a.2.1, a.2.2)) (b.1, (b.2.1, b.2.2))
  simp only [tensorGate_apply, singleProductMatrix_apply, Matrix.one_apply]
  by_cases h : same ∧ x (2, i) = y (2, i)
  · obtain ⟨hs, hr, he⟩ := hsame.mp h
    have hr' : ∀ j : Fin n, j ≠ i → a.2.1 j = b.2.1 j := hr
    rw [ite_eq_left hr']
    simp [h.1, h.2, hs, he]
    rfl
  · have h' : ¬ (a.1 = b.1 ∧ outside ∧ a.2.2 = b.2.2) := fun hp => h (hsame.mpr hp)
    by_cases hs : a.1 = b.1 <;> by_cases hr : outside <;> by_cases he : a.2.2 = b.2.2
    all_goals first
      | exact False.elim (h' ⟨hs, hr, he⟩)
      | by_cases h₁ : same
        · have h₂ : x (2, i) ≠ y (2, i) := fun eq => h ⟨h₁, eq⟩
          simp [h₁, h₂, hs, hr, he, outside]
        · simp [h₁, hs, hr, he, outside]

/-- The ordered rotation word uses one two-qubit gate per replacement wire. -/
def replacementRotationWord {n : ℕ} (U : Fin n → Matrix.unitaryGroup Bool ℂ) :
    List (TwoQubitProcessGate (ProcessWire n)) :=
  (List.finRange n).map fun i => replacementRotationGate i (U i)

@[simp] theorem replacementRotationWord_length {n : ℕ} (U : Fin n → Matrix.unitaryGroup Bool ℂ) :
    (replacementRotationWord U).length = n := by
  simp [replacementRotationWord]

private theorem replacementRotationWord_partial {n : ℕ} (U : Fin n → Matrix.unitaryGroup Bool ℂ)
    (sites : List (Fin n)) (h : sites.Nodup) :
    twoQubitProcessWord (sites.map (fun i => replacementRotationGate i (U i))) =
      processReplacementLift (productMatrix (fun i => if i ∈ sites then (U i).val else 1)) := by
  induction sites with
  | nil => simp [twoQubitProcessWord, productMatrix_one, processReplacementLift_one]
  | cons j rest ih =>
    obtain ⟨hj, hrest⟩ := List.nodup_cons.mp h
    rw [List.map_cons, twoQubitProcessWord, ih hrest, replacementRotationGate_matrix,
      processReplacementLift_mul, productMatrix_mul]
    congr 2
    funext i
    by_cases hi : i = j
    · subst i
      simp [hj]
    · simp [hi]

/-- The actual gate word applies the tensor product of local rotations on any bank state. -/
theorem replacementRotationWord_matrix {n : ℕ} (U : Fin n → Matrix.unitaryGroup Bool ℂ) :
    twoQubitProcessWord (replacementRotationWord U) =
      processReplacementLift (productMatrix (fun i => (U i).val)) := by
  rw [replacementRotationWord, replacementRotationWord_partial _ _ (List.nodup_finRange _)]
  simp

/-- A replacement-bank matrix acts only on the replacement component of a joint ancilla vector. -/
theorem processReplacementLift_mulVec {n : ℕ} (R : Matrix (Reg n) (Reg n) ℂ)
    (φ : Reg n → ℂ) (ψ : Reg n × Reg n → ℂ) :
    processReplacementLift R *ᵥ processTensorAmplitude φ ψ =
      processTensorAmplitude φ (TensorGate R 1 *ᵥ ψ) := by
  let e := processRegisterSplit n
  change Matrix.reindex e.symm e.symm (TensorGate 1 (TensorGate R 1)) *ᵥ
    (TensorState φ ψ ∘ e) = _
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  simp only [Equiv.symm_symm]
  have h : (TensorState φ ψ ∘ e) ∘ e.symm = TensorState φ ψ := by
    funext p
    simp
  rw [h]
  change ApplyGate (TensorGate 1 (TensorGate R 1)) (TensorState φ ψ) ∘ e = _
  rw [applyGate_tensorGate]
  simp only [ApplyGate, Matrix.one_mulVec]
  rfl

/-- Appending the physical rotations transforms the prepared vector while preserving the system. -/
theorem preparesProcessAncillas_replacementRotation {n : ℕ}
    {W : List (TwoQubitProcessGate (ProcessWire n))} {ψ : Reg n × Reg n → ℂ}
    (h : PreparesProcessAncillas W ψ) (U : Fin n → Matrix.unitaryGroup Bool ℂ) :
    PreparesProcessAncillas (W ++ replacementRotationWord U)
      (TensorGate (productMatrix (fun i => (U i).val)) 1 *ᵥ ψ) := by
  intro k
  rw [twoQubitProcessWord_append, ← Matrix.mulVec_mulVec, h k, replacementRotationWord_matrix,
    processReplacementLift_mulVec]

private theorem traceRight_tensor_mul {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (U : Matrix I I ℂ) (ρ : Matrix (I × E) (I × E) ℂ) :
    (TensorGate U (1 : Matrix E E ℂ) * ρ).traceRight = U * ρ.traceRight := by
  ext x y
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply, tensorGate_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem traceRight_mul_tensor {I E : Type*} [Fintype I] [Fintype E] [DecidableEq E]
    (U : Matrix I I ℂ) (ρ : Matrix (I × E) (I × E) ℂ) :
    (ρ * TensorGate U (1 : Matrix E E ℂ)).traceRight = ρ.traceRight * U := by
  ext x y
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply, tensorGate_apply, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- The reduced outer product changes by conjugation with the replacement rotation. -/
theorem rotatedProcessAncilla_marginal {n : ℕ} (R : Matrix (Reg n) (Reg n) ℂ)
    (ψ : Reg n × Reg n → ℂ) :
    (outerProduct (TensorGate R 1 *ᵥ ψ)).traceRight =
      R * (outerProduct ψ).traceRight * R.conjTranspose := by
  rw [← conjugate_outerProduct, tensorGate_conjTranspose, Matrix.conjTranspose_one,
    traceRight_mul_tensor, traceRight_tensor_mul]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
