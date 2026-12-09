module

public import QuantumMachineLearning.Papers.LearningExperiments21.PairedProcessPreparation

/-!
# From ancilla preparation to a process on arbitrary input matrices

The system may enter in a mixed state. A gate word that prepares the same
ancilla vector on every system basis vector prepares the corresponding
ancilla density matrix while passing the full system matrix through.
Appending the input SWAP word gives a counted constant-output process.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg Ket TensorGate tensorGate_apply)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.CircuitLang.WireReg (reidx_apply)
open Qatlib.Concepts.TensorRegisters.RegisterModel (partitionReduce)

noncomputable section
@[expose] public section

/-- The joint all-zero basis vector of the two ancillary registers. -/
def processZeroAncilla (n : ℕ) : Reg n × Reg n → ℂ :=
  Ket (fun _ => false, fun _ => false)

/-- Tensor a system vector with the ancilla vector using the physical wire coordinates. -/
def processTensorAmplitude {n : ℕ} (φ : Reg n → ℂ) (ψ : Reg n × Reg n → ℂ)
    (x : ProcessWire n → Bool) : ℂ :=
  φ (processRegisterSplit n x).1 * ψ (processRegisterSplit n x).2

/-- A word prepares the same ancillary vector on every system basis input. -/
def PreparesProcessAncillas {n : ℕ} (W : List (TwoQubitProcessGate (ProcessWire n)))
    (ψ : Reg n × Reg n → ℂ) : Prop :=
  ∀ i : Reg n, twoQubitProcessWord W *ᵥ processTensorAmplitude (Ket i) (processZeroAncilla n) =
    processTensorAmplitude (Ket i) ψ

/-- Append composes the two physical gate words in their temporal order. -/
theorem twoQubitProcessWord_append {Wire : Type*} [Fintype Wire] [DecidableEq Wire]
    (U V : List (TwoQubitProcessGate Wire)) :
    twoQubitProcessWord (U ++ V) = twoQubitProcessWord V * twoQubitProcessWord U := by
  induction U with
  | nil => simp [twoQubitProcessWord]
  | cons G U ih => simp [twoQubitProcessWord, ih, Matrix.mul_assoc]

/-- Initialize both ancillas in zero, execute the gate word, then keep the system bank. -/
def evaluateProcessCircuit {n : ℕ} (W : List (TwoQubitProcessGate (ProcessWire n)))
    (A : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg n) (Reg n) ℂ :=
  let e := processRegisterSplit n
  let U := twoQubitProcessWord W
  partitionReduce e (U * Matrix.reindex e.symm e.symm
    (TensorGate A (outerProduct (processZeroAncilla n))) * U.conjTranspose)

private def inputEmbedding {n : ℕ} (ψ : Reg n × Reg n → ℂ) :
    Matrix (ProcessWire n → Bool) (Reg n) ℂ :=
  of fun x i => processTensorAmplitude (Ket i) ψ x

/-- The embedding with a pure ancillary vector realizes its tensor product on all matrices. -/
private theorem inputEmbedding_conjugate {n : ℕ}
    (A : Matrix (Reg n) (Reg n) ℂ) (ψ : Reg n × Reg n → ℂ) :
    inputEmbedding ψ * A * (inputEmbedding ψ).conjTranspose =
      Matrix.reindex (processRegisterSplit n).symm (processRegisterSplit n).symm
        (TensorGate A (outerProduct ψ)) := by
  have h (x : ProcessWire n → Bool) (k : Reg n) :
      (inputEmbedding ψ * A) x k = ψ (processRegisterSplit n x).2 * A (processRegisterSplit n x).1 k := by
    simp only [Matrix.mul_apply, inputEmbedding, of_apply, processTensorAmplitude,
      Qatlib.Foundations.PureStateMath.Ket, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (processRegisterSplit n x).1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  ext x y
  rw [reidx_apply]
  simp only [Equiv.symm_symm]
  change (inputEmbedding ψ * A * (inputEmbedding ψ).conjTranspose) x y =
    TensorGate A (outerProduct ψ) ((processRegisterSplit n x).1, (processRegisterSplit n x).2)
      ((processRegisterSplit n y).1, (processRegisterSplit n y).2)
  rw [Matrix.mul_apply]
  simp only [h]
  simp only [Matrix.conjTranspose_apply, inputEmbedding, of_apply, processTensorAmplitude,
    Qatlib.Foundations.PureStateMath.Ket, ite_mul, one_mul, zero_mul,
    tensorGate_apply, outerProduct_apply]
  rw [Finset.sum_eq_single (processRegisterSplit n y).1]
  · rw [ite_eq_left rfl]
    ac_rfl
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- Columnwise ancillary preparation implies the exact mixed-input conjugation formula. -/
theorem processWord_prepareAncillas {n : ℕ} {W : List (TwoQubitProcessGate (ProcessWire n))}
    {ψ : Reg n × Reg n → ℂ} (h : PreparesProcessAncillas W ψ)
    (A : Matrix (Reg n) (Reg n) ℂ) :
    let e := processRegisterSplit n
    let U := twoQubitProcessWord W
    U * Matrix.reindex e.symm e.symm (TensorGate A (outerProduct (processZeroAncilla n))) *
        U.conjTranspose = Matrix.reindex e.symm e.symm (TensorGate A (outerProduct ψ)) := by
  let U := twoQubitProcessWord W
  have he : U * inputEmbedding (processZeroAncilla n) = inputEmbedding ψ := by
    ext x i
    exact congrFun (h i) x
  change U * _ * U.conjTranspose = _
  rw [← inputEmbedding_conjugate A (processZeroAncilla n), ← inputEmbedding_conjugate A ψ,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
  rw [Matrix.mul_assoc (inputEmbedding ψ * A), ← Matrix.conjTranspose_mul, he]

/-- Preparation followed by the n SWAPs is a real constant-output process from zero ancillas. -/
theorem evaluateProcessCircuit_replacer {n : ℕ}
    {W : List (TwoQubitProcessGate (ProcessWire n))} {ψ : Reg n × Reg n → ℂ}
    (h : PreparesProcessAncillas W ψ) (A : Matrix (Reg n) (Reg n) ℂ) :
    evaluateProcessCircuit (W ++ inputSwapWord n) A = constantOutputProcess (outerProduct ψ).traceRight A := by
  let e := processRegisterSplit n
  let U := twoQubitProcessWord W
  let V := twoQubitProcessWord (inputSwapWord n)
  let X := Matrix.reindex e.symm e.symm (TensorGate A (outerProduct (processZeroAncilla n)))
  unfold evaluateProcessCircuit
  rw [twoQubitProcessWord_append]
  change partitionReduce e (V * U * X * (V * U).conjTranspose) = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = partitionReduce e (V * (U * X * U.conjTranspose) * V.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [processWord_prepareAncillas h A]
      exact inputSwapWord_replacer A (outerProduct ψ)

/-- The ancilla wavefunction obtained by taking the product across the paired sites. -/
def pairAncillaAmplitude {n : ℕ} (A : Fin n → (Bool × Bool) → ℂ) (p : Reg n × Reg n) : ℂ :=
  ∏ i, A i (p.1 i, p.2 i)

private theorem pairAncillaAmplitude_zero (n : ℕ) :
    pairAncillaAmplitude (fun _ : Fin n => Ket (false, false)) = processZeroAncilla n := by
  funext p
  unfold pairAncillaAmplitude processZeroAncilla
  by_cases hp : p = (fun _ => false, fun _ => false)
  · subst p
    simp [Qatlib.Foundations.PureStateMath.Ket]
  · have hx : ¬ ∀ i : Fin n, (p.1 i, p.2 i) = (false, false) := by
      intro h
      exact hp (Prod.ext (funext fun i => congrArg Prod.fst (h i))
        (funext fun i => congrArg Prod.snd (h i)))
    obtain ⟨i, hi⟩ := not_forall.mp hx
    rw [Qatlib.Foundations.PureStateMath.Ket, ite_eq_right hp,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp [Qatlib.Foundations.PureStateMath.Ket, hi]

/-- The paired preparation word starts with the actual zero ancilla ket. -/
theorem exists_processPairPreparation {n : ℕ} (A : Fin n → (Bool × Bool) → ℂ)
    (hA : ∀ i, ∑ v, ‖A i v‖ ^ 2 = 1) :
    ∃ W : List (TwoQubitProcessGate (ProcessWire n)), W.length = n ∧
      PreparesProcessAncillas W (pairAncillaAmplitude A) := by
  obtain ⟨W, hW, h⟩ := exists_pairedPreparationWord A hA
  refine ⟨W, hW, fun i => ?_⟩
  rw [← pairAncillaAmplitude_zero n]
  exact h (Ket i)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
