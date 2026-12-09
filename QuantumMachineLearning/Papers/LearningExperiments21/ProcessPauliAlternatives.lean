module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessParityState
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessReplacementRotations
import Mathlib.Tactic

/-!
# The signed Pauli alternatives of Corollary 2

The parity of the nonidentity support is represented by a Z on every
nonidentity site. Local basis changes then recover the X, Y, and Z
specified by the original Pauli word in arXiv:2112.00778v1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Foundations.PureStateMath
  (Reg PauliX PauliZ Hadamard hadamard_unitary hadamard_conjTranspose permMatrix TensorGate)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Concepts.GateVocabulary.GateVocab
  (pauliBool pauliYBool phaseS phaseS_unitary hadamard_z_conjugation)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open Qatlib.Concepts.TensorRegisters.RegisterModel
  (productMatrix productMatrix_adjoint productMatrix_mul productMatrix_one)
open scoped ComplexOrder

noncomputable section
@[expose] public section

/-- The eigenvalue of a local Z operator at a computational basis bit. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

private theorem bitSign_xor (a b : Bool) : bitSign (a ^^ b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

private theorem parity_sign_product {n : ℕ} {pivot : Fin n}
    (controls : List {j : Fin n // j ≠ pivot}) (x : Reg n) :
    bitSign (parityFanInValue x controls) = (controls.map fun j => bitSign (x j.val)).prod := by
  induction controls with
  | nil => rfl
  | cons j rest ih =>
    simp only [parityFanInValue, bitSign_xor, ih, List.map_cons, List.prod_cons]

/-- The fan-in controls are exactly the nonidentity sites other than the pivot. -/
def pauliProcessControls {n : ℕ} (a : Fin n → Fin 4) (pivot : Fin n) :
    List {j : Fin n // j ≠ pivot} :=
  ((Finset.univ.filter fun j => a j ≠ 0).subtype (fun j => j ≠ pivot)).toList

private theorem pauliProcessControls_length_le {n : ℕ} (a : Fin n → Fin 4) (pivot : Fin n) :
    (pauliProcessControls a pivot).length ≤ n := by
  rw [pauliProcessControls, Finset.length_toList, Finset.card_subtype]
  simpa only [Fintype.card_fin] using
    (Finset.card_filter_le (Finset.univ.filter fun j => a j ≠ 0) (fun j => j ≠ pivot)).trans
      (Finset.card_le_univ (Finset.univ.filter fun j => a j ≠ 0))

/-- The physical fan-in measures the product sign on precisely the nonidentity support. -/
theorem pauliProcessControls_sign {n : ℕ} (a : Fin n → Fin 4) (pivot : Fin n)
    (hp : a pivot ≠ 0) (x : Reg n) :
    replacementParitySign pivot (pauliProcessControls a pivot) x =
      ∏ i, if a i ≠ 0 then bitSign (x i) else 1 := by
  change bitSign (x pivot ^^ parityFanInValue x (pauliProcessControls a pivot)) = _
  rw [bitSign_xor, parity_sign_product, pauliProcessControls, Finset.prod_map_toList,
    Finset.prod_subtype_eq_prod_filter (s := Finset.univ.filter fun j => a j ≠ 0)
      (p := fun j => j ≠ pivot) (fun j => bitSign (x j))]
  have hset : ((Finset.univ.filter fun j => a j ≠ 0).filter fun j => j ≠ pivot) =
      (Finset.univ.erase pivot).filter (fun j => a j ≠ 0) := by
    ext j
    simp [and_comm]
  rw [hset, Finset.prod_filter, ← Finset.prod_erase_mul _ _ (Finset.mem_univ pivot), ite_eq_left hp, mul_comm]

/-- The diagonal Pauli used before the local basis change. -/
def zFrame (a : Fin 4) : Matrix Bool Bool ℂ :=
  if a = 0 then 1 else PauliZ

private theorem zFrameWord_diag {n : ℕ} (a : Fin n → Fin 4) :
    productMatrix (fun i => zFrame (a i)) =
      Matrix.diagonal (fun x : Reg n => ∏ i, if a i ≠ 0 then bitSign (x i) else 1) := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp only [Matrix.diagonal_apply_eq, productMatrix]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : a i = 0 <;> simp [zFrame, hi, PauliZ, bitSign]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    by_cases ha : a i = 0 <;> simp [zFrame, ha, PauliZ, hi]

private theorem phase_rotate_pauliX : phaseS * PauliX * phaseS.conjTranspose = pauliYBool := by
  ext i j
  cases i <;> cases j <;>
    norm_num [phaseS, PauliX, permMatrix, pauliYBool, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_bool, Matrix.diagonal_apply]

/-- Use the Hadamard basis for X, the phased Hadamard basis for Y, and identity otherwise. -/
def pauliProcessRotation (a : Fin 4) : Matrix.unitaryGroup Bool ℂ :=
  if a = 1 then ⟨Hadamard, hadamard_unitary⟩ else
    if a = 2 then ⟨phaseS, phaseS_unitary⟩ * ⟨Hadamard, hadamard_unitary⟩ else 1

private theorem pauliProcessRotation_z (a : Fin 4) :
    (pauliProcessRotation a).val * zFrame a * (pauliProcessRotation a).val.conjTranspose =
      pauliBool a := by
  fin_cases a
  · change (1 : Matrix Bool Bool ℂ) * 1 * (1 : Matrix Bool Bool ℂ).conjTranspose = 1
    simp
  · change Hadamard * PauliZ * Hadamard.conjTranspose = PauliX
    rw [hadamard_conjTranspose, hadamard_z_conjugation]
  · change (phaseS * Hadamard) * PauliZ * (phaseS * Hadamard).conjTranspose = pauliYBool
    rw [Matrix.conjTranspose_mul, hadamard_conjTranspose]
    calc
      _ = phaseS * (Hadamard * PauliZ * Hadamard) * phaseS.conjTranspose := by noncomm_ring
      _ = _ := by rw [hadamard_z_conjugation, phase_rotate_pauliX]
  · change (1 : Matrix Bool Bool ℂ) * PauliZ * (1 : Matrix Bool Bool ℂ).conjTranspose = PauliZ
    simp

/-- The tensor product of the physical local rotations turns the Z support into the original Pauli word. -/
theorem pauliProcessRotation_word {n : ℕ} (a : Fin n → Fin 4) :
    let U := productMatrix (fun i => (pauliProcessRotation (a i)).val)
    U * productMatrix (fun i => zFrame (a i)) * U.conjTranspose = pauliWord a := by
  dsimp only
  rw [productMatrix_adjoint, productMatrix_mul, productMatrix_mul]
  exact congrArg (fun B : Fin n → Matrix Bool Bool ℂ => productMatrix B)
    (funext fun i => pauliProcessRotation_z (a i))

private theorem pauliProcessRotation_unitary {n : ℕ} (a : Fin n → Fin 4) :
    let U := productMatrix (fun i => (pauliProcessRotation (a i)).val)
    U * U.conjTranspose = 1 := by
  dsimp only
  rw [productMatrix_adjoint, productMatrix_mul, ← productMatrix_one]
  congr 1
  funext i
  simpa only [Matrix.star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp (pauliProcessRotation (a i)).property

private theorem pauliParityDiagonal_eq {n : ℕ} (a : Fin n → Fin 4) (pivot : Fin n)
    (hp : a pivot ≠ 0) (s : ℝ) :
    Matrix.diagonal (fun x => ((2 : ℂ) ^ n)⁻¹ *
      (1 + (s : ℂ) * replacementParitySign pivot (pauliProcessControls a pivot) x)) =
      ((2 : ℂ) ^ n)⁻¹ • (1 + (s : ℂ) • productMatrix (fun i => zFrame (a i))) := by
  rw [zFrameWord_diag]
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [pauliProcessControls_sign a pivot hp, Matrix.smul_apply, smul_eq_mul]
  · simp [hxy, Matrix.smul_apply]

/-- Every signed Pauli alternative is a constant-output process using at most 4n physical
two-qubit gates on the system and two zero-initialized ancillary registers. -/
theorem exists_pauliAlternativeProcessCircuit {n : ℕ} (a : NonidentityPauli n) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ W : List (TwoQubitProcessGate (ProcessWire n)), W.length ≤ 4 * n ∧
      ∀ A : Matrix (Reg n) (Reg n) ℂ, evaluateProcessCircuit W A =
        constantOutputProcess (pauliAlternativeState a s) A := by
  have hp : ∃ pivot, a.val pivot ≠ 0 := by
    by_contra! hn
    exact a.property (funext hn)
  obtain ⟨pivot, hp⟩ := hp
  let controls := pauliProcessControls a.val pivot
  let R := fun i => pauliProcessRotation (a.val i)
  let U := productMatrix (fun i => (R i).val)
  obtain ⟨W, hlen, hW⟩ := exists_parityPreparation pivot controls hs
  have hrot := preparesProcessAncillas_replacementRotation hW R
  refine ⟨(W ++ replacementRotationWord R) ++ inputSwapWord n, ?_, fun A => ?_⟩
  · have hc := pauliProcessControls_length_le a.val pivot
    simp only [List.length_append, replacementRotationWord_length, inputSwapWord_length, hlen]
    dsimp only [controls]
    omega
  · rw [evaluateProcessCircuit_replacer hrot, rotatedProcessAncilla_marginal,
      parityPreparedState_marginal pivot controls hs, pauliParityDiagonal_eq a.val pivot hp]
    have hr : U * U.conjTranspose = 1 := pauliProcessRotation_unitary a.val
    have hz : U * productMatrix (fun i => zFrame (a.val i)) * U.conjTranspose =
        pauliWord a.val := pauliProcessRotation_word a.val
    congr 2
    change U * (((2 : ℂ) ^ n)⁻¹ • (1 + (s : ℂ) • _)) * U.conjTranspose = _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.add_mul, Matrix.smul_mul, hr, hz]
    rfl

/-- Every hard state used by conventional process learning is realized by a counted word. -/
theorem exists_hardPauliProcessCircuit {n : ℕ} {ρ : Matrix (Reg n) (Reg n) ℂ}
    (h : IsPauliLearningHardState ρ) :
    ∃ W : List (TwoQubitProcessGate (ProcessWire n)), W.length ≤ 4 * n ∧
      ∀ A : Matrix (Reg n) (Reg n) ℂ, evaluateProcessCircuit W A = constantOutputProcess ρ A := by
  cases h with
  | null =>
    obtain ⟨W, hlen, hW⟩ := exists_nullProcessCircuit n
    exact ⟨W, by omega, hW⟩
  | alternative a s hs =>
    have hbound : |s| ≤ 1 := by rw [hs]; norm_num
    exact exists_pauliAlternativeProcessCircuit a (abs_le.mp hbound)

/-- The conventional adaptive single-copy lower bound of Corollary 2 applies already to
constant-output circuits with 2n zero ancillas and at most 4n two-qubit gates. -/
theorem conventional_physicalProcess_sample_bound {X O : Type*} [Fintype X] [Fintype O]
    {n t : ℕ} (hn : 0 < n) (input : FinDist X) (states : X → Matrix (Reg n) (Reg n) ℂ)
    (hstates : ∀ x, (states x).trace = 1) (policy : ConventionalPauliPolicy n t O)
    (model : (Fin t → O) → X → Matrix (Reg n) (Reg n) ℂ) (δ : ℝ)
    (herror : ∀ (W : List (TwoQubitProcessGate (ProcessWire n))) (ρ : Matrix (Reg n) (Reg n) ℂ)
        (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      W.length ≤ 4 * n →
      (∀ A, evaluateProcessCircuit W A = constantOutputProcess ρ A) →
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 <
          ∑ x, input.prob x * (model leaf x - evaluateProcessCircuit W (states x)).traceNorm)) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) := by
  apply constant_hard_process_learning_sample_bound_quarter hn input policy model δ
  intro ρ hρ htr hhard
  obtain ⟨W, hlen, hW⟩ := exists_hardPauliProcessCircuit hhard
  have hout (x : X) : evaluateProcessCircuit W (states x) = ρ :=
    (hW _).trans (constantOutputProcess_apply_state ρ (states x) (hstates x))
  simpa only [hout] using herror W ρ hρ htr hlen hW

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
