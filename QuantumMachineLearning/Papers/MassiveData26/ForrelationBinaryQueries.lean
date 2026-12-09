module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryBlockSwap

/-!
# The numbered Forrelation interferometer on a binary block register

The circuit uses compiled swaps, the already local address words, and
the padded numbered oracle. Its accepting event ignores the block bits,
and its well-formed elementary gate word preserves the original promise
statistic.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select select_unitary)
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords (sourceLEEquiv)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- The padded oracle uses the source block phase on legal labels and
the identity on unused binary labels. -/
def forrelationBinaryOracle (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ :=
  select fun a =>
    if ha : (sourceLEEquiv (Nat.size k) a).val < k + 1 then
      forrelationControlled (forrelationBlockPhase n k o ⟨_, ha⟩)
    else 1

/-- The padded oracle is unitary also on the unused labels. -/
theorem forrelationBinaryOracle_unitary (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    forrelationBinaryOracle n k o ∈ Matrix.unitaryGroup (ForrelationBinaryWorkspace n k) ℂ := by
  unfold forrelationBinaryOracle
  apply select_unitary
  intro a
  split
  · exact forrelationControlled_unitary (forrelationBlockPhase_unitary n k o _)
  · exact one_mem _

/-- The padded oracle agrees with the numbered query on every legal binary label. -/
theorem forrelation_binary_oracle_on_label (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    (b : Fin (k + 1)) (ψ : QState (Bool × Fin (2 ^ n))) :
    ApplyGate (forrelationBinaryOracle n k o) (TensorState (Ket (forrelationBlockEncoding k b)) ψ) =
      TensorState (Ket (forrelationBlockEncoding k b))
        (ApplyGate (forrelationControlled (forrelationBlockPhase n k o b)) ψ) := by
  rw [forrelationBinaryOracle, forrelation_selected_gate_on_basis]
  simp only [forrelationBlockEncoding_val, dite_eq_left b.isLt, Fin.eta]

/-- Semantics supplied by the compiled block word on each legal label. -/
def ForrelationBinarySwapOnBasis (n k : ℕ) (b : Fin (k + 1))
    (word : List (AdjointStep (ForrelationBinaryWorkspace n k))) : Prop :=
  ∀ (oracle : Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ)
    (a : Fin (k + 1)) (ψ : QState (Bool × Fin (2 ^ n))),
      ApplyGate (evaluate oracle word) (TensorState (Ket (forrelationBlockEncoding k a)) ψ) =
        TensorState (Ket (forrelationBlockEncoding k (Equiv.swap (0 : Fin (k + 1)) b a))) ψ

/-- A numbered phase query on the binary block register, with both
compiled swaps and the per-wire controlled address mixer. -/
def forrelationBinaryQueryStep (n k : ℕ)
    (swaps : Fin (k + 1) → List (AdjointStep (ForrelationBinaryWorkspace n k))) (b : Fin (k + 1)) :
    List (AdjointStep (ForrelationBinaryWorkspace n k)) :=
  swaps b ++ [.forward] ++ swaps b ++
    if b.val < k then forrelationAddressWord (Reg (Nat.size k)) n true else []

private theorem binary_query_step_on_basis (n k : ℕ)
    (swaps : Fin (k + 1) → List (AdjointStep (ForrelationBinaryWorkspace n k))) (b : Fin (k + 1))
    (hswap : ForrelationBinarySwapOnBasis n k b (swaps b))
    (o : Fin ((k + 1) * 2 ^ n) → Bool) (ψ : QState (Bool × Fin (2 ^ n))) :
    ApplyGate (evaluate (forrelationBinaryOracle n k o) (forrelationBinaryQueryStep n k swaps b))
      (TensorState (Ket (forrelationBlockEncoding k 0)) ψ) =
      TensorState (Ket (forrelationBlockEncoding k 0))
        (ApplyGate (forrelationControlled (forrelationQueryFactor (forrelationHadamard n)
          (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))) b)) ψ) := by
  let oracle := forrelationBinaryOracle n k o
  have hmix : evaluate oracle (if b.val < k then forrelationAddressWord (Reg (Nat.size k)) n true else []) =
      TensorGate (1 : Matrix (Reg (Nat.size k)) (Reg (Nat.size k)) ℂ)
        (forrelationControlled (forrelationBlockMixer n k b)) := by
    by_cases hb : b.val < k
    · rw [ite_eq_left hb, forrelationAddressWord_evaluate, forrelationBlockMixer, ite_eq_left hb]
      rfl
    · rw [ite_eq_right hb, evaluate, forrelationBlockMixer, ite_eq_right hb, forrelationControlled_one, tensorGate_one]
  unfold ForrelationBinarySwapOnBasis at hswap
  change ApplyGate (evaluate oracle (forrelationBinaryQueryStep n k swaps b)) _ = _
  simp only [forrelationBinaryQueryStep, evaluate_append, hmix, evaluate, instructionMatrix, mul_one,
    Matrix.mul_assoc, applyGate_mul, applyGate_tensorGate, applyGate_one, hswap,
    Equiv.swap_apply_left]
  rw [forrelation_binary_oracle_on_label]
  simp only [hswap, Equiv.swap_apply_right]
  rw [forrelationQueryFactor, forrelationControlled_mul, applyGate_mul]
  rfl

private def binaryInterferenceGate (n k : ℕ) :
    Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ :=
  TensorGate (1 : Matrix (Reg (Nat.size k)) (Reg (Nat.size k)) ℂ)
    (TensorGate Hadamard (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))

/-- The padded interferometer combines the elementary swaps with the
already-local address and interference gates. -/
@[no_expose] def forrelationBinaryQueryWord (n k : ℕ)
    (swaps : Fin (k + 1) → List (AdjointStep (ForrelationBinaryWorkspace n k))) :
    List (AdjointStep (ForrelationBinaryWorkspace n k)) :=
  [.gate (binaryInterferenceGate n k)] ++
    (List.ofFn (forrelationBinaryQueryStep n k swaps)).flatten ++
    [.gate (binaryInterferenceGate n k)] ++ forrelationAddressWord (Reg (Nat.size k)) n false

private theorem binary_query_steps_on_basis (n k : ℕ)
    (swaps : Fin (k + 1) → List (AdjointStep (ForrelationBinaryWorkspace n k)))
    (hswaps : ∀ b, ForrelationBinarySwapOnBasis n k b (swaps b))
    (o : Fin ((k + 1) * 2 ^ n) → Bool) (bs : List (Fin (k + 1))) :
    ∀ ψ : QState (Bool × Fin (2 ^ n)), ∃ φ : QState (Bool × Fin (2 ^ n)),
      ApplyGate (evaluate (forrelationBinaryOracle n k o) (bs.flatMap (forrelationBinaryQueryStep n k swaps)))
        (TensorState (Ket (forrelationBlockEncoding k 0)) ψ) =
          TensorState (Ket (forrelationBlockEncoding k 0)) φ ∧
      ApplyGate (evaluate (forrelationNumberedOracle n k o) (bs.flatMap (forrelationNumberedStep n k)))
        (TensorState (Ket (0 : Fin (k + 1))) ψ) = TensorState (Ket (0 : Fin (k + 1))) φ := by
  induction bs with
  | nil =>
    intro ψ
    exact ⟨ψ, applyGate_one _, applyGate_one _⟩
  | cons b bs ih =>
    intro ψ
    obtain ⟨φ, hb, hn⟩ := ih ψ
    let χ := ApplyGate (forrelationControlled (forrelationQueryFactor (forrelationHadamard n)
      (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))) b)) φ
    refine ⟨χ, ?_, ?_⟩
    · rw [List.flatMap_cons, evaluate_append, applyGate_mul, hb,
        binary_query_step_on_basis n k swaps b (hswaps b)]
    · rw [List.flatMap_cons, evaluate_append, applyGate_mul, hn, forrelationNumberedStep_on_basis]

private theorem binary_query_word_on_basis (n k : ℕ)
    (swaps : Fin (k + 1) → List (AdjointStep (ForrelationBinaryWorkspace n k)))
    (hswaps : ∀ b, ForrelationBinarySwapOnBasis n k b (swaps b))
    (o : Fin ((k + 1) * 2 ^ n) → Bool) (ψ : QState (Bool × Fin (2 ^ n))) :
    ∃ φ : QState (Bool × Fin (2 ^ n)),
      ApplyGate (evaluate (forrelationBinaryOracle n k o) (forrelationBinaryQueryWord n k swaps))
        (TensorState (Ket (forrelationBlockEncoding k 0)) ψ) =
          TensorState (Ket (forrelationBlockEncoding k 0)) φ ∧
      ApplyGate (evaluate (forrelationNumberedOracle n k o) (forrelationNumberedWord n k))
        (TensorState (Ket (0 : Fin (k + 1))) ψ) = TensorState (Ket (0 : Fin (k + 1))) φ := by
  let H := TensorGate Hadamard ((forrelationHadamard n).map Complex.ofReal)
  let h := TensorGate Hadamard (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
  obtain ⟨φ, hb, hn⟩ := binary_query_steps_on_basis n k swaps hswaps o
    (List.ofFn (fun b : Fin (k + 1) => b)) (ApplyGate H ψ)
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def] at hb hn
  have hend : binaryInterferenceGate n k *
      evaluate (forrelationBinaryOracle n k o) (forrelationAddressWord (Reg (Nat.size k)) n false) =
      TensorGate (1 : Matrix (Reg (Nat.size k)) (Reg (Nat.size k)) ℂ) H := by
    rw [forrelationAddressWord_evaluate]
    simp [binaryInterferenceGate, tensorGate_mul, H]
  refine ⟨ApplyGate h φ, ?_, ?_⟩
  · simp only [forrelationBinaryQueryWord, evaluate_append, evaluate, instructionMatrix, mul_one,
      Matrix.mul_assoc]
    rw [hend]
    simp only [applyGate_mul, applyGate_tensorGate, applyGate_one]
    rw [hb]
    simp only [binaryInterferenceGate, applyGate_tensorGate, applyGate_one, h]
  · simp only [forrelationNumberedWord, evaluate_append, evaluate, instructionMatrix, mul_one,
      applyGate_mul, applyGate_tensorGate, applyGate_one]
    rw [hn]
    simp only [applyGate_tensorGate, applyGate_one, h]

private theorem binary_query_step_resources (n k : ℕ)
    (swaps : Fin (k + 1) → List (AdjointStep (ForrelationBinaryWorkspace n k))) (b : Fin (k + 1))
    (hw : WellFormedAdjointCircuit (swaps b)) (hq : adjointQueryCount (swaps b) = 0)
    (hg : adjointGateCount (swaps b) ≤ forrelationBlockSwapGateBound (Nat.size k)) :
    WellFormedAdjointCircuit (forrelationBinaryQueryStep n k swaps b) ∧
      adjointQueryCount (forrelationBinaryQueryStep n k swaps b) = 1 ∧
      adjointGateCount (forrelationBinaryQueryStep n k swaps b) ≤
        2 * forrelationBlockSwapGateBound (Nat.size k) + n := by
  have hm := forrelationAddressWord_resources (Reg (Nat.size k)) n true
  by_cases hb : b.val < k <;>
    simp [forrelationBinaryQueryStep, hb, hw, hq, adjointQueryCount_append,
      adjointGateCount_append, adjointQueryCount, adjointGateCount, hm.1, hm.2.1, hm.2.2]
  all_goals omega

private theorem binary_query_word_resources (n k : ℕ)
    (swaps : Fin (k + 1) → List (AdjointStep (ForrelationBinaryWorkspace n k)))
    (hw : ∀ b, WellFormedAdjointCircuit (swaps b)) (hq : ∀ b, adjointQueryCount (swaps b) = 0)
    (hg : ∀ b, adjointGateCount (swaps b) ≤ forrelationBlockSwapGateBound (Nat.size k)) :
    WellFormedAdjointCircuit (forrelationBinaryQueryWord n k swaps) ∧
      adjointQueryCount (forrelationBinaryQueryWord n k swaps) = k + 1 ∧
      adjointGateCount (forrelationBinaryQueryWord n k swaps) ≤
        2 + (k + 1) * (2 * forrelationBlockSwapGateBound (Nat.size k) + n) + n := by
  let G := 2 * forrelationBlockSwapGateBound (Nat.size k) + n
  have h (bs : List (Fin (k + 1))) :
      WellFormedAdjointCircuit (bs.flatMap (forrelationBinaryQueryStep n k swaps)) ∧
        adjointQueryCount (bs.flatMap (forrelationBinaryQueryStep n k swaps)) = bs.length ∧
        adjointGateCount (bs.flatMap (forrelationBinaryQueryStep n k swaps)) ≤ bs.length * G := by
    induction bs with
    | nil => simp [WellFormedAdjointCircuit.nil, adjointQueryCount, adjointGateCount]
    | cons b bs ih =>
      have hs := binary_query_step_resources n k swaps b (hw b) (hq b) (hg b)
      simp only [List.flatMap_cons, WellFormedAdjointCircuit.append_iff, adjointQueryCount_append,
        adjointGateCount_append, List.length_cons, hs.1, hs.2.1, ih.1, ih.2.1, true_and, Nat.add_comm 1,
        Nat.succ_mul]
      exact (Nat.add_le_add hs.2.2 ih.2.2).trans_eq (Nat.add_comm _ _)
  have hmid := h (List.ofFn (fun b : Fin (k + 1) => b))
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def, List.length_ofFn] at hmid
  have haddr := forrelationAddressWord_resources (Reg (Nat.size k)) n false
  have hi : binaryInterferenceGate n k ∈ Matrix.unitaryGroup (ForrelationBinaryWorkspace n k) ℂ :=
    tensorGate_unitary (one_mem _) (tensorGate_unitary hadamard_unitary (one_mem _))
  refine ⟨?_, ?_, ?_⟩
  · simp only [forrelationBinaryQueryWord, WellFormedAdjointCircuit.append_iff,
      WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.nil, hmid.1, haddr.1, hi, and_true]
  · simp only [forrelationBinaryQueryWord, adjointQueryCount_append, adjointQueryCount,
      hmid.2.1, haddr.2.1, Nat.zero_add, Nat.add_zero]
  · simp only [forrelationBinaryQueryWord, adjointGateCount_append, adjointGateCount, haddr.2.2]
    have hm : adjointGateCount (List.ofFn (forrelationBinaryQueryStep n k swaps)).flatten ≤
        (k + 1) * (2 * forrelationBlockSwapGateBound (Nat.size k) + n) := hmid.2.2
    omega

/-- A single binary-register interferometer achieves the source
acceptance statistic, calls the numbered oracle exactly once per block,
and has an explicit one-qubit, two-qubit and block-synthesis gate bound. -/
theorem forrelation_binary_numbered_query_word (n k : ℕ) :
    ∃ word : List (AdjointStep (ForrelationBinaryWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = k + 1 ∧
      adjointGateCount word ≤ 2 + (k + 1) * (2 * forrelationBlockSwapGateBound (Nat.size k) + n) + n ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool,
        MeasureProb (ApplyGate (evaluate (forrelationBinaryOracle n k o) word)
          (TensorState (Ket (forrelationBlockEncoding k 0)) (Ket (false, forrelationUniformAddress n))))
          (Finset.univ ×ˢ (Finset.univ.filter fun x : Bool × Fin (2 ^ n) => x.1 = false)) =
            (1 + forrelationOracleScore n (k + 1) o) / 2 := by
  choose swaps hw hq hg hs using forrelationBinaryBlockSwap_exists n k
  have hs' (b : Fin (k + 1)) : ForrelationBinarySwapOnBasis n k b (swaps b) := hs b
  have h := binary_query_word_resources n k swaps hw hq hg
  refine ⟨forrelationBinaryQueryWord n k swaps, h.1, h.2.1, h.2.2, ?_⟩
  intro o
  let ψ := Ket (false, forrelationUniformAddress n)
  let S := Finset.univ.filter fun x : Bool × Fin (2 ^ n) => x.1 = false
  obtain ⟨φ, hb, hn⟩ := binary_query_word_on_basis n k swaps hs' o ψ
  have hsrc := forrelationNumberedWord_acceptance n k o
  have he : Ket ((0 : Fin (k + 1)), (false, forrelationUniformAddress n)) = TensorState (Ket 0) ψ := by
    funext x
    obtain ⟨a, b⟩ := x
    by_cases ha : a = 0 <;> by_cases hb' : b = (false, forrelationUniformAddress n) <;>
      simp [Qatlib.Foundations.PureStateMath.Ket, tensorState_apply, ha, hb', ψ]
  change MeasureProb (ApplyGate (evaluate (forrelationBinaryOracle n k o) (forrelationBinaryQueryWord n k swaps))
    (TensorState (Ket (forrelationBlockEncoding k 0)) ψ)) (Finset.univ ×ˢ S) = _
  rw [hb, measureProb_tensorState_right (normalized_ket _)]
  rw [he, hn, forrelationNumberedEvent, measureProb_tensorState_right (normalized_ket _)] at hsrc
  exact hsrc

end
end
end QuantumMachineLearning.Papers.MassiveData26
