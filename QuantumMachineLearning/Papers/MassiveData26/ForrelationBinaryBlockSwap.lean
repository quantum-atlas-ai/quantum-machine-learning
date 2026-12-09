module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationLocalQueries
public import Qatlib.Concepts.CircuitImpl.MultiControl.BarencoSharp
public import Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords.NativeLittleEndian
public import Mathlib.Data.Nat.Size

/-!
# Local implementation of a numbered Forrelation block swap

The logical block labels occupy the first addresses of a binary
register. A pinned Gray-code synthesis implements their transposition
and fixes the padded labels. Lifting the resulting one-qubit and CNOT
word leaves the interference and oracle address registers untouched.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.CircuitImpl.MultiControl (cor76_gray_pair_table)
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GateTables.GrayUniversal (grayDifference)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth (twoLevelMatrix)
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords (sourceLEEquiv sourceLEEquiv_decode)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (Run GateCount QueryCount)

noncomputable section
@[expose] public section

/-- Binary encoding of the original k+1 block labels in the first
k+1 states of a register of minimal width. -/
def forrelationBlockEncoding (k : ℕ) : Fin (k + 1) ↪ Reg (Nat.size k) :=
  (Fin.castLEEmb (Nat.lt_size_self k)).trans (sourceLEEquiv (Nat.size k)).symm.toEmbedding

/-- The bit representation decodes to the original label as a natural number. -/
theorem forrelationBlockEncoding_val (k : ℕ) (b : Fin (k + 1)) :
    (sourceLEEquiv (Nat.size k) (forrelationBlockEncoding k b)).val = b.val := by
  change ((sourceLEEquiv (Nat.size k)) ((sourceLEEquiv (Nat.size k)).symm
    (Fin.castLE (Nat.lt_size_self k) b))).val = b.val
  rw [Equiv.apply_symm_apply]
  rfl

/-- The original zero block is encoded as the all-zero register. -/
theorem forrelationBlockEncoding_zero (k : ℕ) :
    forrelationBlockEncoding k 0 = ZeroStr (Nat.size k) := by
  funext i
  change (sourceLEEquiv (Nat.size k)).symm (Fin.castLE (Nat.lt_size_self k) (0 : Fin (k + 1))) i = false
  rw [sourceLEEquiv_decode]
  simp

/-- The pinned Gray-code bound specialized to a swap on w binary wires. -/
def forrelationBlockSwapGateBound (w : ℕ) : ℕ :=
  (2 * w - 1) * (48 * w * w + 2 * (w - 1) + 3701)

private theorem twoLevel_pauliX_eq_swap {I : Type} [DecidableEq I] {a b : I} (hab : a ≠ b) :
    twoLevelMatrix (.pair a b PauliX) = permMatrix (Equiv.swap a b) := by
  ext i j
  by_cases hj : j = a
  · subst j
    by_cases hi : i = a <;> by_cases hi' : i = b <;>
      simp_all [twoLevelMatrix, permMatrix, Equiv.swap_apply_left, PauliX]
  · by_cases hj' : j = b
    · subst j
      by_cases hi : i = a <;> by_cases hi' : i = b <;>
        simp_all [twoLevelMatrix, permMatrix, Equiv.swap_apply_right, PauliX]
    · rw [permMatrix, Matrix.of_apply, Equiv.swap_apply_of_ne_of_ne hj hj']
      by_cases hi : i = a
      · subst i
        simp [twoLevelMatrix, hj, hj', Ne.symm hj]
      · by_cases hi' : i = b
        · subst i
          simp [twoLevelMatrix, hab.symm, hj, hj', Ne.symm hj']
        · simp [twoLevelMatrix, hi, hi']

private theorem compile_reg_transposition (w : ℕ) (a b : Reg w) :
    ∃ gs : List (ReflectionGate w),
      reflectionLegal gs ∧ gs.length ≤ forrelationBlockSwapGateBound w ∧
        reflectionProgramMatrix gs = permMatrix (Equiv.swap a b) := by
  by_cases hab : a = b
  · subst b
    refine ⟨[], by simp [reflectionLegal], by simp, ?_⟩
    ext x y
    simp [reflectionProgramMatrix, Equiv.swap_self, permMatrix, Matrix.one_apply]
  cases w with
  | zero =>
    exact (hab (funext fun i => Fin.elim0 i)).elim
  | succ w =>
    obtain ⟨gs, hgs, hlen, hrun⟩ := cor76_gray_pair_table a b hab PauliX pauliX_unitary
    have hc : (grayDifference a b).card ≤ w + 1 := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ (grayDifference a b)
    have hlen' : gs.length ≤ forrelationBlockSwapGateBound (w + 1) := by
      unfold forrelationBlockSwapGateBound
      rw [Nat.add_sub_cancel]
      exact hlen.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 hc) 1))
    refine ⟨gs, hgs, hlen', ?_⟩
    ext i j
    have h := congrFun (hrun (Ket j)) i
    rw [run_reflectionCompile, twoLevel_pauliX_eq_swap hab] at h
    change ApplyGate (reflectionProgramMatrix gs) (Ket j) i = ApplyGate (permMatrix (Equiv.swap a b)) (Ket j) i at h
    simpa only [applyGate_eq_mulVec_ket] using h

/-- An elementary word implements the exact transposition on the
padded binary register. It uses only single-qubit gates and CNOTs. -/
theorem forrelationBlockSwap_compiled (k : ℕ) (b : Fin (k + 1)) :
    ∃ gs : List (ReflectionGate (Nat.size k)),
      reflectionLegal gs ∧ GateCount (reflectionCompile gs) ≤ forrelationBlockSwapGateBound (Nat.size k) ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      reflectionProgramMatrix gs = permMatrix (Equiv.swap (forrelationBlockEncoding k 0) (forrelationBlockEncoding k b)) := by
  obtain ⟨gs, hgs, hlen, hmat⟩ :=
    compile_reg_transposition (Nat.size k) (forrelationBlockEncoding k 0) (forrelationBlockEncoding k b)
  exact ⟨gs, hgs, (gateCount_reflectionCompile gs).trans_le hlen, queryCount_reflectionCompile gs, hmat⟩

/-- Lifting the block permutation preserves the exact original labels. -/
theorem forrelationBlockEncoding_swap (k : ℕ) (a b : Fin (k + 1)) :
    Equiv.swap (forrelationBlockEncoding k 0) (forrelationBlockEncoding k b) (forrelationBlockEncoding k a) =
      forrelationBlockEncoding k (Equiv.swap (0 : Fin (k + 1)) b a) := by
  simp only [Equiv.swap_apply_def, Function.Embedding.apply_eq_iff_eq]
  split_ifs <;> rfl

/-- A padded register state outside the legal label range is fixed by
the compiled transposition. -/
theorem forrelationBlockSwap_fixes_padding (k : ℕ) (b : Fin (k + 1)) (x : Reg (Nat.size k))
    (hx : k + 1 ≤ (sourceLEEquiv (Nat.size k) x).val) :
    Equiv.swap (forrelationBlockEncoding k 0) (forrelationBlockEncoding k b) x = x := by
  have hne (a : Fin (k + 1)) : x ≠ forrelationBlockEncoding k a := by
    intro h
    rw [h, forrelationBlockEncoding_val] at hx
    exact (Nat.not_le_of_lt a.isLt) hx
  exact Equiv.swap_apply_of_ne_of_ne (hne 0) (hne b)

/-- The physically padded block selector and the unchanged data registers. -/
abbrev ForrelationBinaryWorkspace (n k : ℕ) := Reg (Nat.size k) × (Bool × Fin (2 ^ n))

/-- The binary block gate word, acting trivially on the interference and
address registers. The list ordering agrees with the numbered oracle word. -/
def forrelationBinaryBlockWord (n k : ℕ) (gs : List (ReflectionGate (Nat.size k))) :
    List (AdjointStep (ForrelationBinaryWorkspace n k)) :=
  gs.reverse.map (fun g => .gate (TensorGate (reflectionGateMatrix g) (1 : Matrix (Bool × Fin (2 ^ n)) _ ℂ)))

/-- A block gate word is query-free, preserves the local gate count,
and evaluates to the elementary block circuit tensored with identity. -/
theorem forrelationBinaryBlockWord_resources (n k : ℕ) (gs : List (ReflectionGate (Nat.size k)))
    (hgs : reflectionLegal gs) (oracle : Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ) :
    WellFormedAdjointCircuit (forrelationBinaryBlockWord n k gs) ∧
      adjointQueryCount (forrelationBinaryBlockWord n k gs) = 0 ∧
      adjointGateCount (forrelationBinaryBlockWord n k gs) = gs.length ∧
      evaluate oracle (forrelationBinaryBlockWord n k gs) =
        TensorGate (reflectionProgramMatrix gs) (1 : Matrix (Bool × Fin (2 ^ n)) _ ℂ) := by
  induction gs with
  | nil =>
    simp [forrelationBinaryBlockWord, WellFormedAdjointCircuit.nil, adjointQueryCount, adjointGateCount,
      evaluate, reflectionProgramMatrix, tensorGate_one]
  | cons g gs ih =>
    have h₀ : reflectionGateLegal g := hgs g List.mem_cons_self
    have hg := tensorGate_unitary (reflectionGateMatrix_mem_unitary h₀)
      (one_mem (Matrix.unitaryGroup (Bool × Fin (2 ^ n)) ℂ))
    have h := ih (fun c hc => hgs c (List.mem_cons_of_mem _ hc))
    have he : forrelationBinaryBlockWord n k (g :: gs) =
        forrelationBinaryBlockWord n k gs ++
          [.gate (TensorGate (reflectionGateMatrix g) (1 : Matrix (Bool × Fin (2 ^ n)) _ ℂ))] := by
      simp [forrelationBinaryBlockWord, List.reverse_cons]
    rw [he, evaluate_append, h.2.2.2, reflectionProgramMatrix, WellFormedAdjointCircuit.append_iff,
      adjointQueryCount_append, adjointGateCount_append, h.2.1, h.2.2.1]
    simp [h.1, hg, WellFormedAdjointCircuit.nil, adjointQueryCount, adjointGateCount, evaluate, instructionMatrix,
      tensorGate_mul]

/-- The actual encoded workspace word enacts the original block swap on
every encoded label and leaves its interference-address state unchanged. -/
theorem forrelationBinaryBlockSwap_exists (n k : ℕ) (b : Fin (k + 1)) :
    ∃ word : List (AdjointStep (ForrelationBinaryWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 0 ∧
      adjointGateCount word ≤ forrelationBlockSwapGateBound (Nat.size k) ∧
      ∀ (oracle : Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ) (a : Fin (k + 1))
        (ψ : QState (Bool × Fin (2 ^ n))),
        ApplyGate (evaluate oracle word) (TensorState (Ket (forrelationBlockEncoding k a)) ψ) =
          TensorState (Ket (forrelationBlockEncoding k (Equiv.swap (0 : Fin (k + 1)) b a))) ψ := by
  obtain ⟨gs, hgs, hlen, _, hmat⟩ := forrelationBlockSwap_compiled k b
  let W := forrelationBinaryBlockWord n k gs
  have h := forrelationBinaryBlockWord_resources n k gs hgs (1 : Matrix (ForrelationBinaryWorkspace n k) _ ℂ)
  refine ⟨W, h.1, h.2.1, h.2.2.1.trans_le ((gateCount_reflectionCompile gs).symm.trans_le hlen), ?_⟩
  intro oracle a ψ
  change ApplyGate (evaluate oracle (forrelationBinaryBlockWord n k gs)) _ = _
  rw [(forrelationBinaryBlockWord_resources n k gs hgs oracle).2.2.2, hmat, applyGate_tensorGate, applyGate_one,
    applyGate_permMatrix_ket (σ := Equiv.swap (forrelationBlockEncoding k 0) (forrelationBlockEncoding k b))
      (fun x => Equiv.swapCore_swapCore x (forrelationBlockEncoding k 0) (forrelationBlockEncoding k b)),
    forrelationBlockEncoding_swap]

end
end
end QuantumMachineLearning.Papers.MassiveData26
