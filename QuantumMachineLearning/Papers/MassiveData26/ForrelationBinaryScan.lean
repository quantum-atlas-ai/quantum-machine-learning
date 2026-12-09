module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryQueries
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Binary block traversal for the numbered Forrelation circuit

The source oracle retains its usual binary address. Between successive
queries the fixed word flips only the bits that change in consecutive
block labels. Charging changes of bit i to increments of the quotient
by 2^i bounds the entire address traversal by a linear function of the
number of blocks.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth (knownAddressFlips knownAddressFlips_spec knownFlipSteps)
open Qatlib.Concepts.MatrixAccess.MatrixBackend.NativeWords (sourceLEEquiv sourceLEEquiv_decode)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- The existing block coordinate is the usual bit of the source index. -/
theorem forrelationBlockEncoding_bit (k : ℕ) (b : Fin (k + 1)) (i : Fin (Nat.size k)) :
    forrelationBlockEncoding k b i = b.val.testBit i.val := by
  change (sourceLEEquiv (Nat.size k)).symm (Fin.castLE (Nat.lt_size_self k) b) i = _
  rw [sourceLEEquiv_decode]
  rfl

/-- A potential accounting for every possible carry into an address wire. -/
def forrelationBlockCarryPotential (w b : ℕ) : ℕ :=
  ∑ i : Fin w, b / 2 ^ i.val

/-- The sum of the binary quotient counters is at most twice the address. -/
theorem forrelation_block_carry_potential_bound (w b : ℕ) :
    forrelationBlockCarryPotential w b ≤ 2 * b := by
  induction w generalizing b with
  | zero => simp [forrelationBlockCarryPotential]
  | succ w ih =>
    have he : forrelationBlockCarryPotential (w + 1) b =
        b + forrelationBlockCarryPotential w (b / 2) := by
      unfold forrelationBlockCarryPotential
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ,
        Nat.div_div_eq_div_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.mul_comm (2 ^ i.val) 2]
    rw [he]
    have h := ih (b / 2)
    have hdiv : b / 2 * 2 ≤ b := Nat.div_mul_le_self b 2
    omega

private theorem successor_bit_charge (b i : ℕ) :
    (if b.testBit i ≠ (b + 1).testBit i then 1 else 0) + b / 2 ^ i ≤ (b + 1) / 2 ^ i := by
  have hm : b / 2 ^ i ≤ (b + 1) / 2 ^ i := Nat.div_le_div_right (Nat.le_succ b)
  by_cases h : b.testBit i = (b + 1).testBit i
  · rw [ite_eq_right (fun hne => hne h), zero_add]
    exact hm
  · have hs : b / 2 ^ i ≠ (b + 1) / 2 ^ i := by
      intro hq
      apply h
      simp only [Nat.testBit_eq_decide_div_mod_eq, hq]
    rw [ite_eq_left h]
    omega

private theorem address_flips_length_eq {w : ℕ} (a b : Reg w) :
    (knownAddressFlips a b).length = ∑ i : Fin w, if a i ≠ b i then 1 else 0 := by
  simp only [knownAddressFlips, knownFlipSteps, List.length_map, Finset.length_toList]
  rw [Finset.card_filter]

/-- The binary motion from a successor label to its predecessor is charged
to the increase of the quotient potential, including all carry bits. -/
theorem forrelation_block_successor_flip_charge (k b : ℕ) (h : b + 1 ≤ k) :
    (knownAddressFlips (forrelationBlockEncoding k ⟨b + 1, by omega⟩)
      (forrelationBlockEncoding k ⟨b, by omega⟩)).length +
      forrelationBlockCarryPotential (Nat.size k) b ≤
        forrelationBlockCarryPotential (Nat.size k) (b + 1) := by
  rw [address_flips_length_eq]
  unfold forrelationBlockCarryPotential
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [forrelationBlockEncoding_bit]
  simpa only [ne_comm] using successor_bit_charge b i.val

/-- Move the block label using one Pauli X per changed address coordinate. -/
def forrelationBinaryMove (n k : ℕ) (a b : Fin (k + 1)) :
    List (AdjointStep (ForrelationBinaryWorkspace n k)) :=
  forrelationBinaryBlockWord n k (knownAddressFlips (forrelationBlockEncoding k a) (forrelationBlockEncoding k b))

/-- A motion is query-free, restores no extra register, and realizes
the requested transition on the actual block basis states. -/
theorem forrelationBinaryMove_spec (n k : ℕ) (a b : Fin (k + 1)) :
    WellFormedAdjointCircuit (forrelationBinaryMove n k a b) ∧
      adjointQueryCount (forrelationBinaryMove n k a b) = 0 ∧
      adjointGateCount (forrelationBinaryMove n k a b) =
        (knownAddressFlips (forrelationBlockEncoding k a) (forrelationBlockEncoding k b)).length ∧
      ∀ oracle ψ, ApplyGate (evaluate oracle (forrelationBinaryMove n k a b))
        (TensorState (Ket (forrelationBlockEncoding k a)) ψ) =
          TensorState (Ket (forrelationBlockEncoding k b)) ψ := by
  let gs := knownAddressFlips (forrelationBlockEncoding k a) (forrelationBlockEncoding k b)
  have hs := knownAddressFlips_spec (forrelationBlockEncoding k a) (forrelationBlockEncoding k b)
  have hr := forrelationBinaryBlockWord_resources n k gs hs.1 1
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_⟩
  intro oracle ψ
  rw [forrelationBinaryMove, (forrelationBinaryBlockWord_resources n k gs hs.1 oracle).2.2.2,
    applyGate_tensorGate, applyGate_one, ← run_reflectionCompile gs, hs.2.2]

private def scanVisit (n k : ℕ) (b : Fin (k + 1)) :
    List (AdjointStep (ForrelationBinaryWorkspace n k)) :=
  [.forward] ++ if b.val < k then forrelationAddressWord (Reg (Nat.size k)) n true else []

private theorem scan_visit_counts (n k : ℕ) (b : Fin (k + 1)) :
    WellFormedAdjointCircuit (scanVisit n k b) ∧ adjointQueryCount (scanVisit n k b) = 1 ∧
      adjointGateCount (scanVisit n k b) ≤ n := by
  have h := forrelationAddressWord_resources (Reg (Nat.size k)) n true
  by_cases hb : b.val < k <;>
    simp [scanVisit, hb, adjointQueryCount, adjointGateCount, h.1, h.2.1, h.2.2]

private theorem scan_visit_action (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    (b : Fin (k + 1)) (ψ : QState (Bool × Fin (2 ^ n))) :
    ApplyGate (evaluate (forrelationBinaryOracle n k o) (scanVisit n k b))
      (TensorState (Ket (forrelationBlockEncoding k b)) ψ) =
    TensorState (Ket (forrelationBlockEncoding k b))
      (ApplyGate (forrelationControlled (forrelationQueryFactor (forrelationHadamard n)
        (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))) b)) ψ) := by
  let oracle := forrelationBinaryOracle n k o
  have hmix : evaluate oracle (if b.val < k then forrelationAddressWord (Reg (Nat.size k)) n true else []) =
      TensorGate (1 : Matrix (Reg (Nat.size k)) _ ℂ) (forrelationControlled (forrelationBlockMixer n k b)) := by
    by_cases hb : b.val < k
    · rw [ite_eq_left hb, forrelationAddressWord_evaluate, forrelationBlockMixer, ite_eq_left hb]
      rfl
    · rw [ite_eq_right hb, evaluate, forrelationBlockMixer, ite_eq_right hb, forrelationControlled_one, tensorGate_one]
  change ApplyGate (evaluate oracle (scanVisit n k b)) _ = _
  rw [scanVisit, evaluate_append, hmix]
  simp only [evaluate, instructionMatrix, mul_one, applyGate_mul, applyGate_tensorGate, applyGate_one]
  rw [forrelation_binary_oracle_on_label, forrelationQueryFactor, forrelationControlled_mul, applyGate_mul]
  rfl

private def scanPrefix (n k : ℕ) : (b : ℕ) → b ≤ k → List (AdjointStep (ForrelationBinaryWorkspace n k))
  | 0, _ => scanVisit n k 0
  | b + 1, hb =>
      scanPrefix n k b (by omega) ++
        forrelationBinaryMove n k ⟨b + 1, by omega⟩ ⟨b, by omega⟩ ++
        scanVisit n k ⟨b + 1, by omega⟩

private theorem scan_prefix_counts (n k b : ℕ) (hb : b ≤ k) :
    WellFormedAdjointCircuit (scanPrefix n k b hb) ∧ adjointQueryCount (scanPrefix n k b hb) = b + 1 ∧
      adjointGateCount (scanPrefix n k b hb) ≤ (b + 1) * n + forrelationBlockCarryPotential (Nat.size k) b := by
  induction b with
  | zero =>
    have h := scan_visit_counts n k 0
    exact ⟨h.1, h.2.1, h.2.2.trans (by simp)⟩
  | succ b ih =>
    let a : Fin (k + 1) := ⟨b + 1, by omega⟩
    let c : Fin (k + 1) := ⟨b, by omega⟩
    have hp := ih (by omega)
    have hv := scan_visit_counts n k a
    have ht := forrelationBinaryMove_spec n k a c
    have hc := forrelation_block_successor_flip_charge k b hb
    change WellFormedAdjointCircuit (scanPrefix n k b (by omega) ++ forrelationBinaryMove n k a c ++ scanVisit n k a) ∧
      adjointQueryCount (scanPrefix n k b (by omega) ++ forrelationBinaryMove n k a c ++ scanVisit n k a) = b + 1 + 1 ∧
      adjointGateCount (scanPrefix n k b (by omega) ++ forrelationBinaryMove n k a c ++ scanVisit n k a) ≤ _
    refine ⟨(hp.1.append ht.1).append hv.1, ?_, ?_⟩
    · simp only [adjointQueryCount_append, hp.2.1, ht.2.1, hv.2.1, Nat.add_zero]
    · rw [adjointGateCount_append, adjointGateCount_append, ht.2.2.1]
      change (knownAddressFlips (forrelationBlockEncoding k a) (forrelationBlockEncoding k c)).length + _ ≤ _ at hc
      have hmul : (b + 1 + 1) * n = (b + 1) * n + n := by ring
      rw [hmul]
      omega

private def numberedPrefix (n k b : ℕ) (hb : b ≤ k) : List (AdjointStep (ForrelationNumberedWorkspace n k)) :=
  (List.ofFn (fun i : Fin (b + 1) => forrelationNumberedStep n k ⟨i.val, by omega⟩)).flatten

private theorem numbered_prefix_succ (n k b : ℕ) (hb : b + 1 ≤ k) :
    numberedPrefix n k (b + 1) hb =
      numberedPrefix n k b (by omega) ++ forrelationNumberedStep n k ⟨b + 1, by omega⟩ := by
  simp only [numberedPrefix]
  rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  rfl

private theorem scan_prefix_action (n k b : ℕ) (hb : b ≤ k) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    (ψ : QState (Bool × Fin (2 ^ n))) :
    ∃ φ : QState (Bool × Fin (2 ^ n)),
      ApplyGate (evaluate (forrelationBinaryOracle n k o) (scanPrefix n k b hb))
        (TensorState (Ket (forrelationBlockEncoding k ⟨b, by omega⟩)) ψ) =
          TensorState (Ket (forrelationBlockEncoding k 0)) φ ∧
      ApplyGate (evaluate (forrelationNumberedOracle n k o) (numberedPrefix n k b hb))
        (TensorState (Ket (0 : Fin (k + 1))) ψ) = TensorState (Ket (0 : Fin (k + 1))) φ := by
  induction b generalizing ψ with
  | zero =>
    refine ⟨_, scan_visit_action n k o 0 ψ, ?_⟩
    have h : numberedPrefix n k 0 hb = forrelationNumberedStep n k 0 := by
      simp [numberedPrefix, List.ofFn_succ]
    rw [h]
    exact forrelationNumberedStep_on_basis n k o 0 ψ
  | succ b ih =>
    let a : Fin (k + 1) := ⟨b + 1, by omega⟩
    let c : Fin (k + 1) := ⟨b, by omega⟩
    let χ := ApplyGate (forrelationControlled (forrelationQueryFactor (forrelationHadamard n)
      (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))) a)) ψ
    obtain ⟨φ, hscan, hnum⟩ := ih (by omega) χ
    refine ⟨φ, ?_, ?_⟩
    · change ApplyGate (evaluate (forrelationBinaryOracle n k o)
        (scanPrefix n k b (by omega) ++ forrelationBinaryMove n k a c ++ scanVisit n k a)) _ = _
      rw [evaluate_append, evaluate_append, applyGate_mul, applyGate_mul, scan_visit_action,
        (forrelationBinaryMove_spec n k a c).2.2.2, hscan]
    · rw [numbered_prefix_succ, evaluate_append, applyGate_mul, forrelationNumberedStep_on_basis, hnum]

private def signalMixer (n k : ℕ) :
    Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ :=
  TensorGate (1 : Matrix (Reg (Nat.size k)) _ ℂ)
    (TensorGate Hadamard (1 : Matrix (Fin (2 ^ n)) _ ℂ))

/-- The binary scan reads the blocks in reverse order, as in the numbered
word convention, and uses one initial jump from zero to the last label. -/
@[no_expose] def forrelationBinaryScanWord (n k : ℕ) : List (AdjointStep (ForrelationBinaryWorkspace n k)) :=
  [.gate (signalMixer n k)] ++ scanPrefix n k k (le_refl k) ++
    forrelationBinaryMove n k 0 (Fin.last k) ++ [.gate (signalMixer n k)] ++
    forrelationAddressWord (Reg (Nat.size k)) n false

private theorem scan_word_action (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    (ψ : QState (Bool × Fin (2 ^ n))) :
    ∃ φ : QState (Bool × Fin (2 ^ n)),
      ApplyGate (evaluate (forrelationBinaryOracle n k o) (forrelationBinaryScanWord n k))
        (TensorState (Ket (forrelationBlockEncoding k 0)) ψ) =
          TensorState (Ket (forrelationBlockEncoding k 0)) φ ∧
      ApplyGate (evaluate (forrelationNumberedOracle n k o) (forrelationNumberedWord n k))
        (TensorState (Ket (0 : Fin (k + 1))) ψ) = TensorState (Ket (0 : Fin (k + 1))) φ := by
  let H := TensorGate Hadamard ((forrelationHadamard n).map Complex.ofReal)
  let h := TensorGate Hadamard (1 : Matrix (Fin (2 ^ n)) _ ℂ)
  obtain ⟨φ, hb, hn⟩ := scan_prefix_action n k k (le_refl k) o (ApplyGate H ψ)
  have hend : signalMixer n k *
      evaluate (forrelationBinaryOracle n k o) (forrelationAddressWord (Reg (Nat.size k)) n false) =
        TensorGate (1 : Matrix (Reg (Nat.size k)) _ ℂ) H := by
    rw [forrelationAddressWord_evaluate]
    simp [signalMixer, tensorGate_mul, H]
  refine ⟨ApplyGate h φ, ?_, ?_⟩
  · simp only [forrelationBinaryScanWord, evaluate_append, evaluate, instructionMatrix, mul_one,
      Matrix.mul_assoc]
    rw [hend]
    simp only [applyGate_mul, applyGate_tensorGate, applyGate_one]
    rw [(forrelationBinaryMove_spec n k 0 (Fin.last k)).2.2.2]
    change ApplyGate (evaluate (forrelationBinaryOracle n k o) (scanPrefix n k k (le_refl k)))
      (TensorState (Ket (forrelationBlockEncoding k (Fin.last k))) (ApplyGate H ψ)) = _ at hb
    rw [hb]
    simp only [signalMixer, applyGate_tensorGate, applyGate_one, h]
  · simp only [forrelationNumberedWord, evaluate_append, evaluate, instructionMatrix, mul_one,
      applyGate_mul, applyGate_tensorGate, applyGate_one]
    change ApplyGate _ (ApplyGate (evaluate _ (numberedPrefix n k k (le_refl k)))
      (TensorState (Ket (0 : Fin (k + 1))) (ApplyGate H ψ))) = _
    rw [hn]
    simp only [applyGate_tensorGate, applyGate_one, h]

/-- The traversal implements the same accepting probability with exactly
one addressed query per block and a gate count uniform in the address
width and the number of blocks. -/
theorem forrelation_binary_scan_word (n k : ℕ) :
    let word := forrelationBinaryScanWord n k
    WellFormedAdjointCircuit word ∧ adjointQueryCount word = k + 1 ∧
      adjointGateCount word ≤ 2 + (k + 1) * n + 2 * k + Nat.size k + n ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool,
        MeasureProb (ApplyGate (evaluate (forrelationBinaryOracle n k o) word)
          (TensorState (Ket (forrelationBlockEncoding k 0)) (Ket (false, forrelationUniformAddress n))))
          (Finset.univ ×ˢ (Finset.univ.filter fun x : Bool × Fin (2 ^ n) => x.1 = false)) =
            (1 + forrelationOracleScore n (k + 1) o) / 2 := by
  have hm := scan_prefix_counts n k k (le_refl k)
  have hr := forrelationBinaryMove_spec n k 0 (Fin.last k)
  have hrlen := (knownAddressFlips_spec (forrelationBlockEncoding k 0)
    (forrelationBlockEncoding k (Fin.last k))).2.1
  have ha := forrelationAddressWord_resources (Reg (Nat.size k)) n false
  have hi : signalMixer n k ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (one_mem _) (tensorGate_unitary hadamard_unitary (one_mem _))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [forrelationBinaryScanWord, hm.1, hr.1, ha.1, hi]
  · simp [forrelationBinaryScanWord, adjointQueryCount_append, adjointQueryCount, hm.2.1, hr.2.1, ha.2.1]
  · have hp := forrelation_block_carry_potential_bound (Nat.size k) k
    simp only [forrelationBinaryScanWord, adjointGateCount_append, adjointGateCount, ha.2.2, hr.2.2.1]
    omega
  · intro o
    let ψ := Ket (false, forrelationUniformAddress n)
    obtain ⟨φ, hb, hn⟩ := scan_word_action n k o ψ
    have hsrc := forrelationNumberedWord_acceptance n k o
    rw [hb, measureProb_tensorState_right (normalized_ket _)]
    rw [← tensorState_ket_ket, hn, forrelationNumberedEvent,
      measureProb_tensorState_right (normalized_ket _)] at hsrc
    exact hsrc

end
end
end QuantumMachineLearning.Papers.MassiveData26
