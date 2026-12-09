module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationCoherentPromise
public import Qatlib.Concepts.QsvtCore.QueryLowerBound.SubroutineExpansion
public import Qatlib.Concepts.SpectralFilter.PhaseReadout.CountedPhaseReflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# The coherent Forrelation word over the numbered phase oracle

A block query changes the block register by a fixed swap, calls the same
controlled phase oracle, and restores the register. The final substitution
counts actual calls to that oracle. Known gates are counted as matrices.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select select_unitary)
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound (substituteAdjointCircuit substitute_adjoint_evaluate_cost)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (phaseLiftWord phaseLiftWord_counts phaseLiftWord_wellFormed
  phaseLiftWord_evaluate)
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.KForrelation20.MainResults (toSign)

noncomputable section
@[expose] public section

/-- The block selector, the interference qubit and the address register. -/
abbrev ForrelationNumberedWorkspace (n k : ℕ) := Fin (k + 1) × (Bool × Fin (2 ^ n))

/-- Apply a matrix only on the active interference branch. -/
def forrelationControlled {I : Type} [DecidableEq I] (U : Matrix I I ℂ) :
    Matrix (Bool × I) (Bool × I) ℂ :=
  select (fun b => if b then U else 1)

/-- A controlled identity is the identity. -/
theorem forrelationControlled_one {I : Type} [DecidableEq I] :
    forrelationControlled (1 : Matrix I I ℂ) = 1 := by
  simp [forrelationControlled, parallel_select_one]

/-- Control preserves ordered multiplication. -/
theorem forrelationControlled_mul {I : Type} [Fintype I] [DecidableEq I]
    (U V : Matrix I I ℂ) :
    forrelationControlled (U * V) = forrelationControlled U * forrelationControlled V := by
  unfold forrelationControlled
  rw [parallel_select_mul]
  congr 1
  funext b
  cases b <;> simp

/-- Control preserves unitarity. -/
theorem forrelationControlled_unitary {I : Type} [Fintype I] [DecidableEq I]
    {U : Matrix I I ℂ} (hU : U ∈ Matrix.unitaryGroup I ℂ) :
    forrelationControlled U ∈ Matrix.unitaryGroup (Bool × I) ℂ := by
  apply select_unitary
  intro b
  cases b
  · exact one_mem _
  · exact hU

/-- The address-diagonal phase of a single block of the input. -/
def forrelationBlockPhase (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) (b : Fin (k + 1)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  diagonal fun j => (toSign (o (finProdFinEquiv (b, j))) : ℂ)

/-- One call to this oracle supplies the addressed sign on the active branch. -/
def forrelationNumberedOracle (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    Matrix (ForrelationNumberedWorkspace n k) (ForrelationNumberedWorkspace n k) ℂ :=
  select fun b => forrelationControlled (forrelationBlockPhase n k o b)

/-- The individual Boolean address phase is a unitary. -/
theorem forrelationBlockPhase_unitary (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) (b : Fin (k + 1)) :
    forrelationBlockPhase n k o b ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  unfold forrelationBlockPhase
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext j
  cases hj : o (finProdFinEquiv (b, j)) <;> norm_num [toSign, hj, Complex.star_def]

/-- The numbered phase oracle is a unitary on the full workspace. -/
theorem forrelationNumberedOracle_unitary (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    forrelationNumberedOracle n k o ∈ Matrix.unitaryGroup (ForrelationNumberedWorkspace n k) ℂ :=
  select_unitary _ (fun b => forrelationControlled_unitary (forrelationBlockPhase_unitary n k o b))

/-- The fixed swap that moves a requested block into the query register. -/
def forrelationBlockSwap (n k : ℕ) (b : Fin (k + 1)) :
    Matrix (ForrelationNumberedWorkspace n k) (ForrelationNumberedWorkspace n k) ℂ :=
  TensorGate (permMatrix (Equiv.swap (0 : Fin (k + 1)) b)) 1

/-- The Hadamard following this phase factor in matrix-product order. -/
def forrelationBlockMixer (n k : ℕ) (b : Fin (k + 1)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if b.val < k then (forrelationHadamard n).map Complex.ofReal else 1

/-- One factor in the numbered query implementation of the interferometer. -/
def forrelationNumberedStep (n k : ℕ) (b : Fin (k + 1)) :
    List (AdjointStep (ForrelationNumberedWorkspace n k)) :=
  [.gate (forrelationBlockSwap n k b), .forward, .gate (forrelationBlockSwap n k b),
    .gate (TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
      (forrelationControlled (forrelationBlockMixer n k b)))]

/-- Swapping the two block labels is unitary. -/
theorem forrelationBlockSwap_unitary (n k : ℕ) (b : Fin (k + 1)) :
    forrelationBlockSwap n k b ∈ Matrix.unitaryGroup (ForrelationNumberedWorkspace n k) ℂ :=
  tensorGate_unitary (permMatrix_unitary (fun a => Equiv.swapCore_swapCore a (0 : Fin (k + 1)) b)) (one_mem _)

private theorem forrelationBlockMixer_unitary (n k : ℕ) (b : Fin (k + 1)) :
    forrelationBlockMixer n k b ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  unfold forrelationBlockMixer
  split
  · exact real_orthogonal_complex_unitary _ (forrelationHadamard_orthogonal n)
  · exact one_mem _

/-- A numbered step calls the oracle once and uses three fixed gates. -/
theorem forrelationNumberedStep_counts (n k : ℕ) (b : Fin (k + 1)) :
    adjointQueryCount (forrelationNumberedStep n k b) = 1 ∧
      adjointGateCount (forrelationNumberedStep n k b) = 3 := by
  exact ⟨rfl, rfl⟩

private theorem forrelationNumberedStep_wf (n k : ℕ) (b : Fin (k + 1)) :
    WellFormedAdjointCircuit (forrelationNumberedStep n k b) := by
  simp only [forrelationNumberedStep, WellFormedAdjointCircuit.gate_cons_iff,
    WellFormedAdjointCircuit.forward_cons_iff, WellFormedAdjointCircuit.nil, and_true]
  exact ⟨forrelationBlockSwap_unitary n k b, forrelationBlockSwap_unitary n k b,
    tensorGate_unitary (one_mem _) (forrelationControlled_unitary (forrelationBlockMixer_unitary n k b))⟩

/-- Selecting a block on a basis product input keeps the block register unchanged. -/
@[nolint unusedArguments]
theorem forrelation_selected_gate_on_basis {J I : Type} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] (V : J → Matrix I I ℂ) (b : J) (ψ : QState I) :
    ApplyGate (select V) (TensorState (Ket b) ψ) =
      TensorState (Ket b) (ApplyGate (V b) ψ) := by
  funext p
  obtain ⟨a, j⟩ := p
  by_cases h : a = b
  · subst b
    simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, select,
      tensorState_apply, Qatlib.Foundations.PureStateMath.Ket, mul_ite, ite_mul]
  · simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, select,
      tensorState_apply, Qatlib.Foundations.PureStateMath.Ket, mul_ite, ite_mul, h]

private theorem forrelationBlockSwap_on_basis (n k : ℕ) (b a : Fin (k + 1))
    (ψ : QState (Bool × Fin (2 ^ n))) :
    ApplyGate (forrelationBlockSwap n k b) (TensorState (Ket a) ψ) =
      TensorState (Ket (Equiv.swap 0 b a)) ψ := by
  rw [forrelationBlockSwap, applyGate_tensorGate, applyGate_one,
    applyGate_permMatrix_ket (σ := Equiv.swap (0 : Fin (k + 1)) b)
      (fun x => Equiv.swapCore_swapCore x (0 : Fin (k + 1)) b)]

/-- The block register is restored after every phase query. -/
theorem forrelationNumberedStep_on_basis (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    (b : Fin (k + 1)) (ψ : QState (Bool × Fin (2 ^ n))) :
    ApplyGate (evaluate (forrelationNumberedOracle n k o) (forrelationNumberedStep n k b))
      (TensorState (Ket (0 : Fin (k + 1))) ψ) =
      TensorState (Ket (0 : Fin (k + 1)))
        (ApplyGate (forrelationControlled (forrelationQueryFactor (forrelationHadamard n)
          (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))) b)) ψ) := by
  simp only [forrelationNumberedStep, evaluate, instructionMatrix, mul_one, applyGate_mul,
    applyGate_tensorGate, applyGate_one, forrelationBlockSwap_on_basis, Equiv.swap_apply_left]
  rw [forrelationNumberedOracle, forrelation_selected_gate_on_basis, forrelationBlockSwap_on_basis,
    Equiv.swap_apply_right]
  rw [forrelationQueryFactor, forrelationControlled_mul, applyGate_mul]
  rfl

/-- The complete interferometer over the same numbered phase oracle at each call. -/
def forrelationNumberedWord (n k : ℕ) : List (AdjointStep (ForrelationNumberedWorkspace n k)) :=
  [.gate (TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (TensorGate Hadamard (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))] ++
    ((List.ofFn (forrelationNumberedStep n k)).flatten) ++
    [.gate (TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
      (TensorGate Hadamard ((forrelationHadamard n).map Complex.ofReal)))]

private theorem forrelationNumbered_steps_counts (n k : ℕ) (bs : List (Fin (k + 1))) :
    adjointQueryCount (bs.flatMap (forrelationNumberedStep n k)) = bs.length ∧
      adjointGateCount (bs.flatMap (forrelationNumberedStep n k)) = 3 * bs.length := by
  induction bs with
  | nil => simp [adjointQueryCount, adjointGateCount]
  | cons b bs ih =>
    have h := forrelationNumberedStep_counts n k b
    simp only [List.flatMap_cons, adjointQueryCount_append, adjointGateCount_append,
      h.1, h.2, ih.1, ih.2, List.length_cons]
    omega

/-- One interferometer uses exactly the number of blocks in oracle calls. -/
theorem forrelationNumberedWord_counts (n k : ℕ) :
    adjointQueryCount (forrelationNumberedWord n k) = k + 1 ∧
      adjointGateCount (forrelationNumberedWord n k) = 3 * (k + 1) + 2 := by
  have h := forrelationNumbered_steps_counts n k (List.ofFn (fun b : Fin (k + 1) => b))
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def, List.length_ofFn] at h
  simp only [forrelationNumberedWord, adjointQueryCount_append, adjointGateCount_append,
    adjointQueryCount, adjointGateCount, h.1, h.2]
  omega

/-- The full word uses only known unitary gates between its oracle calls. -/
theorem forrelationNumberedWord_wellFormed (n k : ℕ) :
    WellFormedAdjointCircuit (forrelationNumberedWord n k) := by
  have hmid (bs : List (Fin (k + 1))) : WellFormedAdjointCircuit (bs.flatMap (forrelationNumberedStep n k)) := by
    induction bs with
    | nil => exact WellFormedAdjointCircuit.nil
    | cons b bs ih =>
      rw [List.flatMap_cons]
      exact (forrelationNumberedStep_wf n k b).append ih
  have hm := hmid (List.ofFn (fun b : Fin (k + 1) => b))
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def] at hm
  simp only [forrelationNumberedWord, WellFormedAdjointCircuit.append_iff,
    WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.nil, and_true]
  exact ⟨⟨tensorGate_unitary (one_mem _) (tensorGate_unitary hadamard_unitary (one_mem _)), hm⟩,
    tensorGate_unitary (one_mem _) (tensorGate_unitary hadamard_unitary
      (real_orthogonal_complex_unitary _ (forrelationHadamard_orthogonal n)))⟩

/-- Composing the numbered queries applies the desired controlled matrix product
on the clean block-register fiber. -/
private theorem forrelationNumbered_steps_on_basis (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    (bs : List (Fin (k + 1))) (ψ : QState (Bool × Fin (2 ^ n))) :
    let factors := bs.map (forrelationQueryFactor (forrelationHadamard n)
      (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))))
    ApplyGate (evaluate (forrelationNumberedOracle n k o) (bs.flatMap (forrelationNumberedStep n k)))
      (TensorState (Ket (0 : Fin (k + 1))) ψ) =
      TensorState (Ket (0 : Fin (k + 1))) (ApplyGate (forrelationControlled factors.prod) ψ) := by
  induction bs generalizing ψ with
  | nil => simp [evaluate, forrelationControlled_one]
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.prod_cons]
    rw [evaluate_append, applyGate_mul, ih, forrelationNumberedStep_on_basis,
      forrelationControlled_mul, applyGate_mul]

/-- The numbered oracle implementation reproduces the interferometer on the clean block register. -/
theorem forrelationNumberedWord_on_basis (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool)
    (ψ : QState (Bool × Fin (2 ^ n))) :
    ApplyGate (evaluate (forrelationNumberedOracle n k o) (forrelationNumberedWord n k))
      (TensorState (Ket (0 : Fin (k + 1))) ψ) =
      TensorState (Ket (0 : Fin (k + 1))) (ApplyGate (forrelationOneShotCircuit n k o) ψ) := by
  have h := forrelationNumbered_steps_on_basis n k o (List.ofFn (fun b : Fin (k + 1) => b))
    (ApplyGate (TensorGate Hadamard ((forrelationHadamard n).map Complex.ofReal)) ψ)
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def] at h
  simp only [forrelationNumberedWord, evaluate_append, evaluate, instructionMatrix, Matrix.mul_one,
    applyGate_mul, applyGate_tensorGate, applyGate_one]
  rw [h, applyGate_tensorGate, applyGate_one]
  simp only [forrelationOneShotCircuit, applyGate_mul, forrelationControlled]

/-- Ignore the restored block register and read out the positive interference branch. -/
def forrelationNumberedEvent (n k : ℕ) : Finset (ForrelationNumberedWorkspace n k) :=
  Finset.univ ×ˢ (Finset.univ.filter fun p : Bool × Fin (2 ^ n) => p.1 = false)

/-- Acceptance of the numbered word equals the source Forrelation statistic. -/
theorem forrelationNumberedWord_acceptance (n k : ℕ)
    (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    MeasureProb (ApplyGate (evaluate (forrelationNumberedOracle n k o) (forrelationNumberedWord n k))
      (Ket ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))))
      (forrelationNumberedEvent n k) = (1 + forrelationOracleScore n (k + 1) o) / 2 := by
  have hk : Ket ((0 : Fin (k + 1)), (false, forrelationUniformAddress n)) =
      TensorState (Ket (0 : Fin (k + 1))) (Ket (false, forrelationUniformAddress n)) := by
    funext p
    obtain ⟨a, b⟩ := p
    by_cases ha : a = 0 <;> by_cases hb : b = (false, forrelationUniformAddress n) <;>
      simp [Qatlib.Foundations.PureStateMath.Ket, tensorState_apply, ha, hb]
  rw [hk, forrelationNumberedWord_on_basis, forrelationNumberedEvent,
    measureProb_tensorState_right (normalized_ket _)]
  exact forrelationOneShotCircuit_acceptance n k o

/-- A replacement base word with the same oracle semantics can be used
in the coherent promise readout, preserving its own gate count. -/
theorem forrelation_numbered_coherent_readout_of_word (n k : ℕ) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2)
    (bodyWord : List (AdjointStep (ForrelationNumberedWorkspace n k)))
    (hwf : WellFormedAdjointCircuit bodyWord) (hqueries : adjointQueryCount bodyWord = k + 1)
    (heval : ∀ o : Fin ((k + 1) * 2 ^ n) → Bool,
      evaluate (forrelationNumberedOracle n k o) bodyWord =
        evaluate (forrelationNumberedOracle n k o) (forrelationNumberedWord n k)) :
    let R := eventInputColumn ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))
    ∃ word : List (AdjointStep (Bool × ForrelationNumberedWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word = (2 * m + 1) + (2 * m) * (adjointGateCount bodyWord) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationNumberedOracle n k o)) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨outer, hw, hq, hg, hread⟩ := forrelation_gap_event_word (forrelationNumberedEvent n k)
    ((0 : Fin (k + 1)), (false, forrelationUniformAddress n)) hm hδ hη hbudget
  let body := phaseLiftWord (parallelOracle (J := Bool)) (adjointCircuit bodyWord)
  refine ⟨substituteAdjointCircuit body outer,
    (substitute_adjoint_evaluate_cost 1 body outer).2.2.2
      (phaseLiftWord_wellFormed (parallelOracle (J := Bool)) (fun _ h => parallelOracle_unitary h)
        hwf.adjointCircuit) hw, ?_, ?_, ?_⟩
  · rw [(substitute_adjoint_evaluate_cost 1 body outer).2.1, hq,
      (phaseLiftWord_counts (parallelOracle (J := Bool)) _).1, adjointQueryCount_adjointCircuit,
      hqueries]
  · rw [(substitute_adjoint_evaluate_cost 1 body outer).2.2.1, hq, hg,
      (phaseLiftWord_counts (parallelOracle (J := Bool)) _).2, adjointGateCount_adjointCircuit]
  · intro o ho
    let oracle := forrelationNumberedOracle n k o
    let U := evaluate oracle (forrelationNumberedWord n k)
    have he : evaluate (parallelOracle (J := Bool) oracle) body = parallelOracle Uᴴ := by
      unfold body U
      rw [phaseLiftWord_evaluate (parallelOracle (J := Bool)) parallel_select_one
        (fun _ _ => (parallel_select_mul _ _).symm) (fun A => (parallelOracle_adjoint A).symm),
        evaluate_adjointCircuit, heval o]
    have h := hread U ((forrelationNumberedWord_wellFormed n k).evaluate_unitary
      (forrelationNumberedOracle_unitary n k o))
    dsimp only at h ⊢
    rw [show MeasureProb (ApplyGate U (Ket ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))))
      (forrelationNumberedEvent n k) = (1 + forrelationOracleScore n (k + 1) o) / 2 from
        forrelationNumberedWord_acceptance n k o] at h
    rw [(substitute_adjoint_evaluate_cost (parallelOracle oracle) body outer).1, he]
    exact ⟨fun hlo => h.1 (by
        have h := (forrelationOracleLabel_low_iff n (k + 1) hδ ho).mp hlo
        linarith [(abs_le.mp h).2]),
      fun hhi => h.2 (by
        have h : δ ≤ forrelationOracleScore n (k + 1) o := of_decide_eq_true hhi
        linarith)⟩

/-- One uniform coherent word for the Forrelation promise, with exact
counts in accesses to the addressed phase oracle. -/
theorem forrelation_numbered_coherent_readout (n k : ℕ) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    let R := eventInputColumn ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))
    ∃ word : List (AdjointStep (Bool × ForrelationNumberedWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word = (2 * m + 1) + (2 * m) * (3 * (k + 1) + 2) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationNumberedOracle n k o)) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  simpa only [(forrelationNumberedWord_counts n k).2] using
    forrelation_numbered_coherent_readout_of_word n k hm hδ hη hbudget (forrelationNumberedWord n k)
      (forrelationNumberedWord_wellFormed n k) (forrelationNumberedWord_counts n k).1 (fun _ => rfl)

/-- Specialize a replacement numbered base word to the source gap and
retain its exact query and known-gate counts through amplification. -/
theorem forrelation_numbered_source_gap_of_word (n k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3)
    (bodyWord : List (AdjointStep (ForrelationNumberedWorkspace n k)))
    (hwf : WellFormedAdjointCircuit bodyWord) (hqueries : adjointQueryCount bodyWord = k + 1)
    (heval : ∀ o : Fin ((k + 1) * 2 ^ n) → Bool,
      evaluate (forrelationNumberedOracle n k o) bodyWord =
        evaluate (forrelationNumberedOracle n k o) (forrelationNumberedWord n k)) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    let R := eventInputColumn ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))
    Fintype.card (Bool × ForrelationNumberedWorkspace n k) = 4 * (k + 1) * 2 ^ n ∧
    ∃ word : List (AdjointStep (Bool × ForrelationNumberedWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word = (2 * m + 1) + (2 * m) * (adjointGateCount bodyWord) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationNumberedOracle n k o)) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  let x : ℝ := (2 : ℝ) ^ (5 * (k + 1))
  let y : ℝ := (2 : ℝ) ^ (10 * (k + 1))
  let m := ⌈32 * Real.log (4 / η) * y⌉₊
  have hx : 0 < x := by
    dsimp [x]
    positivity
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hsq : x ^ 2 = y := by
    dsimp [x, y]
    rw [← pow_mul]
    exact congrArg (fun e : ℕ => (2 : ℝ) ^ e) (by omega)
  have hlog : 0 < Real.log (4 / η) := Real.log_pos (by
    rw [lt_div_iff₀ hη]
    linarith)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * x⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 2), hsq]
    exact Nat.le_ceil _
  refine ⟨?_, forrelation_numbered_coherent_readout_of_word n k hm (inv_pos.mpr hx) hη hbudget bodyWord hwf hqueries heval⟩
  simp only [ForrelationNumberedWorkspace, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  ring

/-- The source gap gives the explicit query schedule at any error at most one third.
The workspace cardinal includes the amplifier and interference qubits. -/
theorem forrelation_numbered_source_gap (n k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    let R := eventInputColumn ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))
    Fintype.card (Bool × ForrelationNumberedWorkspace n k) = 4 * (k + 1) * 2 ^ n ∧
    ∃ word : List (AdjointStep (Bool × ForrelationNumberedWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word = (2 * m + 1) + (2 * m) * (3 * (k + 1) + 2) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationNumberedOracle n k o)) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  simpa only [(forrelationNumberedWord_counts n k).2] using
    forrelation_numbered_source_gap_of_word n k hη hη₁ (forrelationNumberedWord n k)
      (forrelationNumberedWord_wellFormed n k) (forrelationNumberedWord_counts n k).1 (fun _ => rfl)

end
end
end QuantumMachineLearning.Papers.MassiveData26
