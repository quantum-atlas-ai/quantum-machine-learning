module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryPhases
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gate expansion of the binary Forrelation amplifier

Each fixed phase is replaced by its local implementation on one shared
work qubit. Substituting the binary oracle subroutine into the expanded
schedule preserves the promise readout on the clean subspace.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.EncodingCore (relabelGate_mem_unitary)
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel (relabelGate_one relabelGate_mul)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.PhaseGeometry.Phase (IsPhase)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QueryLowerBound (substituteAdjointCircuit substitute_adjoint_evaluate_cost)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (phaseLiftWord phaseLiftWord_counts phaseLiftWord_evaluate
  phaseLiftWord_wellFormed phaseCompileCircuit phaseCompileCircuit_counts phaseCompileCircuit_evaluate
  phaseCompileCircuit_wellFormed)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (ProjectiveBranch ProjectiveBranchMass)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (Run run_eq_of_queryCount_eq_zero)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState relabelState_relabelState
  relabelGate_relabelGate applyGate_relabelGate)

noncomputable section
@[expose] public section

/-- Signal, data, and the single work bit reused by every input phase. -/
abbrev ForrelationCompiledWorkspace (n k : ℕ) := (Bool × ForrelationBinaryWorkspace n k) × Reg 1

/-- Embed a state with the work bit initialized to false. -/
def forrelationWorkState {I : Type} (ψ : QState I) : QState (I × Reg 1) :=
  TensorState ψ (Ket (fun _ : Fin 1 => false))

/-- A gate or oracle that does not act on the work qubit. -/
@[nolint unusedArguments]
def forrelationWorkLift {I : Type} [DecidableEq I] (A : Matrix I I ℂ) :
    Matrix (I × Reg 1) (I × Reg 1) ℂ :=
  TensorGate A (1 : Matrix (Reg 1) _ ℂ)

/-- Lifting a matrix gate commutes with preparing the work bit. -/
theorem forrelation_work_lift_action {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (ψ : QState I) :
    ApplyGate (forrelationWorkLift A) (forrelationWorkState ψ) =
      forrelationWorkState (ApplyGate A ψ) := by
  rw [forrelationWorkLift, forrelationWorkState, applyGate_tensorGate, applyGate_one]
  rfl

private theorem work_lift_unitary {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    forrelationWorkLift A ∈ Matrix.unitaryGroup (I × Reg 1) ℂ :=
  tensorGate_unitary hA (one_mem _)

private theorem work_lift_evaluate {I : Type} [Fintype I] [DecidableEq I]
    (oracle : Matrix I I ℂ) (word : List (AdjointStep I)) :
    evaluate (forrelationWorkLift oracle) (phaseLiftWord forrelationWorkLift word) =
      forrelationWorkLift (evaluate oracle word) :=
  phaseLiftWord_evaluate forrelationWorkLift
    (by simp [forrelationWorkLift, tensorGate_one])
    (fun A B => by simp [forrelationWorkLift, tensorGate_mul])
    (fun A => by simp [forrelationWorkLift, tensorGate_conjTranspose]) oracle word

private theorem append_work_steps {I : Type} [Fintype I] [DecidableEq I]
    (head tail : List (AdjointStep (I × Reg 1))) (A B oracle : Matrix I I ℂ)
    (hh : ∀ ψ, ApplyGate (evaluate (forrelationWorkLift oracle) head) (forrelationWorkState ψ) =
      forrelationWorkState (ApplyGate A ψ))
    (ht : ∀ ψ, ApplyGate (evaluate (forrelationWorkLift oracle) tail) (forrelationWorkState ψ) =
      forrelationWorkState (ApplyGate B ψ)) (ψ : QState I) :
    ApplyGate (evaluate (forrelationWorkLift oracle) (head ++ tail)) (forrelationWorkState ψ) =
      forrelationWorkState (ApplyGate (A * B) ψ) := by
  rw [evaluate_append, applyGate_mul, ht, hh, applyGate_mul]

private theorem expand_work_phases {I : Type} [Fintype I] [DecidableEq I]
    (cost : ℕ) (legal : Matrix (I × Reg 1) (I × Reg 1) ℂ → Prop) (outer : List (AdjointStep I))
    (hex : ∀ A, AdjointStep.gate A ∈ outer →
      ∃ word : List (AdjointStep (I × Reg 1)),
        WellFormedAdjointCircuit word ∧ adjointQueryCount word = 0 ∧ adjointGateCount word ≤ cost ∧
        (∀ V, AdjointStep.gate V ∈ word → legal V) ∧
        ∀ oracle ψ, ApplyGate (evaluate (forrelationWorkLift oracle) word) (forrelationWorkState ψ) =
          forrelationWorkState (ApplyGate A ψ)) :
    ∃ word : List (AdjointStep (I × Reg 1)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = adjointQueryCount outer ∧
      adjointGateCount word ≤ cost * adjointGateCount outer ∧
      (∀ V, AdjointStep.gate V ∈ word → legal V) ∧
      ∀ oracle ψ, ApplyGate (evaluate (forrelationWorkLift oracle) word) (forrelationWorkState ψ) =
        forrelationWorkState (ApplyGate (evaluate oracle outer) ψ) := by
  induction outer with
  | nil =>
    refine ⟨[], WellFormedAdjointCircuit.nil, rfl, by simp [adjointGateCount], ?_, ?_⟩
    · simp
    · intro oracle ψ
      simp [evaluate, applyGate_one]
  | cons i is ih =>
    obtain ⟨tail, htail, hqt, hgt, hlt, het⟩ := ih
      (fun A hA => hex A (List.mem_cons_of_mem _ hA))
    have hhead : ∃ head : List (AdjointStep (I × Reg 1)),
        WellFormedAdjointCircuit head ∧ adjointQueryCount head = adjointQueryCount [i] ∧
        adjointGateCount head ≤ cost * adjointGateCount [i] ∧
        (∀ V, AdjointStep.gate V ∈ head → legal V) ∧
        ∀ oracle ψ, ApplyGate (evaluate (forrelationWorkLift oracle) head) (forrelationWorkState ψ) =
          forrelationWorkState (ApplyGate (instructionMatrix oracle i) ψ) := by
      cases i with
      | gate A =>
        simpa [adjointQueryCount, adjointGateCount, instructionMatrix] using (hex A List.mem_cons_self)
      | forward =>
        refine ⟨[.forward], (by simp), rfl,
          by simp [adjointGateCount], by simp, ?_⟩
        intro oracle ψ
        simpa only [evaluate, instructionMatrix, Matrix.mul_one] using forrelation_work_lift_action oracle ψ
      | backward =>
        refine ⟨[.backward], (by simp), rfl,
          by simp [adjointGateCount], by simp, ?_⟩
        intro oracle ψ
        simpa only [evaluate, instructionMatrix, Matrix.mul_one, forrelationWorkLift,
          tensorGate_conjTranspose, Matrix.conjTranspose_one] using forrelation_work_lift_action oracleᴴ ψ
    obtain ⟨head, hh, hqh, hgh, hlh, heh⟩ := hhead
    refine ⟨head ++ tail, hh.append htail, ?_, ?_, ?_, ?_⟩
    · change adjointQueryCount (head ++ tail) = adjointQueryCount ([i] ++ is)
      rw [adjointQueryCount_append, adjointQueryCount_append, hqh, hqt]
    · rw [adjointGateCount_append]
      calc
        _ ≤ cost * adjointGateCount [i] + cost * adjointGateCount is := Nat.add_le_add hgh hgt
        _ = cost * adjointGateCount (i :: is) := by
          rw [← Nat.mul_add, ← adjointGateCount_append, List.singleton_append]
    · intro V hV
      exact (List.mem_append.mp hV).elim (hlh V) (hlt V)
    · exact fun oracle ψ => append_work_steps head tail _ _ oracle (heh oracle) (het oracle) ψ

/-- The physical control-target-work layout used for the input rotation. -/
def forrelationWorkLayout (n k : ℕ) :
    ForrelationCompiledWorkspace n k ≃ Reg ((Nat.size k + (1 + n)) + 1 + 1) :=
  (Equiv.prodCongr (forrelationBinaryInputLayout n k) (Equiv.refl (Reg 1))).trans
    (singleAncillaSplit _).symm

private theorem work_state_layout (n k : ℕ) (ψ : QState (Bool × ForrelationBinaryWorkspace n k)) :
    relabelState (forrelationWorkLayout n k) (forrelationWorkState ψ) =
      singleAncillaEmbed _ (relabelState (forrelationBinaryInputLayout n k) ψ) := by
  funext x
  rfl

/-- Allowed elementary gates of the compiled phase word retain their actual wire support. -/
def ForrelationPhaseLocal (n k : ℕ)
    (A : Matrix (ForrelationCompiledWorkspace n k) (ForrelationCompiledWorkspace n k) ℂ) : Prop :=
  (∃ V : Matrix (Bool × Bool) (Bool × Bool) ℂ,
    A = forrelationWorkLift (relabelGate (forrelationBinaryAcceptLayout n k).symm
      (TensorGate V (1 : Matrix (Reg (Nat.size k) × Fin (2 ^ n)) _ ℂ)))) ∨
  (∃ g : ReflectionGate ((Nat.size k + (1 + n)) + 1 + 1), reflectionGateLegal g ∧
    A = relabelGate (forrelationWorkLayout n k).symm (reflectionGateMatrix g))

/-- Uniform elementary-gate bound per fixed QSVT instruction. -/
def forrelationQsvtPhaseCost (n k : ℕ) : ℕ := 720 * (Nat.size k + (1 + n) + 1) + 7

/-- A reflected local gate list transported to the circuit basis has the
same gate count and acts by its physical run, independently of the oracle. -/
theorem forrelation_relabel_local_word {I : Type} [Fintype I] [DecidableEq I]
    {r : ℕ} (e : Reg r ≃ I) (gs : List (ReflectionGate r)) (hgs : reflectionLegal gs) :
    ∃ word : List (AdjointStep I),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 0 ∧ adjointGateCount word = gs.length ∧
      (∀ V, AdjointStep.gate V ∈ word →
        ∃ g ∈ gs, V = relabelGate e (reflectionGateMatrix g)) ∧
      ∀ oracle ψ, ApplyGate (evaluate oracle word) ψ =
        relabelState e (Run 1 (reflectionCompile gs) (relabelState e.symm ψ)) := by
  let cs := phaseCompileCircuit (reflectionCompile gs)
  let word := phaseLiftWord (relabelGate e) cs
  have hlegal := local_reflection_gate_support_unitarity_counts _ gs hgs
  have hc := phaseCompileCircuit_counts (reflectionCompile gs)
  have hw := phaseCompileCircuit_wellFormed hlegal.1
  have hcounts := phaseLiftWord_counts (relabelGate e) cs
  refine ⟨word, phaseLiftWord_wellFormed _ (fun _ hV => relabelGate_mem_unitary hV e) hw,
    hcounts.1.trans (hc.1.trans hlegal.2.1), hcounts.2.trans (hc.2.trans hlegal.2.2), ?_, ?_⟩
  · intro V hV
    simp only [word, phaseLiftWord, cs, phaseCompileCircuit, List.mem_map, List.mem_reverse,
      reflectionCompile] at hV
    obtain ⟨s, ⟨t, ⟨g, hg, rfl⟩, rfl⟩, hV⟩ := hV
    exact ⟨g, hg, (AdjointStep.gate.inj hV).symm⟩
  · intro oracle ψ
    have he := phaseLiftWord_evaluate (relabelGate e) (relabelGate_one e) (relabelGate_mul e)
      (fun B => by ext i j; rfl) (relabelGate e.symm oracle) cs
    have hO : relabelGate e (relabelGate e.symm oracle) = oracle := by
      simpa only [Equiv.symm_symm] using relabelGate_relabelGate e.symm oracle
    rw [hO] at he
    have hψ : relabelState e (relabelState e.symm ψ) = ψ := by
      simpa only [Equiv.symm_symm] using relabelState_relabelState e.symm ψ
    conv_lhs => rw [he, ← hψ, applyGate_relabelGate, phaseCompileCircuit_evaluate]
    rw [run_eq_of_queryCount_eq_zero _ 1 _ hlegal.2.1]

private theorem input_phase_work_word (n k : ℕ) (z : ℂ) (hz : IsPhase z) :
    let A := forrelationBinaryParallelPhase n k (rangeProjector (eventInputColumn (forrelationBinaryInput n k))) z
    ∃ word : List (AdjointStep (ForrelationCompiledWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 0 ∧
      adjointGateCount word ≤ forrelationQsvtPhaseCost n k ∧
      (∀ V, AdjointStep.gate V ∈ word → ForrelationPhaseLocal n k V) ∧
      ∀ oracle ψ, ApplyGate (evaluate (forrelationWorkLift oracle) word) (forrelationWorkState ψ) =
        forrelationWorkState (ApplyGate A ψ) := by
  obtain ⟨gs, hgs, hg, _, hrun⟩ := forrelation_binary_input_phase_compiled n k z hz
  obtain ⟨word, hw, hq, hc, hloc, he⟩ := forrelation_relabel_local_word (forrelationWorkLayout n k).symm gs hgs
  refine ⟨word, hw, hq, hc.le.trans ((gateCount_reflectionCompile gs).symm.le.trans hg), ?_, ?_⟩
  · intro V hV
    obtain ⟨g, hg', hV⟩ := hloc V hV
    exact Or.inr ⟨g, hgs g hg', hV⟩
  · intro oracle ψ
    have hs (v : QState (Bool × ForrelationBinaryWorkspace n k)) :
        forrelationWorkState v = relabelState (forrelationWorkLayout n k).symm
          (singleAncillaEmbed _ (relabelState (forrelationBinaryInputLayout n k) v)) := by
      rw [← work_state_layout, relabelState_relabelState]
    rw [he, Equiv.symm_symm, work_state_layout, hrun, applyGate_relabelGate, ← hs]

/-- Expand every fixed phase of the actual QSVT word, restoring the same
work qubit and preserving exact query directions and the total query count. -/
theorem forrelation_binary_qsvt_compiled (n k : ℕ) (base : ℂ) (phases : List ℂ)
    (hb : IsPhase base) (hp : ∀ z ∈ phases, IsPhase z) :
    let P := rangeProjector (eventAcceptedColumns (forrelationBinaryEvent n k))
    let Q := rangeProjector (eventInputColumn (forrelationBinaryInput n k))
    let outer := compileRealPartQSVT P Q base phases
    ∃ word : List (AdjointStep (ForrelationCompiledWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = phases.length ∧
      adjointGateCount word ≤ forrelationQsvtPhaseCost n k * (phases.length + 1) ∧
      (∀ V, AdjointStep.gate V ∈ word → ForrelationPhaseLocal n k V) ∧
      ∀ oracle ψ, ApplyGate (evaluate (forrelationWorkLift oracle) word) (forrelationWorkState ψ) =
        forrelationWorkState (ApplyGate (evaluate oracle outer) ψ) := by
  let P := rangeProjector (eventAcceptedColumns (forrelationBinaryEvent n k))
  let Q := rangeProjector (eventInputColumn (forrelationBinaryInput n k))
  let outer := compileRealPartQSVT P Q base phases
  have h := counts_compileRealPartQSVT P Q base phases
  dsimp only
  rw [← h.2, ← h.1]
  refine expand_work_phases (forrelationQsvtPhaseCost n k) (ForrelationPhaseLocal n k) outer ?_
  intro A hA
  obtain ⟨z, hz, he | he⟩ := forrelation_binary_qsvt_phase_instruction n k base phases hb hp A hA
  · subst A
    have hlocal := forrelation_binary_accepting_phase_local n k z
    have hU : forrelationBinaryParallelPhase n k P z ∈ Matrix.unitaryGroup _ ℂ := by
      unfold forrelationBinaryParallelPhase
      apply parallelPhase_unitary (rangeProjector_isOrthogonalProjector (eventAcceptedColumns_isometry _))
      intro b
      have hs : IsPhase (star z) := by unfold IsPhase at hz ⊢; rw [star_star, mul_comm, hz]
      cases b
      · exact hs
      · exact hz
    refine ⟨[.gate (forrelationWorkLift (forrelationBinaryParallelPhase n k P z))],
      (by simp [work_lift_unitary _ hU]),
      rfl, by simp [adjointGateCount, forrelationQsvtPhaseCost], ?_, ?_⟩
    · intro V hV
      simp only [List.mem_singleton, AdjointStep.gate.injEq] at hV
      exact Or.inl ⟨_, hV.trans (congrArg forrelationWorkLift (by rw [← hlocal, relabelGate_relabelGate]))⟩
    · intro oracle ψ
      simpa only [evaluate, instructionMatrix, Matrix.mul_one] using
        forrelation_work_lift_action (forrelationBinaryParallelPhase n k P z) ψ
  · subst A
    exact input_phase_work_word n k z hz

/-- The accepting projector is the real-part readout frame, with the work
qubit ignored. -/
def forrelationCompiledAccept (n k : ℕ) :
    Matrix (ForrelationCompiledWorkspace n k) (ForrelationCompiledWorkspace n k) ℂ :=
  forrelationWorkLift (rangeProjector (averageFrame (eventInputColumn (forrelationBinaryInput n k))))

/-- Prepare the real-part signal and input state, with the work bit false. -/
def forrelationCompiledInput (n k : ℕ) : QState (ForrelationCompiledWorkspace n k) :=
  forrelationWorkState (averageFrame (eventInputColumn (forrelationBinaryInput n k)) *ᵥ Ket (0 : Fin 1))

/-- Ignoring the normalized work bit preserves the projective branch mass. -/
theorem forrelation_work_branch_mass {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (ψ : QState I) :
    ProjectiveBranchMass (forrelationWorkLift P) true (forrelationWorkState ψ) =
      ProjectiveBranchMass P true ψ := by
  simp only [ProjectiveBranchMass, ProjectiveBranch, ite_true, forrelation_work_lift_action]
  change MeasureProb (TensorState _ (Ket (fun _ : Fin 1 => false))) Finset.univ = _
  rw [← Finset.univ_product_univ, measureProb_tensorState_left (normalized_ket _)]

/-- Total gate bound after expanding the outer phases and a numbered subroutine of given cost. -/
def forrelationCompiledBudgetOf (n k m cost : ℕ) : ℕ :=
  forrelationQsvtPhaseCost n k * (2 * m + 1) + (2 * m) * cost

/-- Total gate bound for the per-block swap subroutine. -/
def forrelationCompiledGateBudget (n k m : ℕ) : ℕ :=
  forrelationCompiledBudgetOf n k m (2 + (k + 1) * (2 * forrelationBlockSwapGateBound (Nat.size k) + n) + n)

/-- For addresses at least as wide as the explicit block-swap cost, the
expanded amplifier has a gate bound linear in the address width and the query count. -/
theorem forrelation_compiled_gate_budget_linear (n k m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hw : Nat.size k ≤ n) (hs : forrelationBlockSwapGateBound (Nat.size k) ≤ n) :
    forrelationCompiledGateBudget n k m ≤ 9000 * (m * (k + 1) * n) := by
  let K := k + 1
  let G := forrelationBlockSwapGateBound (Nat.size k)
  have hphase : forrelationQsvtPhaseCost n k ≤ 2887 * n := by
    unfold forrelationQsvtPhaseCost
    omega
  have hcopies : 2 * m + 1 ≤ 3 * m := by omega
  have hK : n ≤ K * n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n (show 1 ≤ K from Nat.succ_le_succ (Nat.zero_le k))
  have hbody : 2 + K * (2 * G + n) + n ≤ 6 * (K * n) := by
    have hb : K * (2 * G + n) ≤ K * (3 * n) :=
      Nat.mul_le_mul_left K (by have h := hs; change G ≤ n at h; omega)
    have he : K * (3 * n) = 3 * (K * n) := by ring
    rw [he] at hb
    omega
  have hmn : m * n ≤ m * (K * n) := Nat.mul_le_mul_left m hK
  unfold forrelationCompiledGateBudget forrelationCompiledBudgetOf
  calc
    _ ≤ (2887 * n) * (3 * m) + (2 * m) * (6 * (K * n)) :=
      Nat.add_le_add (Nat.mul_le_mul hphase hcopies) (Nat.mul_le_mul_left _ hbody)
    _ = 8661 * (m * n) + 12 * (m * (K * n)) := by ring
    _ ≤ 8661 * (m * (K * n)) + 12 * (m * (K * n)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hmn) _
    _ = 8673 * (m * (K * n)) := by ring
    _ ≤ 9000 * (m * (k + 1) * n) := by
      rw [Nat.mul_assoc m]
      exact Nat.mul_le_mul_right _ (by decide)

/-- The actual work-qubit circuit retains the source error and exact numbered-oracle
count after replacing the fixed QSVT phases and expanding every query subroutine. -/
theorem forrelation_binary_compiled_clean_readout_of_body (n k cost : ℕ) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2)
    (hword : ForrelationBinaryQueryBody n k cost) :
    ∃ word : List (AdjointStep (ForrelationCompiledWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ forrelationCompiledBudgetOf n k m cost ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o))
        let state := ApplyGate (evaluate oracle word) (forrelationCompiledInput n k)
        let probability := ProjectiveBranchMass (forrelationCompiledAccept n k) true state
        (∃ ψ, state = forrelationWorkState ψ) ∧
        ((forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
         (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability)) := by
  obtain ⟨body, hbody, hqb, hgb, heval⟩ := forrelation_binary_qsvt_subroutine_of_body n k cost hword
  obtain ⟨base, phases, hb, hp, hlen, hread⟩ := forrelation_gap_event_phases (forrelationBinaryEvent n k)
    (forrelationBinaryInput n k) hm hδ hη hbudget
  obtain ⟨outer, houter, hqo, hgo, _, hsem⟩ := forrelation_binary_qsvt_compiled n k base phases hb hp
  let workBody := phaseLiftWord forrelationWorkLift body
  let word := substituteAdjointCircuit workBody outer
  have hc := phaseLiftWord_counts forrelationWorkLift body
  have hs := substitute_adjoint_evaluate_cost 1 workBody outer
  refine ⟨word, hs.2.2.2 (phaseLiftWord_wellFormed _ work_lift_unitary hbody) houter, ?_, ?_, ?_⟩
  · rw [hs.2.1, hqo, hlen, hc.1, hqb]
  · rw [hs.2.2.1, hqo, hlen, hc.2]
    rw [hlen] at hgo
    exact Nat.add_le_add hgo (Nat.mul_le_mul_left _ hgb)
  · intro o ho
    let oracle := parallelOracle (J := Bool) (forrelationBinaryOracle n k o)
    obtain ⟨U, hU, hEval, hscore⟩ := heval o
    have he : evaluate (forrelationWorkLift oracle) workBody = forrelationWorkLift (parallelOracle Uᴴ) := by
      rw [work_lift_evaluate, hEval]
    have hr := hread U hU
    dsimp only at hr ⊢
    rw [hscore] at hr
    rw [(substitute_adjoint_evaluate_cost (forrelationWorkLift oracle) workBody outer).1, he,
      forrelationCompiledInput, hsem, forrelationCompiledAccept, forrelation_work_branch_mass]
    refine ⟨⟨_, rfl⟩, fun hlo => hr.1 (by
        have hh := (forrelationOracleLabel_low_iff n (k + 1) hδ ho).mp hlo
        linarith [(abs_le.mp hh).2]),
      fun hhi => hr.2 (by
        have hh : δ ≤ forrelationOracleScore n (k + 1) o := of_decide_eq_true hhi
        linarith)⟩

/-- Compile the per-block swap word, keeping the reusable work bit clean. -/
theorem forrelation_binary_compiled_clean_readout (n k : ℕ) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    ∃ word : List (AdjointStep (ForrelationCompiledWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ forrelationCompiledGateBudget n k m ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o))
        let state := ApplyGate (evaluate oracle word) (forrelationCompiledInput n k)
        let probability := ProjectiveBranchMass (forrelationCompiledAccept n k) true state
        (∃ ψ, state = forrelationWorkState ψ) ∧
        ((forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
         (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability)) :=
  forrelation_binary_compiled_clean_readout_of_body n k _ hm hδ hη hbudget
    (forrelation_binary_numbered_query_word n k)

/-- The compiled work-qubit circuit's promise error and exact oracle count. -/
theorem forrelation_binary_compiled_readout (n k : ℕ) {m : ℕ} (hm : 0 < m) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hbudget : 32 * Real.log (4 / η) ≤ (m : ℝ) * δ ^ 2) :
    ∃ word : List (AdjointStep (ForrelationCompiledWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ forrelationCompiledGateBudget n k m ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o))
        let probability := ProjectiveBranchMass (forrelationCompiledAccept n k) true
          (ApplyGate (evaluate oracle word) (forrelationCompiledInput n k))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨word, hw, hq, hg, h⟩ := forrelation_binary_compiled_clean_readout n k hm hδ hη hbudget
  exact ⟨word, hw, hq, hg, fun o ho => (h o ho).2⟩

/-- The physical amplifier uses one more wire than its binary logical workspace. -/
theorem forrelation_binary_compiled_workspace (n k : ℕ) :
    Fintype.card (ForrelationCompiledWorkspace n k) = 2 ^ (Nat.size k + n + 3) := by
  rw [Fintype.card_prod, forrelation_binary_coherent_workspace, card_reg, ← pow_add]

/-- On the source promise, the compiled binary word has the explicit
E.39 query count and a total bound in local gates. -/
theorem forrelation_binary_compiled_source_gap (n k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    ∃ word : List (AdjointStep (ForrelationCompiledWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ forrelationCompiledGateBudget n k m ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o))
        let probability := ProjectiveBranchMass (forrelationCompiledAccept n k) true
          (ApplyGate (evaluate oracle word) (forrelationCompiledInput n k))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨hδ, hm, hbudget⟩ := forrelation_source_gap_budget k hη hη₁
  exact forrelation_binary_compiled_readout n k hm hδ hη hbudget

end
end
end QuantumMachineLearning.Papers.MassiveData26
