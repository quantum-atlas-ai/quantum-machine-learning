module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryOutput
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinarySignal
import Mathlib.Tactic.Ring

/-!
# Local compilation of the final Forrelation flag

Inverse signal preparation makes acceptance a computational basis
test. One multi-controlled NOT writes that test into the designated
output and restores the work qubit used by the amplifier.
-/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 4096

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.QsvtCore.QsVtMain (cppNot)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (phaseLiftWord phaseLiftWord_counts phaseLiftWord_evaluate
  phaseLiftWord_wellFormed)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit (Run GateCount QueryCount)

noncomputable section
@[expose] public section

/-- Signal and data controls of the final output flag. -/
abbrev ForrelationFlagData (n k : ℕ) := Bool × ForrelationBinaryWorkspace n k
/-- Number of data controls on the final output flip. -/
abbrev forrelationFlagControlCount (n k : ℕ) := Nat.size k + (1 + n) + 1

private def complementedBit : Bool ≃ Reg 1 where
  toFun b _ := !b
  invFun x := !(x 0)
  left_inv b := by cases b <;> rfl
  right_inv x := by
    funext i
    have h : i = 0 := Subsingleton.elim _ _
    simp [h]

private def flagControls (n k : ℕ) : ForrelationFlagData n k ≃ Reg (forrelationFlagControlCount n k) :=
  (forrelationBinaryInputLayout n k).trans
    ((Equiv.prodCongr (Equiv.refl _) complementedBit).trans (regAppendEquiv _ 1).symm)

private theorem flag_controls_test (n k : ℕ) (x : ForrelationFlagData n k) :
    allControlTrue _ (flagControls n k x) = decide (x = (false, forrelationBinaryInput n k)) := by
  let d := Nat.size k + (1 + n)
  let e := forrelationBinaryInputLayout n k
  have hsplit : regAppendEquiv d 1 (flagControls n k x) = ((e x).1, complementedBit x.1) := by
    change (regAppendEquiv d 1) ((regAppendEquiv d 1).symm ((e x).1, complementedBit (e x).2)) = _
    rw [Equiv.apply_symm_apply]
    change ((e x).1, complementedBit (forrelationBinaryInputLayout n k x).2) = _
    rw [forrelationBinaryInputLayout_signal]
  have he := forrelationBinaryInputLayout_control n k x
  rw [allControlTrue_eq_decide] at he ⊢
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have hsplit' := congrArg (regAppendEquiv d 1) (funext h)
    rw [hsplit] at hsplit'
    have hᵢ : ∀ i, (e x).1 i = true := fun i => congrArg (fun y => y.1 i) hsplit'
    have hₛ : !x.1 = true := congrArg (fun y => y.2 (0 : Fin 1)) hsplit'
    rw [show decide (∀ i, (e x).1 i = true) = true from decide_eq_true hᵢ] at he
    exact Prod.ext (Bool.eq_false_of_not_eq_true' hₛ) (of_decide_eq_true he.symm)
  · intro h
    have hₛ : x.1 = false := congrArg Prod.fst h
    have hᵢ : x.2 = forrelationBinaryInput n k := congrArg Prod.snd h
    simp [hᵢ] at he
    have hh : flagControls n k x = fun _ => true := by
      apply (regAppendEquiv d 1).injective
      rw [hsplit]
      refine Prod.ext (funext he) ?_
      change complementedBit x.1 = (fun _ : Fin 1 => true)
      simp [complementedBit, hₛ]
    exact fun i => congrFun hh i

private def flagTargetLayout (n k : ℕ) : (Bool × ForrelationFlagData n k) ≃ (Reg (forrelationFlagControlCount n k) × Bool) :=
  (Equiv.prodComm Bool (ForrelationFlagData n k)).trans (Equiv.prodCongr (flagControls n k) (Equiv.refl Bool))

/-- Put data controls first, then the output and the reusable work wire. -/
@[no_expose] def forrelationFlagLayout (n k : ℕ) :
    ForrelationOutputWorkspace n k ≃ Reg (forrelationFlagControlCount n k + 1 + 1) :=
  (Equiv.prodAssoc Bool (ForrelationFlagData n k) (Reg 1)).symm.trans
    ((Equiv.prodCongr (flagTargetLayout n k) (Equiv.refl (Reg 1))).trans (singleAncillaSplit _).symm)

private theorem flag_matrix_in_layout (n k : ℕ) :
    relabelGate (flagTargetLayout n k) (cppNot (forrelationOutputBasisProjector n k)) =
      multiKnownGate (forrelationFlagControlCount n k) PauliX := by
  let eqv := flagControls n k
  have hx (x : Reg (forrelationFlagControlCount n k)) : allControlTrue _ x = decide (eqv.symm x = (false, forrelationBinaryInput n k)) := by
    have h := flag_controls_test n k (eqv.symm x)
    change allControlTrue _ (eqv (eqv.symm x)) = _ at h
    rwa [Equiv.apply_symm_apply] at h
  rw [forrelationOutputBasisProjector, forrelationInputProjector_diagonal]
  ext ⟨x, b⟩ ⟨y, c⟩
  change cppNot (diagonal _) (b, eqv.symm x) (c, eqv.symm y) = multiKnownGate _ PauliX (x, b) (y, c)
  by_cases h : x = y
  · subst y
    by_cases hi : eqv.symm x = (false, forrelationBinaryInput n k) <;> cases b <;> cases c <;>
      simp [cppNot, multiKnownGate, hx, hi, PauliX, permMatrix]
  · have he : eqv.symm x ≠ eqv.symm y := fun h' => h (eqv.symm.injective h')
    by_cases hc : b = c <;> simp [cppNot, multiKnownGate, diagonal_apply_ne, hc, h, he]

/-- Adjoin a clean work bit after the output and signal-data registers. -/
def forrelationFlagWorkState (n k : ℕ) (ψ : QState (Bool × ForrelationFlagData n k)) :
    QState (ForrelationOutputWorkspace n k) :=
  relabelState (Equiv.prodAssoc Bool (ForrelationFlagData n k) (Reg 1)) (forrelationWorkState ψ)

private theorem flag_work_layout (n k : ℕ) (ψ : QState (Bool × ForrelationFlagData n k)) :
    relabelState (forrelationFlagLayout n k) (forrelationFlagWorkState n k ψ) =
      singleAncillaEmbed _ (relabelState (flagTargetLayout n k) ψ) := by
  funext x
  rfl

private theorem flag_work_tensor (n k : ℕ) (χ : QState Bool) (ψ : QState (ForrelationFlagData n k)) :
    forrelationFlagWorkState n k (TensorState χ ψ) = TensorState χ (forrelationWorkState ψ) := by
  funext ⟨b, x, a⟩
  simp [forrelationFlagWorkState, forrelationWorkState, relabelState, tensorState_apply, mul_assoc]

/-- The marking word's Born probability ignores the normalized work qubit. -/
theorem forrelation_flag_work_probability (n k : ℕ) (ψ : QState (Bool × ForrelationFlagData n k)) :
    MeasureProb (forrelationFlagWorkState n k ψ) (forrelationOutputTrue n k) =
      MeasureProb ψ ({true} ×ˢ Finset.univ) := by
  let e := Equiv.prodAssoc Bool (ForrelationFlagData n k) (Reg 1)
  have h : (({true} ×ˢ (Finset.univ : Finset (ForrelationFlagData n k))) ×ˢ (Finset.univ : Finset (Reg 1))).map
      e.toEmbedding = forrelationOutputTrue n k := by
    ext ⟨b, x, a⟩
    simp [e, forrelationOutputTrue]
  rw [← h, forrelationFlagWorkState, measureProb_relabelState, forrelationWorkState,
    measureProb_tensorState_left (normalized_ket _)]

/-- A terminal controlled NOT writes the basis test into the output.
The literal one- and two-qubit gate list restores the work qubit. -/
theorem forrelation_binary_flag_mark_compiled (n k : ℕ) :
    ∃ word : List (AdjointStep (ForrelationOutputWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 0 ∧
      adjointGateCount word ≤ 720 * (forrelationFlagControlCount n k + 1) + 6 ∧
      (∀ V, AdjointStep.gate V ∈ word → ∃ g : ReflectionGate (forrelationFlagControlCount n k + 1 + 1),
        reflectionGateLegal g ∧ V = relabelGate (forrelationFlagLayout n k).symm (reflectionGateMatrix g)) ∧
      ∀ oracle ψ, ApplyGate (evaluate oracle word) (forrelationFlagWorkState n k ψ) =
        forrelationFlagWorkState n k (ApplyGate (cppNot (forrelationOutputBasisProjector n k)) ψ) := by
  let p := knownQubitAnglesOfUnitary PauliX
  have hp : knownQubitUnitary p = PauliX :=
    (knownQubitEuler_explicit_angles_cover_unitaries _ pauliX_unitary).1
  obtain ⟨gs, hgs, hg, _, _, hrun⟩ := single_ancilla_known_control_local_table_and_cost (forrelationFlagControlCount n k) p
  obtain ⟨word, hw, hq, hc, hloc, he⟩ :=
    forrelation_relabel_local_word (forrelationFlagLayout n k).symm gs hgs
  refine ⟨word, hw, hq, hc.le.trans hg, ?_, ?_⟩
  · intro V hV
    obtain ⟨g, hg', hV⟩ := hloc V hV
    exact ⟨g, hgs g hg', hV⟩
  · intro oracle ψ
    rw [he, Equiv.symm_symm, flag_work_layout, hrun, hp, ← flag_matrix_in_layout]
    change relabelState (forrelationFlagLayout n k).symm (singleAncillaEmbed _
      (ApplyGate (relabelGate (flagTargetLayout n k) (cppNot (forrelationOutputBasisProjector n k)))
        (relabelState (flagTargetLayout n k) ψ))) = _
    rw [applyGate_relabelGate, ← flag_work_layout, relabelState_relabelState]

/-- The terminal mark and inverse signal rotation need this many local gates. -/
def forrelationTerminalGateCost (n k : ℕ) : ℕ := 720 * (Nat.size k + (1 + n) + 1 + 1) + 7

/-- The actual query-free terminal word gives the original accepting
projective probability by measuring only the output bit. -/
theorem forrelation_binary_terminal_word (n k : ℕ) :
    ∃ word : List (AdjointStep (ForrelationOutputWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 0 ∧
      adjointGateCount word ≤ forrelationTerminalGateCost n k ∧
      ∀ (oracle : Matrix (ForrelationOutputWorkspace n k) _ ℂ) (ψ : QState (ForrelationFlagData n k)), MeasureProb
        (ApplyGate (evaluate oracle word) (TensorState (Ket false) (forrelationWorkState ψ)))
        (forrelationOutputTrue n k) =
          ProjectiveBranchMass (forrelationCompiledAccept n k) true (forrelationWorkState ψ) := by
  obtain ⟨mark, hw, hq, hg, _, hmark⟩ := forrelation_binary_flag_mark_compiled n k
  let T := parallelOracle (J := Bool) (forrelationTerminalRotation n k)
  have hT : T ∈ Matrix.unitaryGroup _ ℂ := parallelOracle_unitary (forrelationTerminalRotation_unitary n k)
  refine ⟨mark ++ [.gate T], hw.append (by simp [hT]), ?_, ?_, ?_⟩
  · rw [adjointQueryCount_append, hq]
    rfl
  · rw [adjointGateCount_append, adjointGateCount, adjointGateCount]
    exact Nat.add_le_add_right hg 1
  · intro oracle ψ
    rw [evaluate_append, applyGate_mul]
    simp only [evaluate, instructionMatrix, Matrix.mul_one]
    have he : T = TensorGate (1 : Matrix Bool Bool ℂ) (forrelationTerminalRotation n k) :=
      parallelOracle_eq_kronecker _
    rw [he, applyGate_tensorGate, applyGate_one, forrelationTerminalRotation,
      forrelation_work_lift_action, ← flag_work_tensor, hmark, forrelation_flag_work_probability,
      forrelation_cpp_flag_probability]
    rw [← forrelation_work_branch_mass, ← forrelation_work_lift_action]
    exact forrelation_terminal_rotated_probability n k (forrelationWorkState ψ)

/-- One signal preparation, the fully expanded amplifier, and the terminal gate list. -/
def forrelationOutputLocalGateBudget (n k m : ℕ) : ℕ :=
  forrelationTerminalGateCost n k + forrelationCompiledGateBudget n k m + 1

/-- The separate output bit, signal bit and work bit are all included
in the binary workspace count. -/
theorem forrelation_binary_local_output_workspace (n k : ℕ) :
    Fintype.card (ForrelationOutputWorkspace n k) = 2 ^ (Nat.size k + n + 4) := by
  change Fintype.card (Bool × ForrelationCompiledWorkspace n k) = _
  rw [Fintype.card_prod, Fintype.card_bool, forrelation_binary_compiled_workspace, ← pow_succ']

/-- For addresses covering the compiled block-swap bound, the uniform
word including preparation and output uses at most `13000 m (k+1) n` gates. -/
theorem forrelation_output_local_budget_linear (n k m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (hw : Nat.size k ≤ n) (hs : forrelationBlockSwapGateBound (Nat.size k) ≤ n) :
    forrelationOutputLocalGateBudget n k m ≤ 13000 * (m * (k + 1) * n) := by
  have hg := forrelation_compiled_gate_budget_linear n k m hn hm hw hs
  have ht : forrelationTerminalGateCost n k + 1 ≤ 3608 * n := by
    unfold forrelationTerminalGateCost
    omega
  have hK : 1 ≤ m * (k + 1) := Nat.succ_le_of_lt (Nat.mul_pos hm (Nat.succ_pos k))
  have ha : n ≤ m * (k + 1) * n := by
    simpa only [one_mul] using Nat.mul_le_mul_right n hK
  unfold forrelationOutputLocalGateBudget
  calc
    _ = (forrelationTerminalGateCost n k + 1) + forrelationCompiledGateBudget n k m := by ring
    _ ≤ 3608 * n + 9000 * (m * (k + 1) * n) := Nat.add_le_add ht hg
    _ ≤ 3608 * (m * (k + 1) * n) + 9000 * (m * (k + 1) * n) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 3608 ha) _
    _ = 12608 * (m * (k + 1) * n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- The source promise is decided by one output bit of a local gate word
starting in the computational basis. The final readout is compiled using
the same work qubit and no additional oracle calls. -/
theorem forrelation_binary_local_output_word_of_body (n k cost : ℕ) {η : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1 / 3) (hword : ForrelationBinaryQueryBody n k cost) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    ∃ word : List (AdjointStep (ForrelationOutputWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ forrelationTerminalGateCost n k + forrelationCompiledBudgetOf n k m cost + 1 ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := parallelOracle (forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o)))
        let probability := MeasureProb
          (ApplyGate (evaluate oracle word) (TensorState (Ket false) (forrelationCompiledZero n k)))
          (forrelationOutputTrue n k)
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  obtain ⟨hδ, hm, hb⟩ := forrelation_source_gap_budget k hη hη₁
  obtain ⟨body, hw, hq, hg, hr⟩ := forrelation_binary_compiled_clean_readout_of_body n k cost hm hδ hη hb hword
  obtain ⟨terminal, hterm, htq, htg, hread⟩ := forrelation_binary_terminal_word n k
  let lift := phaseLiftWord (parallelOracle (J := Bool)) body
  let init := parallelOracle (J := Bool) (forrelationInitialRotation n k)
  have hinit : init ∈ Matrix.unitaryGroup _ ℂ := parallelOracle_unitary (forrelationInitialRotation_unitary n k)
  have hl := phaseLiftWord_wellFormed (parallelOracle (J := Bool)) (fun _ h => parallelOracle_unitary h) hw
  have hc := phaseLiftWord_counts (parallelOracle (J := Bool)) body
  refine ⟨(terminal ++ lift) ++ [.gate init], (hterm.append hl).append (by simp [hinit]), ?_, ?_, ?_⟩
  · rw [adjointQueryCount_append, adjointQueryCount_append, htq, hc.1, hq, Nat.zero_add]
    rfl
  · rw [adjointGateCount_append, adjointGateCount_append, hc.2]
    exact Nat.add_le_add_right (Nat.add_le_add htg hg) 1
  · intro o ho
    let O := forrelationWorkLift (parallelOracle (J := Bool) (forrelationBinaryOracle n k o))
    have he : evaluate (parallelOracle (J := Bool) O) lift = parallelOracle (evaluate O body) := by
      exact phaseLiftWord_evaluate (parallelOracle (J := Bool)) parallel_select_one
        (fun _ _ => (parallel_select_mul _ _).symm) (fun A => (parallelOracle_adjoint A).symm) O body
    have hx (U : Matrix (ForrelationCompiledWorkspace n k) _ ℂ) (ψ : QState (ForrelationCompiledWorkspace n k)) :
        ApplyGate (parallelOracle (J := Bool) U) (TensorState (Ket false) ψ) =
          TensorState (Ket false) (ApplyGate U ψ) := by
      rw [show parallelOracle (J := Bool) U = TensorGate (1 : Matrix Bool Bool ℂ) U from
        parallelOracle_eq_kronecker U, applyGate_tensorGate, applyGate_one]
    have hbody := hr o ho
    obtain ⟨⟨ψ, hψ⟩, hlo, hhi⟩ := hbody
    dsimp only
    rw [evaluate_append, evaluate_append, applyGate_mul, applyGate_mul]
    simp only [evaluate, instructionMatrix, Matrix.mul_one]
    rw [he, show init = parallelOracle (J := Bool) (forrelationInitialRotation n k) from rfl, hx,
      forrelation_initial_rotation_action, hx, hψ, hread]
    rw [hψ] at hlo hhi
    exact ⟨hlo, hhi⟩

/-- The source output-bit circuit using the per-block swap implementation. -/
theorem forrelation_binary_local_output_word (n k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    ∃ word : List (AdjointStep (ForrelationOutputWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ forrelationOutputLocalGateBudget n k m ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := parallelOracle (forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o)))
        let probability := MeasureProb
          (ApplyGate (evaluate oracle word) (TensorState (Ket false) (forrelationCompiledZero n k)))
          (forrelationOutputTrue n k)
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) :=
  forrelation_binary_local_output_word_of_body n k _ hη hη₁
    (forrelation_binary_numbered_query_word n k)

end
end
end QuantumMachineLearning.Papers.MassiveData26
