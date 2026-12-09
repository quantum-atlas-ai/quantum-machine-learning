module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryCoherent
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationCleanPhase

/-!
# Projector phases of the binary Forrelation amplifier

The real-part signal qubit selects a phase or its conjugate. The
accepting phase involves two qubits. In an explicit binary layout
the input phase uses a linear-size controlled phase circuit with
one clean work bit.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.CoherentSim.CoherentOAA (AdjointStep swapQueries)
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP (rangeProjector)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth (allControlTrue allControlTrue_eq_decide)
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit (Run GateCount QueryCount)

noncomputable section
@[expose] public section

/-- The projector phase used at one step of the real-part QSVT amplifier. -/
def forrelationBinaryParallelPhase (n k : ℕ)
    (P : Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ) (z : ℂ) :
    Matrix (Bool × ForrelationBinaryWorkspace n k) (Bool × ForrelationBinaryWorkspace n k) ℂ :=
  select (fun signal => phaseRotation P (conjugateParallelPhase z signal))

/-- The selected diagonal coefficient on the two conjugate phase branches. -/
def forrelationSignalPhase (z : ℂ) (marked signal : Bool) : ℂ :=
  if marked = signal then z else star z

private theorem selected_coordinate_phase (n k : ℕ) (p : ForrelationBinaryWorkspace n k → Prop)
    [DecidablePred p] (z : ℂ) :
    forrelationBinaryParallelPhase n k (diagonal (fun x => if p x then (1 : ℂ) else 0)) z =
      diagonal (fun x => forrelationSignalPhase z (decide (p x.2)) x.1) := by
  unfold forrelationBinaryParallelPhase
  simp only [forrelationPhase_diagonal_indicator]
  ext ⟨b, x⟩ ⟨c, y⟩
  by_cases hxy : x = y
  · subst y
    by_cases h : p x <;> cases b <;> cases c <;>
      simp [select, forrelationSignalPhase, conjugateParallelPhase, diagonal_apply, h]
  · by_cases hbc : b = c <;> simp [select, diagonal_apply, hxy, hbc]

/-- Reorder the two phase qubits first, preserving the block and address as spectators. -/
def forrelationBinaryAcceptLayout (n k : ℕ) :
    (Bool × ForrelationBinaryWorkspace n k) ≃ ((Bool × Bool) × (Reg (Nat.size k) × Fin (2 ^ n))) where
  toFun x := ((x.1, x.2.2.1), (x.2.1, x.2.2.2))
  invFun x := (x.1.1, (x.2.1, (x.1.2, x.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The accepting phase is a two-qubit gate on the signal and interference wires. -/
theorem forrelation_binary_accepting_phase_local (n k : ℕ) (z : ℂ) :
    relabelGate (forrelationBinaryAcceptLayout n k)
      (forrelationBinaryParallelPhase n k (rangeProjector (eventAcceptedColumns (forrelationBinaryEvent n k))) z) =
      TensorGate (diagonal fun x : Bool × Bool => forrelationSignalPhase z (!x.2) x.1)
        (1 : Matrix (Reg (Nat.size k) × Fin (2 ^ n)) _ ℂ) := by
  rw [forrelationAcceptedProjector_diagonal, selected_coordinate_phase]
  rw [← Matrix.diagonal_one (n := Reg (Nat.size k) × Fin (2 ^ n)) (α := ℂ)]
  simp only [TensorGate, Matrix.diagonal_kronecker_diagonal, mul_one]
  ext ⟨b, s⟩ ⟨c, t⟩
  have h (x : ForrelationBinaryWorkspace n k) : decide (x ∈ forrelationBinaryEvent n k) = !x.2.1 := by
    cases hi : x.2.1 <;> simp [forrelationBinaryEvent, hi]
  simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
    Equiv.symm_apply_eq, forrelationBinaryAcceptLayout, Equiv.coe_fn_mk, h]
  rfl

private def complement (d : ℕ) : Reg d ≃ Reg d where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private def dataBits (n k : ℕ) : ForrelationBinaryWorkspace n k ≃ Reg (Nat.size k + (1 + n)) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (noWorkOneBitEquiv.symm)
    (forrelationAddressEquiv n)).trans (regAppendEquiv 1 n).symm)).trans
      (regAppendEquiv (Nat.size k) (1 + n)).symm

private theorem dataBits_input (n k : ℕ) :
    dataBits n k (forrelationBinaryInput n k) = fun _ => false := by
  apply (regAppendEquiv (Nat.size k) (1 + n)).injective
  simp only [dataBits, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, forrelationBinaryInput]
  apply Prod.ext
  · exact forrelationBlockEncoding_zero k
  · apply (regAppendEquiv 1 n).injective
    change (regAppendEquiv 1 n)
      ((regAppendEquiv 1 n).symm (noWorkOneBitEquiv.symm false,
        forrelationAddressEquiv n (forrelationUniformAddress n))) = _
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · change forrelationAddressEquiv n (forrelationUniformAddress n) = (fun _ => false)
      rw [forrelationUniformAddress, Equiv.apply_symm_apply]

/-- The block, interference and address bits are laid out as complemented controls.
The last data wire is the signal qubit. -/
@[no_expose] def forrelationBinaryInputLayout (n k : ℕ) :
    (Bool × ForrelationBinaryWorkspace n k) ≃ (Reg (Nat.size k + (1 + n)) × Bool) :=
  (Equiv.prodComm Bool (ForrelationBinaryWorkspace n k)).trans
    (Equiv.prodCongr ((dataBits n k).trans (complement _)) (Equiv.refl Bool))

/-- The signal bit is the last component of the control-target layout. -/
theorem forrelationBinaryInputLayout_signal (n k : ℕ) (x : Bool × ForrelationBinaryWorkspace n k) :
    (forrelationBinaryInputLayout n k x).2 = x.1 := by
  rw [forrelationBinaryInputLayout, Equiv.trans_apply]
  rfl

/-- The complemented control wires simultaneously test the initial block, address and interference bit. -/
theorem forrelationBinaryInputLayout_control (n k : ℕ) (x : Bool × ForrelationBinaryWorkspace n k) :
    allControlTrue _ (forrelationBinaryInputLayout n k x).1 = decide (x.2 = forrelationBinaryInput n k) := by
  rw [allControlTrue_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  change (∀ i, !(dataBits n k x.2 i) = true) ↔ x.2 = forrelationBinaryInput n k
  simp only [Bool.not_eq_true_eq_eq_false]
  constructor
  · intro h
    apply (dataBits n k).injective
    rw [dataBits_input]
    exact funext h
  · intro h i
    simp [h, dataBits_input]

/-- The input-projector phase tests every complemented data wire and
has opposite phase choices on the two signal branches. -/
theorem forrelation_binary_input_phase_controlled (n k : ℕ) (z : ℂ) :
    relabelGate (forrelationBinaryInputLayout n k)
      (forrelationBinaryParallelPhase n k (rangeProjector (eventInputColumn (forrelationBinaryInput n k))) z) =
      forrelationControlledPhaseMatrix (Nat.size k + (1 + n)) (forrelationSignalPhase z false) (forrelationSignalPhase z true) := by
  rw [forrelationInputProjector_diagonal, selected_coordinate_phase]
  ext x y
  by_cases h : x = y
  · subst y
    have hx := forrelationBinaryInputLayout_control n k ((forrelationBinaryInputLayout n k).symm x)
    rw [Equiv.apply_symm_apply] at hx
    simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply_eq,
      forrelationControlledPhaseMatrix, ← hx]
    have hs : ((forrelationBinaryInputLayout n k).symm x).1 = x.2 := by rfl
    rw [hs]
    cases allControlTrue (Nat.size k + (1 + n)) x.1 <;> rfl
  · have h' : (forrelationBinaryInputLayout n k).symm x ≠ (forrelationBinaryInputLayout n k).symm y :=
      fun he => h ((forrelationBinaryInputLayout n k).symm.injective he)
    simp [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, diagonal_apply_ne, h, h',
      forrelationControlledPhaseMatrix]

/-- A linear-size query-free circuit realizes the actual QSVT input phase
in the binary layout and returns the single clean work bit. -/
theorem forrelation_binary_input_phase_compiled (n k : ℕ) (z : ℂ) (hz : IsPhase z) :
    let d := Nat.size k + (1 + n)
    let e := forrelationBinaryInputLayout n k
    ∃ gs : List (ReflectionGate (d + 1 + 1)),
      reflectionLegal gs ∧ GateCount (reflectionCompile gs) ≤ 720 * (d + 1) + 7 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      ∀ ψ : QState (Reg d × Bool),
        Run 1 (reflectionCompile gs) (singleAncillaEmbed d ψ) =
          singleAncillaEmbed d (ApplyGate (relabelGate e
            (forrelationBinaryParallelPhase n k (rangeProjector (eventInputColumn (forrelationBinaryInput n k))) z)) ψ) := by
  have hstar : IsPhase (star z) := by
    unfold IsPhase at hz ⊢
    rw [star_star, mul_comm, hz]
  have h (m b : Bool) : IsPhase (forrelationSignalPhase z m b) := by
    unfold forrelationSignalPhase
    split
    · exact hz
    · exact hstar
  simpa only [forrelation_binary_input_phase_controlled] using
    forrelation_controlled_phase_clean (Nat.size k + (1 + n)) (forrelationSignalPhase z false) (forrelationSignalPhase z true) (h false) (h true)

private theorem phase_instruction_mem (n k : ℕ)
    (P Q : Matrix (ForrelationBinaryWorkspace n k) (ForrelationBinaryWorkspace n k) ℂ)
    (base : ℂ) (zs : List ℂ) (A : Matrix (Bool × ForrelationBinaryWorkspace n k) _ ℂ)
    (h : AdjointStep.gate A ∈ compileRealPartQSVT P Q base zs) :
    ∃ z : ℂ, (z = base ∨ z ∈ zs) ∧
      (A = forrelationBinaryParallelPhase n k P z ∨ A = forrelationBinaryParallelPhase n k Q z) := by
  induction zs generalizing P Q with
  | nil =>
    simp only [compileRealPartQSVT, conjugateParallelPhases, List.map_nil, compileParallelQSVT,
      List.mem_singleton, AdjointStep.gate.injEq] at h
    exact ⟨base, Or.inl rfl, Or.inr h⟩
  | cons z zs ih =>
    simp only [compileRealPartQSVT, conjugateParallelPhases, List.map_cons, compileParallelQSVT,
      List.mem_cons, AdjointStep.gate.injEq, reduceCtorEq, false_or] at h
    rcases h with h | h
    · exact ⟨z, Or.inr List.mem_cons_self, Or.inr h⟩
    · obtain ⟨i, hi, his⟩ := List.mem_map.mp h
      cases i with
      | forward => simp [swapQueries] at his
      | backward => simp [swapQueries] at his
      | gate B =>
        have he : B = A := AdjointStep.gate.inj (show AdjointStep.gate B = AdjointStep.gate A from his)
        subst B
        obtain ⟨v, hv, hmat⟩ := ih Q P hi
        refine ⟨v, hv.elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem _ hm)), hmat.symm⟩

/-- Every fixed phase instruction in the actual binary QSVT schedule is
one of the accepting or input phases, with an admissible scalar phase. -/
theorem forrelation_binary_qsvt_phase_instruction (n k : ℕ) (base : ℂ)
    (zs : List ℂ) (hb : IsPhase base) (hz : ∀ z ∈ zs, IsPhase z)
    (A : Matrix (Bool × ForrelationBinaryWorkspace n k) _ ℂ)
    (h : AdjointStep.gate A ∈ compileRealPartQSVT
      (rangeProjector (eventAcceptedColumns (forrelationBinaryEvent n k)))
      (rangeProjector (eventInputColumn (forrelationBinaryInput n k))) base zs) :
    ∃ z : ℂ, IsPhase z ∧
      (A = forrelationBinaryParallelPhase n k (rangeProjector (eventAcceptedColumns (forrelationBinaryEvent n k))) z ∨
       A = forrelationBinaryParallelPhase n k (rangeProjector (eventInputColumn (forrelationBinaryInput n k))) z) := by
  obtain ⟨z, hphase, hmat⟩ := phase_instruction_mem n k _ _ base zs A h
  exact ⟨z, hphase.elim (fun he => he.symm ▸ hb) (hz z), hmat⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
