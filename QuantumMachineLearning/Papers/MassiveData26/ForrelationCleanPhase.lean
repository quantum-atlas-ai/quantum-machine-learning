module

public import Qatlib.Concepts.CircuitImpl.MultiControl.NoWorkTwoLevelSynthesis
public import Qatlib.Concepts.PhaseGeometry.Phase

/-!
# Controlled diagonal phases with one clean work bit

An unconditional diagonal target rotation followed by a multi-controlled
relative rotation implements the two phase choices. The actual elementary
circuit restores its work bit on arbitrary data states.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.PhaseGeometry.Phase
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelState)
open Qatlib.Foundations.QueryWordCore.Circuit (Run GateCount QueryCount run_gate)

noncomputable section
@[expose] public section

/-- Diagonal target phases with a separate choice when every control bit is true. -/
def forrelationControlledPhaseMatrix (d : ℕ) (base marked : Bool → ℂ) :
    Matrix (Reg d × Bool) (Reg d × Bool) ℂ :=
  diagonal (fun x => if allControlTrue d x.1 then marked x.2 else base x.2)

private theorem phase_diagonal_unitary (z : Bool → ℂ) (hz : ∀ b, IsPhase (z b)) :
    diagonal z ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext hz)

private theorem wire_phase_diagonal (d : ℕ) (w : Fin d) (z : Bool → ℂ) :
    wireGate d w (diagonal z) = diagonal (fun x : Reg d => z (x w)) := by
  ext x y
  rw [wireGate_apply]
  by_cases hxy : x = y
  · subst y
    simp
  · rw [diagonal_apply_ne _ hxy]
    split
    next h =>
      have hbit : x w ≠ y w := by
        intro he
        apply hxy
        funext i
        by_cases hi : i = w
        · simpa only [hi] using he
        · exact h i hi
      exact diagonal_apply_ne z hbit
    next _ => rfl

private theorem multi_phase_diagonal (d : ℕ) (z : Bool → ℂ) :
    multiKnownGate d (diagonal z) = diagonal (fun x : Reg d × Bool =>
      if allControlTrue d x.1 then z x.2 else 1) := by
  ext ⟨x, b⟩ ⟨y, c⟩
  by_cases hx : x = y <;> by_cases hb : b = c <;>
    simp [multiKnownGate, Matrix.one_apply, hx, hb]

private theorem clean_single_phase (d : ℕ) (z : Bool → ℂ) (ψ : QState (Reg d × Bool)) :
    ApplyGate (wireGate (d + 1 + 1) ⟨d, by omega⟩ (diagonal z)) (singleAncillaEmbed d ψ) =
      singleAncillaEmbed d (ApplyGate (diagonal (fun x : Reg d × Bool => z x.2)) ψ) := by
  rw [wire_phase_diagonal, applyGate_diagonal, applyGate_diagonal]
  funext y
  obtain ⟨⟨⟨x, b⟩, a⟩, rfl⟩ := (singleAncillaSplit d).symm.surjective y
  simp [singleAncillaEmbed, relabelState, tensorState_apply, mul_assoc]

/-- An exact local implementation of the two diagonal target choices uses one clean work
bit, zero oracle calls and at most `720 * (d + 1) + 7` elementary gates. -/
theorem forrelation_controlled_phase_clean (d : ℕ) (base marked : Bool → ℂ)
    (hbase : ∀ b, IsPhase (base b)) (hmarked : ∀ b, IsPhase (marked b)) :
    ∃ gs : List (ReflectionGate (d + 1 + 1)),
      reflectionLegal gs ∧ GateCount (reflectionCompile gs) ≤ 720 * (d + 1) + 7 ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      ∀ ψ : QState (Reg d × Bool),
        Run 1 (reflectionCompile gs) (singleAncillaEmbed d ψ) =
          singleAncillaEmbed d (ApplyGate (forrelationControlledPhaseMatrix d base marked) ψ) := by
  let relative (b : Bool) := marked b * star (base b)
  have hrelative (b : Bool) : IsPhase (relative b) := by
    have h₁ := hbase b
    have h₂ := hmarked b
    unfold IsPhase at h₁ h₂ ⊢
    change star (marked b * star (base b)) * (marked b * star (base b)) = 1
    rw [star_mul, star_star]
    calc
      base b * star (marked b) * (marked b * star (base b)) =
          (star (base b) * base b) * (star (marked b) * marked b) := by ring
      _ = 1 := by rw [h₁, h₂, one_mul]
  let p := knownQubitAnglesOfUnitary (diagonal relative)
  have hp : knownQubitUnitary p = diagonal relative :=
    (knownQubitEuler_explicit_angles_cover_unitaries _ (phase_diagonal_unitary relative hrelative)).1
  obtain ⟨gs, hgs, hlen, _, _, hrun⟩ := single_ancilla_known_control_local_table_and_cost d p
  let g : ReflectionGate (d + 1 + 1) := Sum.inl (⟨d, by omega⟩, diagonal base)
  refine ⟨g :: gs, ?_, ?_, queryCount_reflectionCompile _, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact phase_diagonal_unitary base hbase
    · exact hgs f hf
  · rw [gateCount_reflectionCompile, List.length_cons]
    omega
  · intro ψ
    simp only [reflectionCompile, List.map_cons, run_gate, g, reflectionGateMatrix]
    rw [clean_single_phase]
    change Run 1 (reflectionCompile gs) _ = _
    rw [hrun, hp]
    change singleAncillaEmbed d (ApplyGate (multiKnownGate d (diagonal relative))
      (ApplyGate (diagonal (fun x : Reg d × Bool => base x.2)) ψ)) = _
    rw [multi_phase_diagonal, ← applyGate_mul, Matrix.diagonal_mul_diagonal]
    have he (q : Reg d × Bool) :
        (if allControlTrue d q.1 then relative q.2 else 1) * base q.2 =
          (if allControlTrue d q.1 then marked q.2 else base q.2) := by
      by_cases h : allControlTrue d q.1
      · have hb := hbase q.2
        unfold IsPhase at hb
        simp only [h, ite_true, relative, mul_assoc, hb, mul_one]
      · simp [h]
    simp only [forrelationControlledPhaseMatrix, he]

end
end
end QuantumMachineLearning.Papers.MassiveData26
