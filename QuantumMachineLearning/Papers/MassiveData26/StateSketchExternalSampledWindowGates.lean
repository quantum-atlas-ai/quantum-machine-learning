module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSamplePauliTransport

/-!

# One coherent external control for a sampled phase window

Compute the conjunction into a clean wire, apply the sampled phase on that
wire, and uncompute the conjunction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist.avg)
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (GateCount)

noncomputable section
@[expose] public section

/-- Coherently controlling a window costs two Toffolis and, for the
negative native polarity, two CNOTs. The workspace wire is clean on input
and restored on output. -/
theorem stateSketch_external_sampled_window_gates {n M width : ℕ}
    (wires : Fin (n + 1) ↪ Fin width) (external native : Fin width)
    (hflags : external ≠ native) (he : external ≠ wires (Fin.last n))
    (hn : native ≠ wires (Fin.last n))
    (b : Fin (2 ^ n) → ℝ) (hash : SignCube (Fin (2 ^ n))) (time : ℝ)
    (record : Fin M → Fin (2 ^ n)) (active : Bool) :
    let scratch := wires (Fin.last n)
    ∃ word : List (ReflectionGate width), reflectionLegal word ∧
      GateCount (reflectionCompile word) ≤ M * (2 * n + 6) + (if active then 30 else 32) ∧
      ∀ (x : Reg width), x scratch = false →
        ApplyGate (reflectionProgramMatrix word) (Ket x) =
          (if x external && (x native == active) then
            Complex.exp ((FinDist.avg (fun j => stateSketchPhasePayoff n b hash time j
              (stateSketchAddressFromWires (fun i => x (wires i)))) record : ℂ) * Complex.I)
          else 1) • Ket x := by
  let scratch := wires (Fin.last n)
  let flag (x : Reg width) := x external && (x native == active)
  let update (x : Reg width) := Function.update x scratch (x scratch ^^ flag x)
  let toffoli := toffoliLocalSteps external native scratch
  let cmp : List (ReflectionGate width) :=
    toffoli ++ if active then [] else [Sum.inr (external, scratch)]
  obtain ⟨hcost, hlegal, hket⟩ := local_toffoli_fifteen_exact width external native scratch hflags he hn
  obtain ⟨phaseWord, hphaseLegal, hphaseCount, hphaseMatrix⟩ :=
    stateSketch_sampled_window_selected_wires wires b hash time record true
  let angle (x : Reg width) : ℂ :=
    if x scratch = true then
      Complex.exp ((FinDist.avg (fun j => stateSketchPhasePayoff n b hash time j
        (stateSketchAddressFromWires (fun i => x (wires i)))) record : ℂ) * Complex.I)
    else 1
  have htof (x : Reg width) :
      ApplyGate (reflectionProgramMatrix toffoli) (Ket x) =
        Ket (Function.update x scratch (x scratch ^^ (x external && x native))) := by
    rw [← run_reflectionCompile]
    exact hket x
  have hcmp (x : Reg width) :
      ApplyGate (reflectionProgramMatrix cmp) (Ket x) = Ket (update x) := by
    cases active
    · simp only [cmp, Bool.false_eq_true, ite_false, reflectionProgramMatrix_append,
        reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul, applyGate_mul, htof]
      rw [applyGate_cnotGate_ket width external scratch he]
      congr 1
      rw [Function.update_self, Function.update_of_ne he, Function.update_idem]
      have hbit (z a b : Bool) : ((z ^^ (a && b)) ^^ a) = (z ^^ (a && (b == false))) := by
        cases a <;> cases b <;> simp
      exact congrArg (Function.update x scratch) (hbit (x scratch) (x external) (x native))
    · simpa [cmp, update, flag] using htof x
  have hcmpLegal : reflectionLegal cmp := by
    apply (reflectionLegal_append _ _).2
    refine ⟨hlegal, ?_⟩
    cases active
    · change reflectionLegal [Sum.inr (external, scratch)]
      intro g hg
      rw [List.mem_singleton] at hg
      subst g
      exact he
    · simp [reflectionLegal]
  have hcmpCost : cmp.length = if active then 15 else 16 := by
    cases active <;> simp [cmp, toffoli, hcost]
  have hoff (x : Reg width) (i : Fin width) (hi : i ≠ scratch) : update x i = x i :=
    Function.update_of_ne hi ..
  have hon (x : Reg width) : update x scratch = (x scratch ^^ flag x) :=
    Function.update_self scratch (x scratch ^^ flag x) x
  have hinvol (x : Reg width) : update (update x) = x := by
    funext i
    by_cases hi : i = scratch
    · subst i
      rw [hon, hon]
      simp only [flag, hoff x external he, hoff x native hn, Bool.xor_assoc,
        Bool.xor_self, Bool.xor_false]
    · rw [hoff _ _ hi, hoff _ _ hi]
  have haddr (x : Reg width) : stateSketchAddressFromWires (fun i => update x (wires i)) =
      stateSketchAddressFromWires (fun i => x (wires i)) := by
    unfold stateSketchAddressFromWires
    congr 1
    funext i
    apply hoff
    intro h
    exact Fin.castSucc_ne_last i (wires.injective h)
  have hphase (x : Reg width) :
      ApplyGate (reflectionProgramMatrix phaseWord) (Ket x) = angle x • Ket x := by
    rw [hphaseMatrix]
    change ApplyGate (Matrix.diagonal angle) (Ket x) = _
    rw [applyGate_diagonal]
    funext y
    by_cases h : y = x
    · subst y
      simp
    · simp [Qatlib.Foundations.PureStateMath.Ket, h]
  refine ⟨cmp ++ phaseWord ++ cmp, ?_, ?_, ?_⟩
  · exact (reflectionLegal_append _ _).2 ⟨(reflectionLegal_append _ _).2 ⟨hcmpLegal, hphaseLegal⟩, hcmpLegal⟩
  · rw [gateCount_reflectionCompile, List.length_append, List.length_append,
      ← gateCount_reflectionCompile phaseWord, hcmpCost]
    cases active <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  · intro x hx
    change x scratch = false at hx
    simp only [reflectionProgramMatrix_append, applyGate_mul, hcmp, hphase,
      reflectionApplyGate_smul, hinvol]
    congr 1
    simp only [angle, hon, flag, hx, Bool.false_xor, haddr]

end
end
end QuantumMachineLearning.Papers.MassiveData26
