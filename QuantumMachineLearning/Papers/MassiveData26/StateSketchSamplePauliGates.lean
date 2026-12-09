module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchControlledParityGates
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPhase
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedPreparationChannel

/-!

# Elementary gates for a sampled state-sketch phase

The sampled address determines the support of the Pauli string. The native
control is the last wire, and the other wires encode the Walsh address.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube boolSign)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (GateCount)
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel)
open QuantumMachineLearning.Papers.LearningExperiments21 (parityFanInValue)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private def pauliParitySign (b : Bool) : ℝ := if b then -1 else 1

private theorem pauliParitySign_xor (a b : Bool) :
    pauliParitySign (a ^^ b) = pauliParitySign a * pauliParitySign b := by
  cases a <;> cases b <;> norm_num [pauliParitySign]

private theorem pauliParitySign_fanInValue {n : ℕ} {pivot : Fin n} (x : Reg n)
    (wires : List {j : Fin n // j ≠ pivot}) :
    pauliParitySign (parityFanInValue x wires) = (wires.map (fun j => pauliParitySign (x j.1))).prod := by
  induction wires with
  | nil => rfl
  | cons j js ih => simp only [parityFanInValue, pauliParitySign_xor, ih, List.map_cons, List.prod_cons]

private def stateSketchAddressSupport (n : ℕ) (j : Fin (2 ^ n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => forrelationAddressEquiv n j i)

/-- Read the data wires, leaving the last wire as the native phase control. -/
def stateSketchAddressFromWires {n : ℕ} (x : Reg (n + 1)) : Fin (2 ^ n) :=
  (forrelationAddressEquiv n).symm (fun i => x i.castSucc)

private theorem stateSketch_walshSign_eq_support_prod (n : ℕ) (j : Fin (2 ^ n))
    (x : Reg (n + 1)) :
    stateSketchWalshSign n (stateSketchAddressFromWires x) j =
      ∏ i ∈ stateSketchAddressSupport n j, pauliParitySign (x i.castSucc) := by
  rw [stateSketchWalshSign, stateSketchAddressFromWires, Equiv.apply_symm_apply, walshKernel,
    stateSketchAddressSupport, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases forrelationAddressEquiv n j i <;> simp [pauliParitySign]

set_option maxHeartbeats 700000 in
/-- An explicit legal elementary word implements the Pauli-string phase
for any sampled address and either Boolean control polarity. It uses at most
two gates per data wire plus six gates, including the empty support case. -/
theorem stateSketch_sampled_address_controlled_phase_gates (n : ℕ) (j : Fin (2 ^ n))
    (θ : ℝ) (active : Bool) :
    ∃ word : List (ReflectionGate (n + 1)),
      reflectionLegal word ∧ GateCount (reflectionCompile word) ≤ 2 * n + 6 ∧
      ∀ x : Reg (n + 1), ApplyGate (reflectionProgramMatrix word) (Ket x) =
        (if x (Fin.last n) = active then
          Complex.exp (((θ * stateSketchWalshSign n (stateSketchAddressFromWires x) j : ℝ) : ℂ) *
            Complex.I)
        else 1) • Ket x := by
  let support := stateSketchAddressSupport n j
  by_cases hs : support.Nonempty
  · obtain ⟨i, hi⟩ := hs
    let wires : List {k : Fin (n + 1) // k ≠ i.castSucc} :=
      ((support.erase i).attach.toList).map fun k =>
        ⟨k.1.castSucc, fun he => (Finset.mem_erase.mp k.2).1 (Fin.castSucc_injective _ he)⟩
    have hc : Fin.last n ≠ i.castSucc := Ne.symm (Fin.castSucc_ne_last i)
    have hw : ∀ k ∈ wires, k.1 ≠ Fin.last n := by
      intro k hk
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hk
      exact Fin.castSucc_ne_last z.1
    refine ⟨stateSketchControlledParityPolarityWord θ active (Fin.last n) i.castSucc wires,
      stateSketchControlledParityPolarityWord_legal θ active (Fin.last n) i.castSucc hc wires,
      ?_, ?_⟩
    · rw [stateSketchControlledParityPolarityWord_gateCount]
      have hlen : wires.length ≤ n := by
        simp only [wires, List.length_map, Finset.length_toList, Finset.card_attach]
        simpa using Finset.card_le_univ (support.erase i)
      split <;> omega
    · intro x
      rw [stateSketchControlledParityPolarityWord_ket θ active (Fin.last n) i.castSucc hc wires hw]
      have hprod :
          (wires.map (fun k => pauliParitySign (x k.1))).prod =
            ∏ k ∈ support.erase i, pauliParitySign (x k.castSucc) := by
        simp only [wires, List.map_map, Function.comp_apply, Finset.prod_map_toList]
        exact Finset.prod_attach (support.erase i) (fun k => pauliParitySign (x k.castSucc))
      have hsign :
          stateSketchWalshSign n (stateSketchAddressFromWires x) j =
            pauliParitySign (x i.castSucc ^^ parityFanInValue x wires) := by
        rw [pauliParitySign_xor, pauliParitySign_fanInValue, hprod,
          Finset.mul_prod_erase support (fun k => pauliParitySign (x k.castSucc)) hi,
          stateSketch_walshSign_eq_support_prod]
      rw [hsign]
      cases hb : x i.castSucc ^^ parityFanInValue x wires <;> simp [pauliParitySign]
  · have hempty : support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    refine ⟨stateSketchEmptyControlledParityWord θ active (Fin.last n),
      stateSketchEmptyControlledParityWord_legal θ active (Fin.last n), ?_, ?_⟩
    · rw [stateSketchEmptyControlledParityWord_gateCount]
      omega
    · intro x
      rw [stateSketchEmptyControlledParityWord_ket, stateSketch_walshSign_eq_support_prod]
      change _ = (if x (Fin.last n) = active then
        Complex.exp (((θ * ∏ i ∈ support, pauliParitySign (x i.castSucc) : ℝ) : ℂ) * Complex.I)
        else 1) • Ket x
      simp [hempty]

private theorem stateSketch_phaseWords_resources {n : ℕ} {I : Type}
    (L : List I) (words : I → List (ReflectionGate n)) (bound : ℕ)
    (h : ∀ i, reflectionLegal (words i) ∧ (words i).length ≤ bound) :
    reflectionLegal (L.flatMap words) ∧ (L.flatMap words).length ≤ L.length * bound := by
  induction L with
  | nil => simp [reflectionLegal]
  | cons i L ih =>
    simp only [List.flatMap_cons, reflectionLegal_append, List.length_append, List.length_cons,
      Nat.succ_mul]
    exact ⟨⟨(h i).1, ih.1⟩, (Nat.add_le_add (h i).2 ih.2).trans (Nat.add_comm _ _).le⟩

private theorem stateSketch_phaseWords_ket {n : ℕ} {I : Type}
    (L : List I) (words : I → List (ReflectionGate n)) (angle : I → ℝ) (x : Reg n)
    (h : ∀ i, ApplyGate (reflectionProgramMatrix (words i)) (Ket x) =
      Complex.exp ((angle i : ℂ) * Complex.I) • Ket x) :
    ApplyGate (reflectionProgramMatrix (L.flatMap words)) (Ket x) =
      Complex.exp (((L.map angle).sum : ℂ) * Complex.I) • Ket x := by
  induction L with
  | nil => simp [reflectionProgramMatrix]
  | cons i L ih =>
    rw [List.flatMap_cons, reflectionProgramMatrix_append, applyGate_mul, h i,
      reflectionApplyGate_smul, ih, smul_smul, ← Complex.exp_add]
    simp only [List.map_cons, List.sum_cons, Complex.ofReal_add, add_mul]

set_option maxHeartbeats 1000000 in
/-- The elementary sample words implement the exact averaged phase of a
whole window. The gate count is linear in the window length and the number
of data wires, for either native control polarity. -/
theorem stateSketch_sampled_window_controlled_phase_gates {n M : ℕ}
    (b : Fin (2 ^ n) → ℝ) (hash : SignCube (Fin (2 ^ n))) (time : ℝ)
    (record : Fin M → Fin (2 ^ n)) (active : Bool) :
    ∃ word : List (ReflectionGate (n + 1)),
      reflectionLegal word ∧ GateCount (reflectionCompile word) ≤ M * (2 * n + 6) ∧
      ∀ x : Reg (n + 1), ApplyGate (reflectionProgramMatrix word) (Ket x) =
        (if x (Fin.last n) = active then
          Complex.exp ((FinDist.avg (fun j =>
            stateSketchPhasePayoff n b hash time j (stateSketchAddressFromWires x)) record : ℂ) *
            Complex.I)
         else 1) • Ket x := by
  let θ (i : Fin M) := time * boolSign (hash (record i)) * b (record i) / (M : ℝ)
  have h (i : Fin M) :=
    stateSketch_sampled_address_controlled_phase_gates n (record i) (θ i) active
  let words (i : Fin M) := (h i).choose
  let ids : List (Fin M) := List.ofFn id
  have hres : ∀ i, reflectionLegal (words i) ∧ (words i).length ≤ 2 * n + 6 := by
    intro i
    exact ⟨(h i).choose_spec.1, by
      simpa only [words, gateCount_reflectionCompile] using (h i).choose_spec.2.1⟩
  have htotal := stateSketch_phaseWords_resources ids words (2 * n + 6) hres
  refine ⟨ids.flatMap words, htotal.1, ?_, ?_⟩
  · simpa only [gateCount_reflectionCompile, ids, List.length_ofFn] using htotal.2
  · intro x
    let angle (i : Fin M) :=
      if x (Fin.last n) = active then
        stateSketchPhasePayoff n b hash time (record i) (stateSketchAddressFromWires x) / M else 0
    have hket (i : Fin M) : ApplyGate (reflectionProgramMatrix (words i)) (Ket x) =
        Complex.exp ((angle i : ℂ) * Complex.I) • Ket x := by
      rw [(h i).choose_spec.2.2 x]
      by_cases ha : x (Fin.last n) = active
      · have hangle : θ i * stateSketchWalshSign n (stateSketchAddressFromWires x) (record i) =
              stateSketchPhasePayoff n b hash time (record i) (stateSketchAddressFromWires x) / M := by
          dsimp only [θ, stateSketchPhasePayoff]
          ring
        simp only [ha, ite_true, angle, hangle]
      · simp [ha, angle]
    rw [stateSketch_phaseWords_ket ids words angle x hket]
    by_cases ha : x (Fin.last n) = active
    · simp only [ha, ite_true, ids, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
        angle, id_eq, Finset.sum_div, FinDist.avg]
    · simp [ha, ids, angle]

/-- Number the same control and address wires as the scheduled native phase channel. -/
def stateSketchNativePhaseNumber (n : ℕ) : Reg (n + 1) ≃ Fin (2 * 2 ^ n) :=
  (regSuccEquiv n).trans ((Equiv.prodComm (Reg n) Bool).trans
    ((Equiv.prodCongr (Equiv.refl Bool) (forrelationAddressEquiv n).symm).trans
      (sampledSineControlledIndexEquiv (2 ^ n))))

private theorem stateSketchNativePhaseNumber_apply {n : ℕ} (x : Reg (n + 1)) :
    stateSketchNativePhaseNumber n x =
      sampledSineControlledIndexEquiv (2 ^ n) (x (Fin.last n), stateSketchAddressFromWires x) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- The compiled local gate window implements the scheduled native sampled
channel, including its action on coherences. -/
theorem stateSketch_sampled_native_window_channel_gates {n M : ℕ}
    (b : Fin (2 ^ n) → ℝ) (hash : SignCube (Fin (2 ^ n))) (time : ℝ)
    (record : Fin M → Fin (2 ^ n)) :
    ∃ (word : List (ReflectionGate (n + 1))) (hlegal : reflectionLegal word),
      GateCount (reflectionCompile word) ≤ M * (2 * n + 6) ∧
      (stateSketchNumberedUnitaryChannel (stateSketchNativePhaseNumber n)
        (reflectionProgramMatrix word) (reflectionProgramMatrix_unitary word hlegal)).map =
      (stateSketchSampledControlledChannel b hash time record).map := by
  obtain ⟨word, hlegal, hcount, hket⟩ :=
    stateSketch_sampled_window_controlled_phase_gates b hash time record true
  let number := stateSketchNativePhaseNumber n
  let θ (k : Fin (2 * 2 ^ n)) :=
    FinDist.avg (fun j => stateSketchControlledPayoff n b hash time j k) record
  have hAngle (x : Reg (n + 1)) : phase (θ (number x)) =
      if x (Fin.last n) = true then
        Complex.exp ((FinDist.avg (fun j =>
          stateSketchPhasePayoff n b hash time j (stateSketchAddressFromWires x)) record : ℂ) *
          Complex.I)
      else 1 := by
    rw [show number x = _ from stateSketchNativePhaseNumber_apply x]
    unfold θ
    rw [state_sketch_controlled_mean_angle, sampledSineControlledPhaseAngle_eq_singleControlAngle]
    by_cases h : x (Fin.last n)
    · simp [sampledSineSingleControlAngle, h, phase, mul_comm]
    · simp [sampledSineSingleControlAngle, h]
  have hmat : reflectionProgramMatrix word =
      Matrix.diagonal (fun x => phase (θ (number x))) := by
    apply Matrix.ext
    intro i j
    rw [← applyGate_eq_mulVec_ket (reflectionProgramMatrix word) j i, hket j, ← hAngle j]
    by_cases hij : i = j
    · subst j
      simp [Qatlib.Foundations.PureStateMath.Ket]
    · simp [Qatlib.Foundations.PureStateMath.Ket, hij]
  refine ⟨word, hlegal, hcount, ?_⟩
  change conjBranch ((reflectionProgramMatrix word).submatrix number.symm number.symm) =
    conjBranch (Matrix.diagonal (fun k => phase (θ k)))
  rw [hmat]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simp
  · have hij' : number.symm i ≠ number.symm j := fun h => hij (number.symm.injective h)
    simp [hij, hij']


end
end
end QuantumMachineLearning.Papers.MassiveData26
