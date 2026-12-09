module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationNumberedQueries
public import Qatlib.Concepts.QftPreparation.LocalQFTImplementation
import Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws

/-!
# Per-wire Hadamard gates in the numbered Forrelation word

Reindex the pinned local Hadamard word along the source address
equivalence. Apply its gates singly or with the interference qubit as a
control. The address expansion retains the actual numbered oracle.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.BlockEncoding.Postselection.Encoding
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.Execution.WorkspaceCP (rangeProjector)
open Qatlib.Concepts.PhaseGeometry.Phase (phaseRotation)
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.PhaseErrorBound.PhaseErrorSum
open Qatlib.Concepts.QftPreparation.LocalQFTImplementation (localHadamard localProgramMatrix_localHadamard)
open Qatlib.Concepts.GateVocabulary.GateVocab.CircuitRelabel (relabelGate_one relabelGate_mul)
open Qatlib.Concepts.BlockEncoding.EncodingCore (relabelGate_mem_unitary)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel)

noncomputable section
@[expose] public section

/-- The real Walsh matrix of the numbered task is the bitwise Hadamard
matrix under the task's existing address equivalence. -/
theorem forrelationHadamard_eq_local_register (n : ℕ) :
    (forrelationHadamard n).map Complex.ofReal =
      relabelGate (forrelationAddressEquiv n).symm (HadamardN n) := by
  have hs : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
    exact (show ∀ m : ℕ, Real.sqrt ((2 : ℝ) ^ m) = Real.sqrt 2 ^ m from by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Real.sqrt_mul (by positivity), ih, ← pow_succ]) n
  ext x y
  let a := forrelationAddressEquiv n x
  let b := forrelationAddressEquiv n y
  change ((walshKernel a b / Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) = HadamardN n a b
  rw [hadamardN_apply, Complex.ofReal_div, hs, Complex.ofReal_pow, div_eq_mul_inv, ← inv_pow, mul_comm]
  congr 1
  unfold walshKernel
  push_cast
  apply Finset.prod_congr rfl
  intro i _
  split_ifs <;> simp

/-- One numbered address gate is a Hadamard on the specified Boolean wire. -/
def forrelationAddressHadamard (n : ℕ) (i : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  relabelGate (forrelationAddressEquiv n).symm (localGateMatrix (.h i))

/-- The address step leaves all wires other than its specified wire unchanged. -/
theorem forrelationAddressHadamard_apply (n : ℕ) (i : Fin n) (x y : Fin (2 ^ n)) :
    forrelationAddressHadamard n i x y =
      if ∀ j : Fin n, j ≠ i → forrelationAddressEquiv n x j = forrelationAddressEquiv n y j
      then Hadamard (forrelationAddressEquiv n x i) (forrelationAddressEquiv n y i) else 0 := by
  change localGateMatrix (.h i) (forrelationAddressEquiv n x) (forrelationAddressEquiv n y) = _
  exact localGateMatrix_h n i _ _

/-- Lift a local address gate without acting on the spectator register. -/
def forrelationLiftAddressGateOn (J : Type) [DecidableEq J] (n : ℕ) (controlled : Bool)
    (U : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (J × (Bool × Fin (2 ^ n))) (J × (Bool × Fin (2 ^ n))) ℂ :=
  let V := relabelGate (forrelationAddressEquiv n).symm U
  TensorGate (1 : Matrix J J ℂ)
    (if controlled then forrelationControlled V else TensorGate (1 : Matrix Bool Bool ℂ) V)

@[nolint unusedArguments]
private theorem forrelationLiftAddressGateOn_one (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (controlled : Bool) :
    forrelationLiftAddressGateOn J n controlled 1 = 1 := by
  cases controlled <;>
    simp [forrelationLiftAddressGateOn, relabelGate_one, forrelationControlled_one, tensorGate_one]

private theorem forrelationLiftAddressGateOn_mul (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (controlled : Bool)
    (U V : Matrix (Reg n) (Reg n) ℂ) :
    forrelationLiftAddressGateOn J n controlled (U * V) =
      forrelationLiftAddressGateOn J n controlled U * forrelationLiftAddressGateOn J n controlled V := by
  cases controlled <;>
    simp [forrelationLiftAddressGateOn, relabelGate_mul, forrelationControlled_mul, tensorGate_mul]

private theorem forrelationLiftAddressGateOn_unitary (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (controlled : Bool)
    (U : Matrix (Reg n) (Reg n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    forrelationLiftAddressGateOn J n controlled U ∈ Matrix.unitaryGroup (J × (Bool × Fin (2 ^ n))) ℂ := by
  have hV := relabelGate_mem_unitary hU (forrelationAddressEquiv n).symm
  unfold forrelationLiftAddressGateOn
  apply tensorGate_unitary (one_mem _)
  cases controlled
  · exact tensorGate_unitary (one_mem _) hV
  · exact forrelationControlled_unitary hV

/-- The actual numbered word uses one local address step per wire. -/
def forrelationAddressWord (J : Type) [DecidableEq J] (n : ℕ) (controlled : Bool) :
    List (AdjointStep (J × (Bool × Fin (2 ^ n)))) :=
  (localHadamard n).reverse.map (fun g => .gate (forrelationLiftAddressGateOn J n controlled (localGateMatrix g)))

private theorem evaluate_liftAddress (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (controlled : Bool)
    (oracle : Matrix (J × (Bool × Fin (2 ^ n))) (J × (Bool × Fin (2 ^ n))) ℂ)
    (gs : List (LocalQFTGate n)) :
    evaluate oracle (gs.reverse.map (fun g => .gate (forrelationLiftAddressGateOn J n controlled (localGateMatrix g)))) =
      forrelationLiftAddressGateOn J n controlled (localProgramMatrix gs) := by
  induction gs with
  | nil => simp [evaluate, forrelationLiftAddressGateOn_one]
  | cons g gs ih =>
    rw [List.reverse_cons, List.map_append, evaluate_append, ih, localProgramMatrix_cons,
      forrelationLiftAddressGateOn_mul]
    simp [evaluate, instructionMatrix]

/-- The per-wire steps evaluate to the desired ordinary or controlled
Walsh transform, independently of the oracle matrix. -/
theorem forrelationAddressWord_evaluate (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (controlled : Bool)
    (oracle : Matrix (J × (Bool × Fin (2 ^ n))) (J × (Bool × Fin (2 ^ n))) ℂ) :
    evaluate oracle (forrelationAddressWord J n controlled) =
      TensorGate (1 : Matrix J J ℂ)
        (if controlled then forrelationControlled ((forrelationHadamard n).map Complex.ofReal)
         else TensorGate (1 : Matrix Bool Bool ℂ) ((forrelationHadamard n).map Complex.ofReal)) := by
  unfold forrelationAddressWord
  rw [evaluate_liftAddress, localProgramMatrix_localHadamard, forrelationLiftAddressGateOn,
    ← forrelationHadamard_eq_local_register]

/-- The address word consists of n unitary gates and makes no oracle calls. -/
theorem forrelationAddressWord_resources (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (controlled : Bool) :
    WellFormedAdjointCircuit (forrelationAddressWord J n controlled) ∧
      adjointQueryCount (forrelationAddressWord J n controlled) = 0 ∧
      adjointGateCount (forrelationAddressWord J n controlled) = n := by
  have h (gs : List (LocalQFTGate n)) :
      let word : List (AdjointStep (J × (Bool × Fin (2 ^ n)))) :=
        gs.map (fun g => .gate (forrelationLiftAddressGateOn J n controlled (localGateMatrix g)))
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 0 ∧ adjointGateCount word = gs.length := by
    induction gs with
    | nil => simp [WellFormedAdjointCircuit.nil, adjointQueryCount, adjointGateCount]
    | cons g gs ih =>
      have hg := forrelationLiftAddressGateOn_unitary J n controlled _ (localGateMatrix_unitary g)
      simpa [WellFormedAdjointCircuit.gate_cons_iff, adjointQueryCount, adjointGateCount, hg] using ih
  simpa [forrelationAddressWord, localHadamard] using h (localHadamard n).reverse

/-- Lift a gate to the original numbered block register. -/
def forrelationLiftAddressGate (n k : ℕ) (controlled : Bool)
    (U : Matrix (Reg n) (Reg n) ℂ) :
    Matrix (ForrelationNumberedWorkspace n k) (ForrelationNumberedWorkspace n k) ℂ :=
  forrelationLiftAddressGateOn (Fin (k + 1)) n controlled U

/-- The local address steps for the original numbered block register. -/
def forrelationAddressHadamardWord (n k : ℕ) (controlled : Bool) :
    List (AdjointStep (ForrelationNumberedWorkspace n k)) :=
  forrelationAddressWord (Fin (k + 1)) n controlled

/-- Exact matrix of the local address steps on the original workspace. -/
theorem forrelationAddressHadamardWord_evaluate (n k : ℕ) (controlled : Bool)
    (oracle : Matrix (ForrelationNumberedWorkspace n k) (ForrelationNumberedWorkspace n k) ℂ) :
    evaluate oracle (forrelationAddressHadamardWord n k controlled) =
      TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (if controlled then forrelationControlled ((forrelationHadamard n).map Complex.ofReal)
         else TensorGate (1 : Matrix Bool Bool ℂ) ((forrelationHadamard n).map Complex.ofReal)) :=
  forrelationAddressWord_evaluate (Fin (k + 1)) n controlled oracle

/-- The original address word uses n gates and no queries. -/
theorem forrelationAddressHadamardWord_resources (n k : ℕ) (controlled : Bool) :
    WellFormedAdjointCircuit (forrelationAddressHadamardWord n k controlled) ∧
      adjointQueryCount (forrelationAddressHadamardWord n k controlled) = 0 ∧
      adjointGateCount (forrelationAddressHadamardWord n k controlled) = n :=
  forrelationAddressWord_resources (Fin (k + 1)) n controlled

/-- A Hadamard on the interference qubit, leaving both registers unchanged. -/
def forrelationInterferenceGate (n k : ℕ) :
    Matrix (ForrelationNumberedWorkspace n k) (ForrelationNumberedWorkspace n k) ℂ :=
  TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (TensorGate Hadamard (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))

/-- One numbered query and its two block swaps, with a per-wire
controlled Hadamard word when the block has a following mixer. -/
def forrelationNumberedLocalStep (n k : ℕ) (b : Fin (k + 1)) :
    List (AdjointStep (ForrelationNumberedWorkspace n k)) :=
  [.gate (forrelationBlockSwap n k b), .forward, .gate (forrelationBlockSwap n k b)] ++
    if b.val < k then forrelationAddressHadamardWord n k true else []

/-- The numbered interferometer with all address transforms expanded. -/
def forrelationNumberedLocalWord (n k : ℕ) :
    List (AdjointStep (ForrelationNumberedWorkspace n k)) :=
  [.gate (forrelationInterferenceGate n k)] ++
    (List.ofFn (forrelationNumberedLocalStep n k)).flatten ++
    [.gate (forrelationInterferenceGate n k)] ++ forrelationAddressHadamardWord n k false

private theorem forrelationNumberedLocalStep_evaluate (n k : ℕ) (b : Fin (k + 1))
    (oracle : Matrix (ForrelationNumberedWorkspace n k) (ForrelationNumberedWorkspace n k) ℂ) :
    evaluate oracle (forrelationNumberedLocalStep n k b) = evaluate oracle (forrelationNumberedStep n k b) := by
  have hmix : evaluate oracle (if b.val < k then forrelationAddressHadamardWord n k true else []) =
      TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (forrelationControlled (forrelationBlockMixer n k b)) := by
    by_cases hb : b.val < k
    · rw [ite_eq_left hb, forrelationAddressHadamardWord_evaluate, forrelationBlockMixer, ite_eq_left hb]
      rfl
    · rw [ite_eq_right hb, evaluate, forrelationBlockMixer, ite_eq_right hb,
        forrelationControlled_one, tensorGate_one]
  rw [forrelationNumberedLocalStep, evaluate_append, hmix]
  simp [forrelationNumberedStep, evaluate, instructionMatrix, mul_assoc]

/-- Expanding the address transforms preserves the actual numbered
interferometer matrix for every oracle. -/
theorem forrelationNumberedLocalWord_evaluate (n k : ℕ)
    (oracle : Matrix (ForrelationNumberedWorkspace n k) (ForrelationNumberedWorkspace n k) ℂ) :
    evaluate oracle (forrelationNumberedLocalWord n k) = evaluate oracle (forrelationNumberedWord n k) := by
  have h (bs : List (Fin (k + 1))) :
      evaluate oracle (bs.flatMap (forrelationNumberedLocalStep n k)) =
        evaluate oracle (bs.flatMap (forrelationNumberedStep n k)) := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, evaluate_append, evaluate_append,
        ih, forrelationNumberedLocalStep_evaluate]
  have hmid := h (List.ofFn (fun b : Fin (k + 1) => b))
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def] at hmid
  have hend : forrelationInterferenceGate n k * evaluate oracle (forrelationAddressHadamardWord n k false) =
      TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (TensorGate Hadamard ((forrelationHadamard n).map Complex.ofReal)) := by
    rw [forrelationAddressHadamardWord_evaluate]
    simp [forrelationInterferenceGate, tensorGate_mul]
  simp only [forrelationNumberedLocalWord, forrelationNumberedWord, evaluate_append, evaluate, instructionMatrix,
    mul_one, hmid, hend, mul_assoc]
  rfl

private theorem forrelationNumberedLocalStep_resources (n k : ℕ) (b : Fin (k + 1)) :
    WellFormedAdjointCircuit (forrelationNumberedLocalStep n k b) ∧
      adjointQueryCount (forrelationNumberedLocalStep n k b) = 1 ∧
      adjointGateCount (forrelationNumberedLocalStep n k b) = 2 + (if b.val < k then n else 0) := by
  have h := forrelationAddressHadamardWord_resources n k true
  have hs := forrelationBlockSwap_unitary n k b
  by_cases hb : b.val < k <;>
    simp [forrelationNumberedLocalStep, hb, WellFormedAdjointCircuit.nil, hs,
      adjointQueryCount, adjointGateCount, h.1, h.2.1, h.2.2]
  omega

private theorem forrelationLocalSteps_resources (n k : ℕ) (bs : List (Fin (k + 1))) :
    WellFormedAdjointCircuit (bs.flatMap (forrelationNumberedLocalStep n k)) ∧
      adjointQueryCount (bs.flatMap (forrelationNumberedLocalStep n k)) = bs.length ∧
      adjointGateCount (bs.flatMap (forrelationNumberedLocalStep n k)) =
        (bs.map (fun b => 2 + if b.val < k then n else 0)).sum := by
  induction bs with
  | nil => simp [WellFormedAdjointCircuit.nil, adjointQueryCount, adjointGateCount]
  | cons b bs ih =>
    have h := forrelationNumberedLocalStep_resources n k b
    simp [List.flatMap_cons, adjointQueryCount_append, adjointGateCount_append, h.1, h.2.1, h.2.2,
      ih.1, ih.2.1, ih.2.2, Nat.add_comm]

/-- The base word makes one query per block. Its known-gate count is
two interference gates, two swaps per block, and one Hadamard step per
address wire for each of the k+1 address transforms. -/
theorem forrelationNumberedLocalWord_resources (n k : ℕ) :
    WellFormedAdjointCircuit (forrelationNumberedLocalWord n k) ∧
      adjointQueryCount (forrelationNumberedLocalWord n k) = k + 1 ∧
      adjointGateCount (forrelationNumberedLocalWord n k) = 2 + 2 * (k + 1) + (k + 1) * n := by
  have h := forrelationLocalSteps_resources n k (List.ofFn (fun b : Fin (k + 1) => b))
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def, List.length_ofFn, List.sum_ofFn] at h
  have hsum : (∑ b : Fin (k + 1), (2 + if b.val < k then n else 0)) = k * (2 + n) + 2 := by
    rw [Fin.sum_univ_castSucc]
    have hb (b : Fin k) : b.castSucc.val < k := b.isLt
    have hl : ¬ (Fin.last k).val < k := Nat.lt_irrefl k
    simp only [hb, ite_true, hl, ite_false, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have haddr := forrelationAddressHadamardWord_resources n k false
  have hgate : forrelationInterferenceGate n k ∈ Matrix.unitaryGroup (ForrelationNumberedWorkspace n k) ℂ :=
    tensorGate_unitary (one_mem _) (tensorGate_unitary hadamard_unitary (one_mem _))
  refine ⟨?_, ?_, ?_⟩
  · simp only [forrelationNumberedLocalWord, WellFormedAdjointCircuit.append_iff,
      WellFormedAdjointCircuit.gate_cons_iff, WellFormedAdjointCircuit.nil, h.1, haddr.1, hgate, and_true]
  · simp only [forrelationNumberedLocalWord, adjointQueryCount_append, adjointQueryCount,
      h.2.1, haddr.2.1, Nat.zero_add, Nat.add_zero]
  · simp only [forrelationNumberedLocalWord, adjointGateCount_append, adjointGateCount, h.2.2,
      haddr.2.2, hsum]
    ring

/-- The source-gap circuit retains the same promise accuracy and oracle
schedule with all address Walsh steps expanded. Block swaps and the
outer amplifier phases are still counted as fixed matrix gates. -/
theorem forrelation_numbered_local_source_gap (n k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    let R := eventInputColumn ((0 : Fin (k + 1)), (false, forrelationUniformAddress n))
    Fintype.card (Bool × ForrelationNumberedWorkspace n k) = 4 * (k + 1) * 2 ^ n ∧
    ∃ word : List (AdjointStep (Bool × ForrelationNumberedWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word = (2 * m + 1) + (2 * m) * (2 + 2 * (k + 1) + (k + 1) * n) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let probability := postselectionProbability
          (evaluate (parallelOracle (forrelationNumberedOracle n k o)) word)
          (averageFrame R) (averageFrame R) (Ket (0 : Fin 1))
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  have h := forrelationNumberedLocalWord_resources n k
  simpa only [h.2.2] using
    forrelation_numbered_source_gap_of_word n k hη hη₁ (forrelationNumberedLocalWord n k) h.1 h.2.1
      (fun o => forrelationNumberedLocalWord_evaluate n k (forrelationNumberedOracle n k o))

/-- The projector onto the accepting coordinate subspace is diagonal. -/
@[nolint unusedArguments]
theorem forrelationAcceptedProjector_diagonal {I : Type} [Fintype I] [DecidableEq I] (S : Finset I) :
    rangeProjector (eventAcceptedColumns S) = diagonal (fun x => if x ∈ S then (1 : ℂ) else 0) := by
  ext x y
  simp only [rangeProjector, Matrix.mul_apply, Matrix.conjTranspose_apply, eventAcceptedColumns, Matrix.of_apply]
  by_cases hxy : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq]
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, Finset.sum_eq_single (⟨x, hx⟩ : S)]
      · simp
      · intro z _ hz
        have he : x ≠ z.val := fun h => hz (Subtype.ext h.symm)
        simp [he]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hx]
      apply Finset.sum_eq_zero
      intro z _
      have he : x ≠ z.val := fun h => hx (h ▸ z.property)
      simp [he]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hx : x = z.val
    · have hy : y ≠ z.val := fun h => hxy (hx.trans h.symm)
      simp [hy]
    · simp [hx]

/-- The projector onto the input coordinate is diagonal. -/
@[nolint unusedArguments]
theorem forrelationInputProjector_diagonal {I : Type} [Fintype I] [DecidableEq I] (a : I) :
    rangeProjector (eventInputColumn a) = diagonal (fun x => if x = a then (1 : ℂ) else 0) := by
  ext x y
  simp only [rangeProjector, Matrix.mul_apply, Matrix.conjTranspose_apply, eventInputColumn, Matrix.of_apply,
    Fin.sum_univ_one, Matrix.diagonal_apply]
  by_cases hx : x = a <;> by_cases hy : y = a
  · subst x
    subst y
    simp
  · subst x
    simp [hy, Ne.symm hy]
  · subst y
    simp [hx]
  · simp [hx, hy]

/-- Phase rotation about a Boolean coordinate test is diagonal. -/
@[nolint unusedArguments]
theorem forrelationPhase_diagonal_indicator {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → Prop) [DecidablePred p] (z : ℂ) :
    phaseRotation (diagonal (fun x => if p x then (1 : ℂ) else 0)) z =
      diagonal (fun x => if p x then z else star z) := by
  ext x y
  by_cases h : x = y
  · subst y
    by_cases hx : p x <;> simp [phaseRotation, hx]
  · simp [phaseRotation, h]

/-- The accepting phase in the amplifier is a one-qubit rotation on the
interference qubit. Both address and block registers are spectators. -/
theorem forrelationAcceptingPhase_local (n k : ℕ) (z : ℂ) :
    phaseRotation (rangeProjector (eventAcceptedColumns (forrelationNumberedEvent n k))) z =
      TensorGate (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (TensorGate (diagonal fun b : Bool => if b = false then z else star z)
          (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)) := by
  rw [forrelationAcceptedProjector_diagonal, forrelationPhase_diagonal_indicator]
  have h (x : ForrelationNumberedWorkspace n k) : x ∈ forrelationNumberedEvent n k ↔ x.2.1 = false := by
    simp [forrelationNumberedEvent]
  simp only [h, TensorGate]
  rw [← Matrix.diagonal_one (n := Fin (2 ^ n)) (α := ℂ), Matrix.diagonal_kronecker_diagonal,
    ← Matrix.diagonal_one (n := Fin (k + 1)) (α := ℂ), Matrix.diagonal_kronecker_diagonal]
  simp only [one_mul, mul_one]

/-- The input phase in the amplifier is a diagonal basis-state test
for the initial block, interference value and encoded zero address. -/
theorem forrelationInputPhase_diagonal (n k : ℕ) (z : ℂ) :
    phaseRotation (rangeProjector
        (eventInputColumn ((0 : Fin (k + 1)), (false, forrelationUniformAddress n)))) z =
      diagonal (fun x : ForrelationNumberedWorkspace n k =>
        if x.1 = 0 ∧ x.2.1 = false ∧ ∀ i : Fin n, forrelationAddressEquiv n x.2.2 i = false
        then z else star z) := by
  rw [forrelationInputProjector_diagonal, forrelationPhase_diagonal_indicator]
  have he (x : ForrelationNumberedWorkspace n k) :
      x = ((0 : Fin (k + 1)), (false, forrelationUniformAddress n)) ↔
        x.1 = 0 ∧ x.2.1 = false ∧ ∀ i : Fin n, forrelationAddressEquiv n x.2.2 i = false := by
    rw [Prod.ext_iff, Prod.ext_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, h1, fun i => ?_⟩
      rw [h2, forrelationUniformAddress, Equiv.apply_symm_apply]
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0, h1, (forrelationAddressEquiv n).injective ?_⟩
      rw [forrelationUniformAddress, Equiv.apply_symm_apply]
      exact funext h2
  simp only [he]

end
end
end QuantumMachineLearning.Papers.MassiveData26
