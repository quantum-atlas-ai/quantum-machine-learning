module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessMaximallyMixed
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessParityFanIn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The diagonal parity step for the signed hard processes

Bias a single pair in its computational basis. A fan-in of CNOTs updates
the replacement pivot while the environment retains the original label,
so the surviving diagonal probability depends on the replacement parity.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)

noncomputable section
@[expose] public section

/-- An entangled pair with the designated probability on its equal Boolean labels. -/
def weightedProcessPair (q : Bool → ℝ) (p : Bool × Bool) : ℂ :=
  if p.1 = p.2 then ((Real.sqrt (q p.1) : ℝ) : ℂ) else 0

/-- A normalized binary law gives a normalized two-qubit seed. -/
theorem weightedProcessPair_normalized (q : Bool → ℝ)
    (hq : ∀ b, 0 ≤ q b) (hsum : q false + q true = 1) :
    ∑ p, ‖weightedProcessPair q p‖ ^ 2 = 1 := by
  simpa [Fintype.sum_prod_type, Fintype.sum_bool, weightedProcessPair, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hq false),
    Real.sq_sqrt (hq true)] using ((add_comm (q true) (q false)).trans hsum)

/-- The product of equal-label seeds has distinct environment records before parity fan-in. -/
theorem weightedPairProduct_matched {n : ℕ} (q : Fin n → Bool → ℝ) :
    pairAncillaAmplitude (fun i => weightedProcessPair (q i)) =
      matchedProcessAmplitude (Function.Embedding.refl (Reg n))
        (fun x => ∏ i, ((Real.sqrt (q i (x i)) : ℝ) : ℂ)) := by
  funext p
  obtain ⟨x, y⟩ := p
  change (∏ i : Fin n, if x i = y i then ((Real.sqrt (q i (x i)) : ℝ) : ℂ) else 0) =
    if y = x then (∏ i, ((Real.sqrt (q i (x i)) : ℝ) : ℂ)) else 0
  by_cases h : y = x
  · subst y
    simp
  · have hxy : ∃ i, x i ≠ y i := by
      by_contra! hall
      exact h (funext fun i => (hall i).symm)
    obtain ⟨i, hi⟩ := hxy
    rw [ite_eq_right h, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ite_eq_right hi, mul_zero]

/-- Use the original support labels as controls in the auxiliary replacement bank. -/
def replacementControlWires {n : ℕ} (pivot : Fin n) (controls : List {j : Fin n // j ≠ pivot}) :
    List {u : ProcessWire n // u ≠ ((1 : Fin 3), pivot)} :=
  controls.map fun j => ⟨(1, j.val), fun h => j.property (congrArg Prod.snd h)⟩

/-- Fan-in acts within the replacement ancilla, leaving the system and environment labels fixed. -/
theorem replacementParity_split {n : ℕ} (pivot : Fin n) (controls : List {j : Fin n // j ≠ pivot})
    (x : ProcessWire n → Bool) :
    processRegisterSplit n
      (parityFanInPermutation (1, pivot) (replacementControlWires pivot controls) x) =
      ((processRegisterSplit n x).1,
        parityFanInPermutation pivot controls (processRegisterSplit n x).2.1,
        (processRegisterSplit n x).2.2) := by
  have hp :
      parityFanInValue x (replacementControlWires pivot controls) =
        parityFanInValue (processRegisterSplit n x).2.1 controls := by
    induction controls with
    | nil => rfl
    | cons j rest ih =>
      change (x (1, j.val) ^^ parityFanInValue x (replacementControlWires pivot rest)) =
        ((processRegisterSplit n x).2.1 j.val ^^
          parityFanInValue (processRegisterSplit n x).2.1 rest)
      rw [ih]
      rfl
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
  · have hj : ((0 : Fin 3), j) ≠ (1, pivot) :=
      fun he => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst he)
    exact Function.update_of_ne hj (x (1, pivot) ^^ parityFanInValue x (replacementControlWires pivot controls)) x
  · change Function.update x (1, pivot)
      (x (1, pivot) ^^ parityFanInValue x (replacementControlWires pivot controls)) (1, j) =
      Function.update (processRegisterSplit n x).2.1 pivot
        ((processRegisterSplit n x).2.1 pivot ^^
          parityFanInValue (processRegisterSplit n x).2.1 controls) j
    rw [hp]
    by_cases hj : j = pivot
    · subst j
      simp only [Function.update_self]
      rfl
    · rw [Function.update_of_ne (fun h => hj (congrArg Prod.snd h)), Function.update_of_ne hj]
      rfl
  · have hj : ((2 : Fin 3), j) ≠ (1, pivot) :=
      fun he => (by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst he)
    exact Function.update_of_ne hj (x (1, pivot) ^^ parityFanInValue x (replacementControlWires pivot controls)) x

/-- Appending the actual replacement fan-in transforms prepared ancilla amplitudes by the
parity permutation, uniformly over every possible input to the system register. -/
theorem preparesProcessAncillas_replacementParity {n : ℕ}
    {W : List (TwoQubitProcessGate (ProcessWire n))} {ψ : Reg n × Reg n → ℂ}
    (h : PreparesProcessAncillas W ψ)
    (pivot : Fin n) (controls : List {j : Fin n // j ≠ pivot}) :
    PreparesProcessAncillas
      (W ++ parityFanInWord (1, pivot) (replacementControlWires pivot controls))
      (fun p => ψ (parityFanInPermutation pivot controls p.1, p.2)) := by
  intro k
  rw [twoQubitProcessWord_append, ← Matrix.mulVec_mulVec, h k]
  funext x
  rw [parityFanInWord_mulVec]
  simp only [processTensorAmplitude, replacementParity_split]

/-- After the replacement permutation the environment label is the pre-fan-in label. -/
theorem parityWeightedProduct_matched {n : ℕ} (pivot : Fin n)
    (controls : List {j : Fin n // j ≠ pivot}) (q : Fin n → Bool → ℝ) :
    (fun p : Reg n × Reg n => pairAncillaAmplitude (fun i => weightedProcessPair (q i))
      (parityFanInPermutation pivot controls p.1, p.2)) =
      matchedProcessAmplitude (parityFanInPermutation pivot controls).toEmbedding
        (fun x => ∏ i, ((Real.sqrt (q i (parityFanInPermutation pivot controls x i)) : ℝ) : ℂ)) := by
  rw [weightedPairProduct_matched]
  rfl

/-- The bias of the pivot pair, with the other pairs balanced. -/
def paritySeedProbability {n : ℕ} (pivot : Fin n) (s : ℝ) (i : Fin n) (b : Bool) : ℝ :=
  (1 / 2) * (if i = pivot then 1 + s * (if b then -1 else 1) else 1)

/-- A tilt in the physical interval gives normalized nonnegative seed probabilities. -/
theorem paritySeedProbability_valid {n : ℕ} (pivot : Fin n) {s : ℝ}
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (i : Fin n) :
    (∀ b, 0 ≤ paritySeedProbability pivot s i b) ∧
      paritySeedProbability pivot s i false + paritySeedProbability pivot s i true = 1 := by
  rcases hs with ⟨hlo, hhi⟩
  constructor
  · intro b
    by_cases hi : i = pivot <;> cases b <;> simp [paritySeedProbability, hi] <;> linarith
  · by_cases hi : i = pivot <;> simp [paritySeedProbability, hi] <;> ring

/-- The joint state resulting from the physical paired seeds and replacement fan-in. -/
def parityPreparedState {n : ℕ} (pivot : Fin n) (controls : List {j : Fin n // j ≠ pivot})
    (s : ℝ) (p : Reg n × Reg n) : ℂ :=
  pairAncillaAmplitude (fun i => weightedProcessPair (paritySeedProbability pivot s i))
    (parityFanInPermutation pivot controls p.1, p.2)

/-- The observable sign is the parity of the replacement pivot and the listed controls. -/
def replacementParitySign {n : ℕ} (pivot : Fin n) (controls : List {j : Fin n // j ≠ pivot})
    (x : Reg n) : ℂ :=
  if x pivot ^^ parityFanInValue x controls then -1 else 1

/-- The physical parity circuit leaves a diagonal signed-parity perturbation after discarding
the environment. -/
theorem parityPreparedState_marginal {n : ℕ} (pivot : Fin n)
    (controls : List {j : Fin n // j ≠ pivot}) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (outerProduct (parityPreparedState pivot controls s)).traceRight =
      Matrix.diagonal (fun x => ((2 : ℂ) ^ n)⁻¹ * (1 + (s : ℂ) * replacementParitySign pivot controls x)) := by
  unfold parityPreparedState
  rw [parityWeightedProduct_matched, matchedProcessAmplitude_marginal]
  congr 1
  funext x
  let y := parityFanInPermutation pivot controls x
  change (∏ i, ((Real.sqrt (paritySeedProbability pivot s i (y i)) : ℝ) : ℂ)) *
    (starRingEnd ℂ) (∏ i, ((Real.sqrt (paritySeedProbability pivot s i (y i)) : ℝ) : ℂ)) = _
  rw [map_prod]
  simp only [Complex.conj_ofReal]
  rw [← Finset.prod_mul_distrib]
  have hsq (i : Fin n) :
      ((Real.sqrt (paritySeedProbability pivot s i (y i)) : ℝ) : ℂ) *
        ((Real.sqrt (paritySeedProbability pivot s i (y i)) : ℝ) : ℂ) =
        (paritySeedProbability pivot s i (y i) : ℂ) := by
    rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt ((paritySeedProbability_valid pivot hs i).1 (y i))]
  simp_rw [hsq]
  simp only [paritySeedProbability, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, apply_ite Complex.ofReal, Complex.ofReal_add, Complex.ofReal_neg]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow]
  congr 1
  have hy : y pivot = (x pivot ^^ parityFanInValue x controls) := Function.update_self _ _ _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ pivot)]
  have hrest : (∏ i ∈ (Finset.univ : Finset (Fin n)).erase pivot,
      if i = pivot then 1 + (s : ℂ) * (if y i then -1 else 1) else 1) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact ite_eq_right (Finset.mem_erase.mp hi).1
  rw [hrest, one_mul, ite_eq_left rfl, hy]
  rfl

/-- Starting from two zero-initialized ancillary registers, the tilted pairs and CNOTs
prepare the joint state whose retained marginal is the diagonal signed-parity perturbation. -/
theorem exists_parityPreparation {n : ℕ} (pivot : Fin n)
    (controls : List {j : Fin n // j ≠ pivot}) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ W : List (TwoQubitProcessGate (ProcessWire n)), W.length = n + controls.length ∧
      PreparesProcessAncillas W (parityPreparedState pivot controls s) := by
  obtain ⟨W, hlen, hW⟩ := exists_processPairPreparation
    (fun i => weightedProcessPair (paritySeedProbability pivot s i)) (fun i =>
      weightedProcessPair_normalized _ (paritySeedProbability_valid pivot hs i).1
        (paritySeedProbability_valid pivot hs i).2)
  refine ⟨W ++ parityFanInWord (1, pivot) (replacementControlWires pivot controls), ?_, ?_⟩
  · simp [hlen, replacementControlWires]
  · exact preparesProcessAncillas_replacementParity hW pivot controls

/-- A complete zero-ancilla circuit for every diagonal parity alternative. -/
theorem exists_diagonalParityProcessCircuit {n : ℕ} (pivot : Fin n)
    (controls : List {j : Fin n // j ≠ pivot}) {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ W : List (TwoQubitProcessGate (ProcessWire n)), W.length = n + controls.length + n ∧
      ∀ A : Matrix (Reg n) (Reg n) ℂ, evaluateProcessCircuit W A =
        constantOutputProcess (Matrix.diagonal (fun x => ((2 : ℂ) ^ n)⁻¹ *
          (1 + (s : ℂ) * replacementParitySign pivot controls x))) A := by
  obtain ⟨W, hlen, hW⟩ := exists_parityPreparation pivot controls hs
  refine ⟨W ++ inputSwapWord n, by simp [hlen], fun A => ?_⟩
  rw [evaluateProcessCircuit_replacer hW, parityPreparedState_marginal pivot controls hs]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
