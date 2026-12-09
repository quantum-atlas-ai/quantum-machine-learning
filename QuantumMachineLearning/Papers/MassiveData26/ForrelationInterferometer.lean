module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationQueryWord
public import Qatlib.Concepts.BlockEncoding.LCU
import Mathlib.Tactic.Ring

/-!

# The one-shot Forrelation interferometer as a unitary

The positive Born event is the zero outcome of the control qubit. Its
probability equals `(1 + forr) / 2` on a single basis input, so it can be
used as a signal in a coherent amplifier.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select select_unitary)
open Qatlib.Concepts.BlockEncoding.Postselection (stateVector stateVector_norm_sq)
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.MatProdVerify04.MainResults (hadamard_test_reflects)
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel)

noncomputable section
@[expose] public section

/-- The address whose Walsh character is constant. -/
def forrelationUniformAddress (n : ℕ) : Fin (2 ^ n) :=
  (forrelationAddressEquiv n).symm (fun _ => false)

/-- The Walsh transform prepares the uniform state from its constant column. -/
theorem forrelationHadamard_prepares_uniform (n : ℕ) :
    ApplyGate ((forrelationHadamard n).map Complex.ofReal) (Ket (forrelationUniformAddress n)) =
      Uniform (Fin (2 ^ n)) := by
  funext j
  rw [applyGate_eq_mulVec_ket]
  simp [forrelationHadamard, innerProductMatrix, forrelationUniformAddress, walshKernel, Uniform, one_div]

/-- The controlled evolution of a state initially prepared on the two branches. -/
@[nolint unusedArguments]
private theorem select_tensorState_entry {I : Type} [Fintype I] [DecidableEq I]
    (V : Bool → Matrix I I ℂ) (c : QState Bool) (ψ : QState I) (b : Bool) (j : I) :
    ApplyGate (select V) (TensorState c ψ) (b, j) = c b * ApplyGate (V b) ψ j := by
  simp only [ApplyGate, Matrix.mulVec, dotProduct, select, Matrix.of_apply,
    Fintype.sum_prod_type, tensorState_apply]
  rw [Finset.sum_eq_single b]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [ite_true]; ring
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- The control Hadamard computes the sum or difference at each address. -/
private theorem hadamard_control_entry {I : Type} [Fintype I] [DecidableEq I]
    (ψ : QState (Bool × I)) (b : Bool) (j : I) :
    ApplyGate (TensorGate Hadamard (1 : Matrix I I ℂ)) ψ (b, j) =
      (Real.sqrt 2 : ℂ)⁻¹ * (ψ (false, j) + if b then -ψ (true, j) else ψ (true, j)) := by
  cases b <;>
    simp [ApplyGate, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      tensorGate_apply, Hadamard, Matrix.one_apply, mul_ite, ite_mul] <;> ring

/-- The exact unitary that prepares a Walsh input and interferes the
identity branch with the alternating sign/Hadamard word. -/
def forrelationOneShotCircuit (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    Matrix (Bool × Fin (2 ^ n)) (Bool × Fin (2 ^ n)) ℂ :=
  let V := (List.ofFn (forrelationQueryFactor (forrelationHadamard n)
    (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j))))).prod
  TensorGate Hadamard (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) *
    select (fun b : Bool => if b then V else 1) *
    TensorGate Hadamard ((forrelationHadamard n).map Complex.ofReal)

/-- The preparation, controlled word and final control Hadamard are all unitary. -/
theorem forrelationOneShotCircuit_unitary (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    forrelationOneShotCircuit n k o ∈ Matrix.unitaryGroup (Bool × Fin (2 ^ n)) ℂ := by
  unfold forrelationOneShotCircuit
  refine mul_mem (mul_mem (tensorGate_unitary hadamard_unitary (one_mem _)) ?_)
    (tensorGate_unitary hadamard_unitary (real_orthogonal_complex_unitary _ (forrelationHadamard_orthogonal n)))
  apply select_unitary
  intro b
  cases b
  · exact one_mem _
  · exact forrelation_word_unitary _ (forrelationHadamard_orthogonal n) _

/-- The difference branch of the actual circuit is the difference of the
two address states divided by two. -/
private theorem forrelationOneShotCircuit_true_entry (n k : ℕ)
    (o : Fin ((k + 1) * 2 ^ n) → Bool) (j : Fin (2 ^ n)) :
    let V := (List.ofFn (forrelationQueryFactor (forrelationHadamard n)
      (fun (i : Fin (k + 1)) (x : Fin (2 ^ n)) => o (finProdFinEquiv (i, x))))).prod
    ApplyGate (forrelationOneShotCircuit n k o) (Ket (false, forrelationUniformAddress n)) (true, j) =
      ((Uniform (Fin (2 ^ n))) j - ApplyGate V (Uniform (Fin (2 ^ n))) j) / 2 := by
  dsimp only
  unfold forrelationOneShotCircuit
  rw [show Ket (false, forrelationUniformAddress n) = TensorState (Ket false) (Ket (forrelationUniformAddress n)) from by
    funext p
    obtain ⟨b, a⟩ := p
    by_cases hb : b = false <;> by_cases ha : a = forrelationUniformAddress n <;>
      simp [Qatlib.Foundations.PureStateMath.Ket, tensorState_apply, hb, ha]]
  simp only [applyGate_mul, applyGate_tensorGate, forrelationHadamard_prepares_uniform]
  rw [hadamard_control_entry, select_tensorState_entry, select_tensorState_entry]
  simp only [applyGate_eq_mulVec_ket, Hadamard, Matrix.of_apply, Bool.and_false, Bool.false_eq_true, ite_false,
    ite_true, applyGate_one]
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [inv_pow, sqrt2_sq]
  simp only [div_eq_mul_inv, ← hs]
  ring

/-- The actual Born event of the unitary is the one-shot high-sign law. -/
theorem forrelationOneShotCircuit_acceptance (n k : ℕ) (o : Fin ((k + 1) * 2 ^ n) → Bool) :
    MeasureProb (ApplyGate (forrelationOneShotCircuit n k o)
      (Ket (false, forrelationUniformAddress n)))
      (Finset.univ.filter (fun p : Bool × Fin (2 ^ n) => p.1 = false)) =
      (1 + forrelationOracleScore n (k + 1) o) / 2 := by
  let V := (List.ofFn (forrelationQueryFactor (forrelationHadamard n)
    (fun (i : Fin (k + 1)) (x : Fin (2 ^ n)) => o (finProdFinEquiv (i, x))))).prod
  let ψ := ApplyGate (forrelationOneShotCircuit n k o) (Ket (false, forrelationUniformAddress n))
  let plus := Finset.univ.filter (fun p : Bool × Fin (2 ^ n) => p.1 = false)
  let minus := Finset.univ.filter (fun p : Bool × Fin (2 ^ n) => p.1 ≠ false)
  have hsum : MeasureProb ψ plus + MeasureProb ψ minus = 1 := by
    unfold MeasureProb
    rw [← measureProb_univ (normalized_applyGate (forrelationOneShotCircuit_unitary n k o)
      (normalized_ket (false, forrelationUniformAddress n)))]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  let tail (j : Fin (2 ^ n)) :=
    ((Uniform (Fin (2 ^ n))) j - ApplyGate V (Uniform (Fin (2 ^ n))) j) / 2
  have hminus : MeasureProb ψ minus = ‖stateVector tail‖ ^ 2 := by
    rw [stateVector_norm_sq]
    have he : minus = ({true} : Finset Bool) ×ˢ (Finset.univ : Finset (Fin (2 ^ n))) := by
      ext p
      obtain ⟨b, j⟩ := p
      cases b <;> simp [minus]
    rw [he, MeasureProb, MeasureProb, Finset.sum_product, Finset.sum_singleton]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun a : ℂ => ‖a‖ ^ 2) (forrelationOneShotCircuit_true_entry n k o j)
  have hb :
      ‖stateVector tail‖ ^ 2 = (1 / 2) * (1 - forrelationOracleScore n (k + 1) o) := by
    have h := forrelation_word_hadamard_readout (by positivity : 0 < 2 ^ n) (forrelationHadamard n)
      (forrelationHadamard_orthogonal n)
      (fun (i : Fin (k + 1)) (j : Fin (2 ^ n)) => o (finProdFinEquiv (i, j)))
    dsimp only at h
    rw [hadamard_test_reflects] at h
    have he : stateVector tail = (2 : ℝ)⁻¹ •
        (stateVector (Uniform (Fin (2 ^ n))) - stateVector (ApplyGate V (Uniform (Fin (2 ^ n))))) := by
      ext j
      simp [stateVector, tail, Complex.real_smul, div_eq_mul_inv, mul_comm]
    exact (congrArg (fun w => ‖w‖ ^ 2) he).trans h
  change MeasureProb ψ plus = _
  rw [hminus, hb] at hsum
  linarith

end
end
end QuantumMachineLearning.Papers.MassiveData26
