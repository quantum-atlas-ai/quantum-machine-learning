module

public import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalSampleBound
public import Qatlib.Papers.SymmetryAdv10.MainResults.NormInequality
import Qatlib.Foundations.OperatorErrors.OperatorError
import Mathlib.Tactic.Linarith

/-!
# The constant-output process lower bound

Corollary 2 of arXiv:2112.00778v1 reduces approximate process learning
to estimating Pauli expectations. A process that discards its input
and emits a hard state gives the same output Born probabilities on
every input. Averaging the learned predictions over the input law
transfers trace-norm accuracy to each Pauli prediction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord word_unitary)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.SymmetryAdv10.MainResults.NormInequality (abs_trace_mul_le_opNorm_traceNorm)
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_unitary_le_one)
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- The replacer process sends each trace-one input to the same state. -/
def constantOutputProcess {I O : Type*} [Fintype I] (ρ : Matrix O O ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ where
  toFun A := A.trace • ρ
  map_add' A B := by rw [trace_add, add_smul]
  map_smul' c A := by rw [trace_smul, smul_eq_mul, smul_smul, RingHom.id_apply]

theorem constantOutputProcess_apply_state {I O : Type*} [Fintype I]
    (ρ : Matrix O O ℂ) (A : Matrix I I ℂ) (hA : A.trace = 1) :
    constantOutputProcess ρ A = ρ := by simp [constantOutputProcess, hA]

theorem constantOutputProcess_tracePreserving {I O : Type*} [Fintype I] [Fintype O]
    (ρ : Matrix O O ℂ) (hρ : ρ.trace = 1) (A : Matrix I I ℂ) :
    (constantOutputProcess ρ A).trace = A.trace := by
  change (A.trace • ρ).trace = A.trace
  rw [trace_smul, smul_eq_mul, hρ, mul_one]

/-- The average absolute Pauli prediction obtained from an approximate process model. -/
def averageProcessPauliPrediction {X : Type*} [Fintype X] {n : ℕ}
    (input : FinDist X) (model : X → Matrix (Reg n) (Reg n) ℂ) (a : NonidentityPauli n) : ℝ :=
  ∑ x, input.prob x * (trace (pauliWord a.val * model x)).re

/-- The mean trace error on a constant-output channel bounds the observable
prediction error of the averaged learned output, as in (F5). -/
theorem averageProcessPauliPrediction_error_le {X : Type*} [Fintype X] {n : ℕ}
    (input : FinDist X) (model : X → Matrix (Reg n) (Reg n) ℂ)
    (ρ : Matrix (Reg n) (Reg n) ℂ) (a : NonidentityPauli n) :
    |averageProcessPauliPrediction input model a - (trace (pauliWord a.val * ρ)).re| ≤
      ∑ x, input.prob x * (model x - ρ).traceNorm := by
  let W := pauliWord a.val
  have hp (x : X) : |(trace (W * model x)).re - (trace (W * ρ)).re| ≤
      (model x - ρ).traceNorm := by
    rw [← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
    exact (Complex.abs_re_le_norm _).trans ((abs_trace_mul_le_opNorm_traceNorm W _).trans
      (mul_le_of_le_one_left (Matrix.traceNorm_nonneg _) (l2_norm_unitary_le_one (word_unitary _))))
  have hsum : averageProcessPauliPrediction input model a - (trace (W * ρ)).re =
      ∑ x, input.prob x * ((trace (W * model x)).re - (trace (W * ρ)).re) := by
    simp only [averageProcessPauliPrediction, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      input.sum_one, one_mul, W]
  change |averageProcessPauliPrediction input model a - (trace (W * ρ)).re| ≤ _
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_of_nonneg (input.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hp x) (input.nonneg x)

/-- Trace-norm error at most one quarter on the hard constant processes suffices for the lower bound. -/
theorem constant_hard_process_learning_sample_bound_quarter {X O : Type*} [Fintype X] [Fintype O] {n t : ℕ}
    (hn : 0 < n) (input : FinDist X) (policy : ConventionalPauliPolicy n t O)
    (model : (Fin t → O) → X → Matrix (Reg n) (Reg n) ℂ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      IsPauliLearningHardState ρ →
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 < ∑ x, input.prob x * (model leaf x - ρ).traceNorm)) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) := by
  apply conventional_pauli_hard_states_estimation_bound_quarter hn policy
    (fun a leaf => |averageProcessPauliPrediction input (model leaf) a|) δ
  intro ρ hρ htr hhard a
  calc
    _ ≤ acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 < ∑ x, input.prob x * (model leaf x - ρ).traceNorm)) := by
      apply acceptanceProb_mono
      intro leaf hleaf
      apply decide_eq_true
      exact (of_decide_eq_true hleaf : (1 : ℝ) / 4 <
        abs (abs (averageProcessPauliPrediction input (model leaf) a) -
          abs (trace (pauliWord a.val * ρ)).re)).trans_le
            ((abs_abs_sub_abs_le_abs_sub _ _).trans
              (averageProcessPauliPrediction_error_le input (model leaf) ρ a))
    _ ≤ _ := herror ρ hρ htr hhard

/-- The process lower bound only needs accuracy for the constant processes
emitting one of the hard Pauli-learning states. -/
theorem constant_hard_process_learning_sample_bound {X O : Type*} [Fintype X] [Fintype O] {n t : ℕ}
    (hn : 0 < n) (input : FinDist X) (policy : ConventionalPauliPolicy n t O)
    (model : (Fin t → O) → X → Matrix (Reg n) (Reg n) ℂ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      IsPauliLearningHardState ρ →
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 ≤ ∑ x, input.prob x * (model leaf x - ρ).traceNorm)) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) :=
  constant_hard_process_learning_sample_bound_quarter hn input policy model δ
    (fun ρ hρ htr hhard =>
      (acceptanceProb_mono _ _ _ fun _ h => decide_eq_true (of_decide_eq_true h).le).trans
        (herror ρ hρ htr hhard))

/-- Under the conventional copy policy, learning an input-indexed approximate
model of every constant-output process already forces the exponential
sample bound of Corollary 2. -/
theorem constant_process_learning_sample_bound {X O : Type*} [Fintype X] [Fintype O] {n t : ℕ}
    (hn : 0 < n) (input : FinDist X) (policy : ConventionalPauliPolicy n t O)
    (model : (Fin t → O) → X → Matrix (Reg n) (Reg n) ℂ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 ≤ ∑ x, input.prob x * (model leaf x - ρ).traceNorm)) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) :=
  constant_hard_process_learning_sample_bound hn input policy model δ
    (fun ρ hρ htr _ => herror ρ hρ htr)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
