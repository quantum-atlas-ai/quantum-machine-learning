module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurablePauliSampleBound
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessPauliAlternatives

/-!

# Constant-process copy lower bound with measurable readout

The finite input distribution weights the trace errors in the learned output.
The adaptive single-copy measurement record lies in an arbitrary measurable
outcome space and may have a non-atomic law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open MeasureTheory Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Foundations.PureStateMath (Reg)
open QuantumMachineLearning.Papers.InformationBounds21
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-- A learner satisfying the average trace-norm guarantee on the
constant-output hard processes needs exponentially many single-copy calls,
including when its observations have arbitrary measurable outcome space. -/
theorem measurable_constant_hard_process_learning_sample_bound
    {X Ω : Type} [Fintype X] [MeasurableSpace Ω] {n depth : ℕ} (hn : 0 < n)
    (input : FinDist X) (P : MeasurablePauliPolicy n Ω)
    (model : Transcript Ω depth → X → Matrix (Reg n) (Reg n) ℂ)
    (hmeas : ∀ x i j, Measurable (fun p => model p x i j)) (δ : ℝ)
    (herror : ∀ (σ : Matrix (Reg n) (Reg n) ℂ) (hpos : σ.PosSemidef)
      (htrace : σ.trace = 1), IsPauliLearningHardState σ →
      ((P.onState σ hpos htrace).law depth).real
        {p | (1 : ℝ) / 4 < ∑ x, input.prob x * (model p x - σ).traceNorm} ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
  classical
  let estimate (a : NonidentityPauli n) (p : Transcript Ω depth) :=
    averageProcessPauliPrediction input (model p) a
  have hestimate (a : NonidentityPauli n) : Measurable (estimate a) := by
    unfold estimate averageProcessPauliPrediction
    apply Finset.measurable_fun_sum
    intro x _
    apply Measurable.const_mul
    apply Complex.continuous_re.measurable.comp
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => (hmeas x j i).const_mul _
  apply measurable_pauli_hard_states_sample_bound_quarter hn P estimate hestimate δ
  intro σ hpos htrace hhard a
  let _ := adaptiveProcess_law_isProbabilityMeasure (P.onState σ hpos htrace) depth
  refine (measureReal_mono ?_).trans (herror σ hpos htrace hhard)
  intro p hp
  exact lt_of_lt_of_le hp (averageProcessPauliPrediction_error_le input (model p) σ a)

/-- The same lower bound applies to the actual hard output circuits with
two zero ancillary registers and at most four two-qubit gates per qubit. -/
theorem measurable_physicalProcess_sample_bound
    {X Ω : Type} [Fintype X] [MeasurableSpace Ω] {n depth : ℕ} (hn : 0 < n)
    (input : FinDist X) (states : X → Matrix (Reg n) (Reg n) ℂ)
    (hstates : ∀ x, (states x).trace = 1) (P : MeasurablePauliPolicy n Ω)
    (model : Transcript Ω depth → X → Matrix (Reg n) (Reg n) ℂ)
    (hmeas : ∀ x i j, Measurable (fun p => model p x i j)) (δ : ℝ)
    (herror : ∀ (W : List (TwoQubitProcessGate (ProcessWire n))) (σ : Matrix (Reg n) (Reg n) ℂ)
        (hpos : σ.PosSemidef) (htrace : σ.trace = 1),
      W.length ≤ 4 * n → (∀ A, evaluateProcessCircuit W A = constantOutputProcess σ A) →
      ((P.onState σ hpos htrace).law depth).real
        {p | (1 : ℝ) / 4 <
          ∑ x, input.prob x * (model p x - evaluateProcessCircuit W (states x)).traceNorm} ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
  apply measurable_constant_hard_process_learning_sample_bound hn input P model hmeas δ
  intro σ hpos htrace hhard
  obtain ⟨W, hlen, hW⟩ := exists_hardPauliProcessCircuit hhard
  have hout (x : X) : evaluateProcessCircuit W (states x) = σ :=
    (hW _).trans (constantOutputProcess_apply_state σ (states x) (hstates x))
  simpa only [hout] using herror W σ hpos htrace hlen hW

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
