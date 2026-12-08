module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.LossContraction

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

/-- The finite labeled population, the iid records, the actual bounded loss
and the signed score class use the same jointly selected parameter. -/
example {X Θ : Type} [Fintype X] [DecidableEq X] [Nonempty Θ] {n : ℕ} (hn : 0 < n)
    (p : FinDist X) (score loss : Θ → X → ℝ) {M K : ℝ}
    (hs : ∀ θ x, |score θ x| ≤ M) (hl : ∀ θ x, loss θ x ∈ Set.Icc 0 1)
    (hc : ∀ x θ η, |loss θ x - loss η x| ≤ |score θ x - score η x|)
    (hK : ∀ s : Fin n → X, empiricalSignedComplexity (Set.range score) s ≤ K)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ θ, 2*K+u < p.expect (loss θ)-FinDist.avg (loss θ) s) ≤
      Real.exp (-2*(n:ℝ)*u^2) := finite_score_risk_tail hn p score loss hs hl hc hK u hu

#print axioms offsetWidth_contraction
#print axioms pairMean_swap
#print axioms mean_gap_le_twice_complexity
#print axioms gap_change
#print axioms finite_uniform_risk_tail
#print axioms empirical_loss_contraction
#print axioms finite_score_risk_tail

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
