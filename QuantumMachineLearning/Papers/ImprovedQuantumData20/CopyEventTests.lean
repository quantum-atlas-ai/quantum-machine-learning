module

public import QuantumMachineLearning.Papers.ImprovedQuantumData20.HypothesisComparison
public import QuantumMachineLearning.Papers.InformationBounds21.MagnitudeEstimation
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.ProductMeasures

/-!
# Empirical tests on a single shared copy block

Sections 4.1 and 5.1 of arXiv:2011.10908v1 use tests on the outcomes
of a tensor POVM. A classical acceptance event is represented here by
summing the corresponding tensor effects. Its weight on the actual
mixed tensor state obeys the empirical-mean deviation estimate.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.ImprovedQuantumData20

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.MixedFidelity.FidelityMetric (copyPOVM copyPOVM_measure)
open QuantumMachineLearning.Papers.InformationBounds21 (empiricalScore empiricalScore_tail)

noncomputable section
@[expose] public section

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

/-- Treat the Born probability distribution as a real-valued finite law. -/
def hypothesisFiniteLaw (p : ProbDistribution X) : FinDist X where
  prob x := (p x : ℝ)
  nonneg _ := Prob.zero_le_coe
  sum_one := p.normalized

/-- The sum of tensor effects for an event in a record of n copies. -/
def copyEventEffect (Λ : POVM X I) (n : ℕ)
    (event : (Fin n → X) → Prop) [DecidablePred event] : HermitianMat (Fin n → I) ℂ :=
  ∑ r ∈ Finset.univ.filter event, (copyPOVM Λ n).mats r

/-- Every record event defines a binary POVM effect on the same physical copy block. -/
theorem copyEventEffect_valid (Λ : POVM X I) (n : ℕ)
    (event : (Fin n → X) → Prop) [DecidablePred event] :
    0 ≤ copyEventEffect Λ n event ∧ copyEventEffect Λ n event ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun r _ => (copyPOVM Λ n).nonneg r
  · rw [← (copyPOVM Λ n).normalized]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset event Finset.univ)
      (fun r _ _ => (copyPOVM Λ n).nonneg r)

/-- Inclusion of record events implies the Loewner comparison of their effects. -/
theorem copyEventEffect_mono (Λ : POVM X I) (n : ℕ)
    (a b : (Fin n → X) → Prop) [DecidablePred a] [DecidablePred b]
    (hab : ∀ r, a r → b r) : copyEventEffect Λ n a ≤ copyEventEffect Λ n b :=
  Finset.sum_le_sum_of_subset_of_nonneg (by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1, hab r hr.2⟩)
    (fun r _ _ => (copyPOVM Λ n).nonneg r)

/-- Complementary record events give complementary effects. -/
theorem copyEventEffect_complement (Λ : POVM X I) (n : ℕ)
    (event : (Fin n → X) → Prop) [DecidablePred event] :
    copyEventEffect Λ n (fun r => ¬ event r) = 1 - copyEventEffect Λ n event := by
  apply eq_sub_iff_add_eq.mpr
  unfold copyEventEffect
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  exact (copyPOVM Λ n).normalized

/-- Regrouping the tensor effects gives exactly the event probability under
independent outcomes of the actual Born law. -/
theorem copyEventEffect_born (Λ : POVM X I) (ρ : MState I) (n : ℕ)
    (event : (Fin n → X) → Prop) [DecidablePred event] :
    hypothesisBorn (ρ.npow n) (copyEventEffect Λ n event) =
      (hypothesisFiniteLaw (Λ.measure ρ)).probEvent event := by
  rw [copyEventEffect, hypothesisBorn_finset_sum]
  change _ = ∑ r ∈ Finset.univ.filter event, ∏ i : Fin n, ((Λ.measure ρ) (r i) : ℝ)
  apply Finset.sum_congr rfl
  intro r _
  change ((copyPOVM Λ n).measure (ρ.npow n) r : ℝ) = _
  exact congrArg (fun q : ProbDistribution (Fin n → X) => (q r : ℝ)) (copyPOVM_measure Λ ρ n)

/-- The effect for a large empirical deviation has exponentially small Born
weight on the actual tensor power of an arbitrary mixed state. -/
theorem copyEventEffect_deviation_tail [DecidableEq X] (Λ : POVM X I) (ρ : MState I)
    {n : ℕ} (hn : 0 < n) (score : X → ℝ) (hscore : ∀ x, score x ∈ Set.Icc (-1 : ℝ) 1)
    {u : ℝ} (hu : 0 < u) :
    hypothesisBorn (ρ.npow n) (copyEventEffect Λ n
      (fun r => u ≤ |empiricalScore score r - (hypothesisFiniteLaw (Λ.measure ρ)).expect score|))
      ≤ 2 * Real.exp (-(n : ℝ) * u ^ 2 / 2) := by
  rw [copyEventEffect_born]
  exact empiricalScore_tail _ score hn hscore hu

end
end
end QuantumMachineLearning.Papers.ImprovedQuantumData20
