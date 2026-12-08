import QuantumMachineLearning.QuantumBoltzmannTraining.ShadowConcentration

/-! Strict consumer for the Hoeffding form of Lemma 10a of
the research draft (two-sided Hoeffding, union bound over coordinates,
sample-size arithmetic, shadow parameter). Each `example` restates the literal type
independently of the source. -/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.QuantumBoltzmannTraining.ShadowConcentrationRegression

open MeasureTheory ProbabilityTheory Real
open scoped NNReal
open QuantumMachineLearning.QuantumBoltzmannTraining.ShadowConcentration

example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (h_indep : iIndepFun X μ) (a b : ℝ) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i ω, X i ω ∈ Set.Icc a b) (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|}
      ≤ 2 * exp (-ε ^ 2 / (2 * n * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0))) :=
  abs_sum_centered_tail h_indep hm hb n hε

example {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (X : ι → ℕ → Ω → ℝ) (h_indep : ∀ j, iIndepFun (X j) μ) (a b : ℝ)
    (hm : ∀ j i, Measurable (X j i)) (hb : ∀ j i ω, X j i ω ∈ Set.Icc a b) (n : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) :
    μ.real (⋃ j ∈ s, {ω | ε ≤ |∑ i ∈ Finset.range n, (X j i ω - μ[X j i])|})
      ≤ s.card * (2 * exp (-ε ^ 2 / (2 * n * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0)))) :=
  union_abs_sum_centered_tail s h_indep hm hb n hε

example (m N c t δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hc : 0 < c) (ht : 0 < t) (hδ : 0 < δ)
    (hNge : 2 * c * log (2 * m / δ) / t ^ 2 ≤ N) :
    m * (2 * exp (-(N * t) ^ 2 / (2 * N * c))) ≤ δ :=
  two_mul_card_exp_le hm hN hc ht hδ hNge

example {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (hs : s.Nonempty) (X : ι → ℕ → Ω → ℝ) (h_indep : ∀ j, iIndepFun (X j) μ)
    (a b : ℝ) (hab : a < b) (hm : ∀ j i, Measurable (X j i))
    (hb : ∀ j i ω, X j i ω ∈ Set.Icc a b) (N : ℕ) (hN : 0 < N) (t δ : ℝ) (ht : 0 < t)
    (hδ : 0 < δ) (hNge : 2 * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * log (2 * s.card / δ) / t ^ 2 ≤ N) :
    μ.real (⋃ j ∈ s, {ω | N * t ≤ |∑ i ∈ Finset.range N, (X j i ω - μ[X j i])|}) ≤ δ :=
  union_mean_dev_le s hs h_indep hab hm hb hN ht hδ hNge

example (k : ℕ) : (((‖(3 : ℝ) ^ k - (-(3 : ℝ) ^ k)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 9 ^ k :=
  shadow_param k

end QuantumMachineLearningTests.QuantumBoltzmannTraining.ShadowConcentrationRegression
