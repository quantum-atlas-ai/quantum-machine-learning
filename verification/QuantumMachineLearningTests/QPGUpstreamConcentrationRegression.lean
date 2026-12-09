import QuantumMachineLearning.QuantumParameterGeneration.UpstreamConcentration
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace Qatlib.Tests.QPGUpstreamConcentration

open scoped BigOperators
open Qatlib.QuantumParameterGeneration
open Qatlib.QuantumParameterGeneration.UpstreamConcentration
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

-- The center is the original law's actual expectation, with no supplied tail
-- certificate, free uniformity assumption, or alphabet-size prefactor.
example {M T : ℕ} (p : FinDist (Fin M)) (hT : 0 < T) (u : ℝ) (hu : 0 < u) :
    let X : (Fin T → Fin M) → ℝ :=
      fun ω => ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - p.prob i|
    let μ := ExplicitLaw.expLaw p.prob X
    (∑ ω ∈ Finset.univ.filter (fun ω => μ + u ≤ X ω),
      ExplicitLaw.lawProd p.prob ω) ≤ Real.exp (-u ^ 2 * (T : ℝ) / 2) ∧
    (∑ ω ∈ Finset.univ.filter (fun ω => u ≤ |X ω - μ|),
      ExplicitLaw.lawProd p.prob ω) ≤ 2 * Real.exp (-u ^ 2 * (T : ℝ) / 2) :=
  law_l1_tail p hT u hu

-- This is the original PMF-based record event, rather than an unrelated
-- product-space risk bound with the same informal name.
example {M T : ℕ} [NeZero M] (hT : 0 < T) (u : ℝ) (hu : 0 < u) :
    recordProb M T {ω | u ≤
      |(∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - 1 / (M : ℝ)|) -
        expRecord M T (fun f => ∑ i, |(countAt M T f i : ℝ) / (T : ℝ) -
          1 / (M : ℝ)|)|} ≤ 2 * Real.exp (-u ^ 2 * (T : ℝ) / 2) :=
  (uniform_l1_tail hT u hu).2

example {M T : ℕ} [NeZero M] [NeZero T] (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hmean : 4 * ((M - 1 : ℕ) : ℝ) / ε ^ 2 ≤ (T : ℝ))
    (htail : 8 * Real.log (1 / δ) / ε ^ 2 ≤ (T : ℝ)) :
    recordProb M T {ω | ε <
      ∑ i, |(countAt M T ω i : ℝ) / (T : ℝ) - 1 / (M : ℝ)|} ≤ δ :=
  uniform_l1_accuracy_budget ε δ hε hδ hmean htail

-- The definitional representation bridge remains total at zero samples;
-- no zero-sample concentration theorem is asserted.
example (ω : Fin 0 → Fin 1) :
    Qatlib.Concepts.MonteCarloMean.FinDistBounds.EmpiricalL1Concentration.histogram
      ω 0 = 0 := by
  rw [histogram_eq_count]
  simp

-- A singleton alphabet has exactly zero empirical error for every nonzero
-- sample count. This checks the original event and its normalization directly.
example {T : ℕ} [NeZero T] (ε : ℝ) (hε : 0 < ε) :
    recordProb 1 T {ω | ε <
      ∑ i, |(countAt 1 T ω i : ℝ) / (T : ℝ) - 1 / (1 : ℝ)|} = 0 := by
  classical
  have hc (ω : Fin T → Fin 1) (i : Fin 1) : countAt 1 T ω i = T := by
    have he : ∀ t : Fin T, ω t = i := fun _ => Subsingleton.elim _ _
    simp [countAt, he]
  have hs : {ω : Fin T → Fin 1 | ε <
      ∑ i, |(countAt 1 T ω i : ℝ) / (T : ℝ) - 1 / (1 : ℝ)|} = ∅ := by
    ext ω
    simp [hc, NeZero.ne T, not_lt.mpr hε.le]
  rw [hs]
  simp [recordProb]

end Qatlib.Tests.QPGUpstreamConcentration
