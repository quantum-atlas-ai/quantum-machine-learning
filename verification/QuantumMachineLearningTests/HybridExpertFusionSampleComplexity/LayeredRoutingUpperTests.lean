module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.LayeredRoutingUpper

/-! # Strict consumer for the layered statistical upper bound -/

open scoped Classical BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open IndependentCount FixedRouting

namespace QuantumMachineLearningTests.HybridExpertFusionSampleComplexity

example {X G Θ : Type} [Fintype X] [Fintype G] {n L : ℕ}
    (hn : 0 < n) (p : FinDist X) (stratum : X → Option (Fin L))
    {H : Option (Fin L) → Type} [∀ j, Fintype (H j)] [∀ j, Nonempty (H j)]
    (loss : (j : Option (Fin L)) → H j → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (globalLoss : Θ → X → ℝ) (signature : Θ → (∀ j, H j))
    (hfactor : ∀ θ x, globalLoss θ x = loss (stratum x) (signature θ (stratum x)) x)
    (q A : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (hA : 0 ≤ A)
    (mass ratio : G → ℝ) (level : G → ℕ)
    (hm : ∀ g, 0 ≤ mass g) (hlevel : ∀ g, level g < L)
    (hratio : ∀ g, q ^ (4 * (level g + 1)) ≤ ratio g)
    (hrows : ∀ i : Fin L, regionMass p stratum (some i) = overlapBucketMass mass level i)
    (hcap : ∀ i : Fin L, Real.log (Fintype.card (H (some i)) : ℝ) / (n : ℝ) ≤
      A * ∑ k ∈ Finset.range L, q ^ (4 * ((i : ℕ) + k)) *
        overlapBucketMass mass level ((i : ℕ) + k))
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ θ : Θ,
      p.expect (fun x => if stratum x = none then 1 else 0) + 2 * Real.sqrt A *
        ((∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q))) + u <
        p.expect (globalLoss θ) - (∑ i, globalLoss θ (s i)) / (n : ℝ)) ≤
      Real.exp (-2 * (n : ℝ) * u ^ 2) :=
  layered_router_upper_of_factor (H := H) hn p stratum loss hloss globalLoss signature hfactor
    q A hq₀ hq₁ hA mass ratio level hm hlevel hratio hrows hcap u hu

#print axioms layered_router_upper_of_factor

end QuantumMachineLearningTests.HybridExpertFusionSampleComplexity
