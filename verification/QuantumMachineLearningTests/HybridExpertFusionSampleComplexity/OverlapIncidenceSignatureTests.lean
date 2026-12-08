module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapIncidenceSignature

/-! # Strict consumer for the statistical upper bound of a stratified incidence graph -/

open scoped Classical BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open IndependentCount FixedRouting

namespace QuantumMachineLearningTests.HybridExpertFusionSampleComplexity

example {X J G : Type} [Fintype X] [Fintype G] {n L : ℕ}
    (hn : 0 < n) (p : FinDist X) (route : X → J) (bucket : J → Option (Fin L))
    (K : G → Type) [∀ g, Fintype (K g)] [∀ g, Nonempty (K g)]
    (active : J → Finset G)
    (loss : (j : J) → ((g : active j) → K g.val) → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (q A : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (hA : 0 ≤ A)
    (mass ratio : G → ℝ) (level : G → ℕ)
    (hm : ∀ g, 0 ≤ mass g) (hlevel : ∀ g, level g < L)
    (hratio : ∀ g, q ^ (4 * (level g + 1)) ≤ ratio g)
    (hscope : ∀ j (i : Fin L), bucket j = some i → ∀ g ∈ active j, (i : ℕ) ≤ level g)
    (hrows : ∀ i : Fin L,
      p.expect (fun x => if bucket (route x) = some i then 1 else 0) =
        overlapBucketMass mass level i)
    (hblock : ∀ g, Real.log (Fintype.card (K g) : ℝ) / (n : ℝ) ≤
      A * (q ^ (4 * level g) * mass g))
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ h : (g : G) → K g,
      p.expect (fun x => if bucket (route x) = none then 1 else 0) + 2 * Real.sqrt A *
        ((∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q))) + u <
        p.expect (fun x => loss (route x) (fun g => h g.val) x) -
          (∑ i, loss (route (s i)) (fun g => h g.val) (s i)) / (n : ℝ)) ≤
      Real.exp (-2 * (n : ℝ) * u ^ 2) :=
  incidence_router_saturated_upper (Θ := (g : G) → K g) hn p route bucket K active loss hloss
    (fun h x => loss (route x) (fun g => h g.val) x) id
    (fun h x => hloss (route x) (fun g => h g.val) x)
    (fun _ _ _ _ => rfl) q A hq₀ hq₁ hA mass ratio level hm hlevel hratio hscope hrows hblock u hu

#print axioms incidence_router_saturated_upper

end QuantumMachineLearningTests.HybridExpertFusionSampleComplexity
