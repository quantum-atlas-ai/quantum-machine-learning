module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRoutingUpper

/-! # Strict consumers for the fixed-router statistical upper bound -/

open scoped Classical BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting

namespace QuantumMachineLearningTests.HybridExpertFusionSampleComplexity

example {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    {H : J → Type} [∀ j, Fintype (H j)] [∀ j, Nonempty (H j)]
    {n : ℕ} (hn : 0 < n) (p : FinDist X)
    (route : X → J) (loss : (j : J) → H j → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ h : (∀ j, H j),
      (∑ j, min (p.expect (fun x => if route x = j then 1 else 0))
        (2 * Real.sqrt ((p.expect (fun x => if route x = j then 1 else 0)) *
          Real.log (Fintype.card (H j) : ℝ) / (n : ℝ)))) + u <
        p.expect (fun x => loss (route x) (h (route x)) x) -
          (∑ i, loss (route (s i)) (h (route (s i))) (s i)) / (n : ℝ)) ≤
      Real.exp (-2 * (n : ℝ) * u ^ 2) :=
  fixed_router_saturated_upper hn p route loss hloss u hu

example (n M : ℕ) : saturatedCapacity n 0 M = 0 := by
  simp [saturatedCapacity]

example (n : ℕ) (mass : ℝ) (hmass : 0 ≤ mass) : saturatedCapacity n mass 1 = 0 := by
  simp [saturatedCapacity, min_eq_right hmass]

example {X J B : Type} [Fintype X] [Fintype J] [DecidableEq J]
    {Θ : B → Type} [∀ b, Fintype (Θ b)] [∀ b, Nonempty (Θ b)]
    {n : ℕ} (hn : 0 < n) (p : FinDist X) (stratum : X → J)
    (available : J → Finset B)
    (loss : (j : J) → ((b : available j) → Θ b.val) → X → ℝ)
    (hloss : ∀ j h x, 0 ≤ loss j h x ∧ loss j h x ≤ 1)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ θ : (b : B) → Θ b,
      (∑ j, saturatedCapacity n (regionMass p stratum j)
        (Fintype.card ((b : available j) → Θ b.val))) + u <
        riskGap p (fun x => loss (stratum x) (fun b => θ b.val) x) s) ≤
      Real.exp (-2 * (n : ℝ) * u ^ 2) :=
  fixed_router_saturated_upper_of_factor (H := fun j => (b : available j) → Θ b.val)
    (Θ := (b : B) → Θ b) hn p stratum loss hloss
    (fun θ x => loss (stratum x) (fun b => θ b.val) x)
    (fun θ _ b => θ b.val) (fun _ _ => rfl) u hu

#print axioms fixed_router_saturated_upper
#print axioms fixed_router_saturated_upper_of_factor

end QuantumMachineLearningTests.HybridExpertFusionSampleComplexity
