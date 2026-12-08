module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRoutingUpper

/-!
# Selecting a router and all expert parameters on the same sample

A finite predeclared router family preserves each router's own regional masses
and saturation profile at the price of one finite union bound.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting

variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
variable {H : J → Type} [∀ j, Fintype (H j)] [∀ j, Nonempty (H j)]

/-- All finitely many routers retain their own regional capacities in a single high-probability bound. -/
public theorem finite_router_family_saturated_upper {n k : ℕ} (hn : 0 < n) (p : FinDist X)
    (route : Fin k → X → J) (loss : (j : J) → H j → X → ℝ)
    (hbounded : ∀ j a x, 0 ≤ loss j a x ∧ loss j a x ≤ 1)
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ r : Fin k, ∃ h : (∀ j, H j),
      (∑ j, saturatedCapacity n (regionMass p (route r) j) (Fintype.card (H j))) + u <
        riskGap p (routedLoss (route r) loss h) s) ≤
      (k : ℝ) * Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  let E (r : Fin k) (s : Fin n → X) : Prop := ∃ h : (∀ j, H j),
    (∑ j, saturatedCapacity n (regionMass p (route r) j) (Fintype.card (H j))) + u <
      riskGap p (routedLoss (route r) loss h) s
  calc
    _ ≤ ∑ r, p.probEvent (E r) := FinDist.union_bound p E
    _ ≤ ∑ _r : Fin k, Real.exp (-2 * (n : ℝ) * u ^ 2) :=
      Finset.sum_le_sum fun r _ => fixed_router_saturated_upper hn p (route r) loss hbounded u hu
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The same sample may select both the Top-1 routing map and every expert parameter. -/
public theorem selected_finite_router_saturated_upper {n k : ℕ} (hn : 0 < n) (p : FinDist X)
    (route : Fin k → X → J) (loss : (j : J) → H j → X → ℝ)
    (hbounded : ∀ j a x, 0 ≤ loss j a x ∧ loss j a x ≤ 1)
    (select : (Fin n → X) → Fin k) (fit : (Fin n → X) → (∀ j, H j)) (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X =>
      (∑ j, saturatedCapacity n (regionMass p (route (select s)) j) (Fintype.card (H j))) + u <
        riskGap p (routedLoss (route (select s)) loss (fit s)) s) ≤
      (k : ℝ) * Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  refine le_trans ?_ (finite_router_family_saturated_upper hn p route loss hbounded u hu)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, select s, fit s, (Finset.mem_filter.mp hs).2⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting
