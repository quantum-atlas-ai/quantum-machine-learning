module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRoutingUpper
public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapGeometric
import Mathlib.Data.Fintype.BigOperators

/-!
# Generalization from stratified finite loss signatures

Each nonsaturated stratum is assigned a finite loss signature containing all its possible
loss vectors. The stratum mass is the mass allocated to unsaturated columns at that level.
A cumulative entropy condition connects these signatures to the corresponding tail of
column masses.

-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting

open IndependentCount

/-- The mass of the saturated stratum and the geometric column profile control the total
finite loss capacity when unsaturated signatures obey cumulative tail entropy bounds. -/
private theorem saturatedCapacity_total_le {X G : Type} [Fintype X] [Fintype G]
    {n L : ℕ} (p : FinDist X) (stratum : X → Option (Fin L))
    (cardinality : Option (Fin L) → ℕ)
    (q A : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (hA : 0 ≤ A)
    (mass ratio : G → ℝ) (level : G → ℕ)
    (hm : ∀ g, 0 ≤ mass g) (hlevel : ∀ g, level g < L)
    (hratio : ∀ g, q ^ (4 * (level g + 1)) ≤ ratio g)
    (hrows : ∀ i : Fin L, regionMass p stratum (some i) = overlapBucketMass mass level i)
    (hcap : ∀ i : Fin L, Real.log (cardinality (some i) : ℝ) / (n : ℝ) ≤
      A * ∑ k ∈ Finset.range L, q ^ (4 * ((i : ℕ) + k)) *
        overlapBucketMass mass level ((i : ℕ) + k)) :
    (∑ j, saturatedCapacity n (regionMass p stratum j) (cardinality j)) ≤
      regionMass p stratum none + 2 * Real.sqrt A *
        ((∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q))) := by
  let P := overlapBucketMass mass level
  let T (i : ℕ) := ∑ k ∈ Finset.range L, q ^ (4 * (i + k)) * P (i + k)
  have hP (i : ℕ) : 0 ≤ P i := Finset.sum_nonneg fun g _ => hm g
  have hone (i : Fin L) :
      saturatedCapacity n (regionMass p stratum (some i)) (cardinality (some i)) ≤
        2 * Real.sqrt A * Real.sqrt (P i * T i) := by
    unfold saturatedCapacity
    rw [hrows i, mul_div_assoc]
    refine (min_le_right _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left (hcap i) (hP i)
    change P i * (Real.log (cardinality (some i) : ℝ) / (n : ℝ)) ≤
      P i * (A * T i) at h
    rw [show P i * (A * T i) = A * (P i * T i) by ring] at h
    calc
      _ ≤ 2 * Real.sqrt (A * (P i * T i)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num)
      _ = _ := by rw [Real.sqrt_mul hA]; ring
  have htail :
      (∑ i : Fin L, Real.sqrt (P i * T i)) ≤
        (∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => Real.sqrt (P i * T i)) L]
    exact geometric_capacity_le_column_profile q hq₀ hq₁ L mass ratio level hm hlevel hratio
  rw [Fintype.sum_option]
  calc
    _ ≤ regionMass p stratum none + ∑ i : Fin L, 2 * Real.sqrt A * Real.sqrt (P i * T i) := by
      apply add_le_add
      · exact min_le_left _ _
      · exact Finset.sum_le_sum fun i _ => hone i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 2 * Real.sqrt A))

/-- A finite global loss class with population strata and cumulative signature entropy has
a one-sided exponential generalization tail controlled by the saturated mass and the
unsaturated columns' profile. A shared parameter may appear in several signatures. -/
public theorem layered_router_upper_of_factor {X G Θ : Type} [Fintype X] [Fintype G]
    {n L : ℕ} (hn : 0 < n) (p : FinDist X) (stratum : X → Option (Fin L))
    {H : Option (Fin L) → Type} [∀ j, Fintype (H j)] [∀ j, Nonempty (H j)]
    (loss : (j : Option (Fin L)) → H j → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (globalLoss : Θ → X → ℝ) (signature : Θ → (∀ j, H j))
    (hfactor : ∀ θ x, globalLoss θ x = routedLoss stratum loss (signature θ) x)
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
      regionMass p stratum none + 2 * Real.sqrt A *
        ((∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q))) + u <
        riskGap p (globalLoss θ) s) ≤ Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  have htotal := saturatedCapacity_total_le p stratum (fun j => Fintype.card (H j))
    q A hq₀ hq₁ hA mass ratio level hm hlevel hratio hrows hcap
  refine le_trans ?_
    (fixed_router_saturated_upper_of_factor hn p stratum loss hloss globalLoss signature hfactor u hu)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, (add_le_add htotal (le_refl u)).trans_lt hθ⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting
