module

import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapGeometric

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The untruncated accesses are valid: entries beyond the end of the bucket array vanish. -/
example (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (P : ℕ → ℝ) (n : ℕ)
    (hP : ∀ i, 0 ≤ P i) (hz : ∀ i, n ≤ i → P i = 0) :
    (∑ i ∈ Finset.range n, Real.sqrt
      (P i * ∑ k ∈ Finset.range n, q ^ (4 * (i + k)) * P (i + k))) ≤
      (∑ i ∈ Finset.range n, q ^ (2 * i) * P i) / (1 - q) :=
  sum_geometric_capacity_tail_le q hq0 hq1 P n hP hz

#print axioms sum_geometric_overlap_le
#print axioms sum_geometric_capacity_tail_le

/-- The capacity tail bound charges the original block masses, including when
more than one block is assigned to the same dyadic level. -/
example {G : Type} [Fintype G] (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (n : ℕ) (mass ratio : G → ℝ) (level : G → ℕ)
    (hm : ∀ g, 0 ≤ mass g) (hlevel : ∀ g, level g < n)
    (hratio : ∀ g, q ^ (4 * (level g + 1)) ≤ ratio g) :
    (∑ i ∈ Finset.range n, Real.sqrt
      (overlapBucketMass mass level i * ∑ k ∈ Finset.range n,
        q ^ (4 * (i + k)) * overlapBucketMass mass level (i + k))) ≤
      (∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q)) :=
  geometric_capacity_le_column_profile q hq0 hq1 n mass ratio level hm hlevel hratio

#print axioms geometric_capacity_le_column_profile
