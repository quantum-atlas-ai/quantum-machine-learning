module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapAllocationDual

/-!
# Decomposition of the saturated column profile

The contribution of an unsaturated column is its mass times the square root
of its normalized capacity-to-mass ratio. Saturated columns contribute their
full mass.

-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The saturated and unsaturated contributions sum to the full capacity profile. -/
public theorem columnProfile_sum_eq_parts {G : Type} [Fintype G]
    (threshold mass : G → ℝ) (ht : ∀ g, 0 ≤ threshold g) (hm : ∀ g, 0 ≤ mass g) :
    (∑ g, columnProfile (threshold g) (mass g)) =
      (∑ g, if mass g ≤ threshold g then mass g else 0) +
      ∑ g : {g // threshold g < mass g}, mass g.val *
        Real.sqrt (threshold g.val / mass g.val) := by
  have hsub :
      (∑ g : {g // threshold g < mass g}, mass g.val * Real.sqrt (threshold g.val / mass g.val)) =
        ∑ g, if threshold g < mass g then mass g * Real.sqrt (threshold g / mass g) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun g => threshold g < mass g))
      (fun g => by simp) (fun g => mass g * Real.sqrt (threshold g / mass g)),
      Finset.sum_filter]
  rw [hsub, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hs : mass g ≤ threshold g
  · simp only [ite_eq_left hs, ite_eq_right (not_lt_of_ge hs), add_zero]
    apply min_eq_left
    apply (Real.le_sqrt (hm g) (mul_nonneg (hm g) (ht g))).mpr
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hs (hm g)
  · have hu := lt_of_not_ge hs
    have hm' := (ht g).trans_lt hu
    simp only [ite_eq_right hs, ite_eq_left hu, zero_add]
    unfold columnProfile
    rw [min_eq_right ((Real.sqrt_le_left (hm g)).mpr
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hu.le (hm g)))]
    apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg (hm g) (ht g))
      (mul_nonneg (hm g) (Real.sqrt_nonneg _))).mpr
    rw [mul_pow, Real.sq_sqrt (div_nonneg (ht g) (hm g))]
    field_simp

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
