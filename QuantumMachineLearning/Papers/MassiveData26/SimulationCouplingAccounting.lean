module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationMarginalDensity
import Mathlib.Tactic.Linarith

/-!

# Error accounting for successive posterior couplings

A bounded payoff changes by at most the probability of failure in the
current coupling plus the remaining error on its continuing branches.
These estimates use the actual joint law and its two marginals.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- A payoff in the unit interval has expectation gap at most total variation. -/
theorem bounded_expect_gap_le_tv {X : Type} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (f : X → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf₁ : ∀ x, f x ≤ 1) :
    p.expect f - q.expect f ≤ tvDist p q := by
  rw [tvDist_positive_event]
  simp only [FinDist.expect, sideEventMass, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : q.prob x ≤ p.prob x
  · rw [ite_eq_left hx, ite_eq_left hx, ← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hx) (hf₁ x)
  · rw [ite_eq_right hx, ite_eq_right hx, sub_self, ← sub_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hx)) (hf₀ x)

/-- One coupling step adds its rejected probability and the bound that
holds on the original conditionals of its continuing branches. -/
theorem coupling_expect_gap_le {A R : Type} [Fintype A] [Fintype R]
    (J : FinDist (A × R)) (f : A → ℝ) (g : R → ℝ)
    (bad : A × R → Prop) (d : ℝ) (hd : 0 ≤ d)
    (hf₁ : ∀ a, f a ≤ 1) (hg₀ : ∀ z, 0 ≤ g z)
    (h : ∀ a, (∑ z, if bad (a, z) then 0 else J.prob (a, z) * (f a - g z)) ≤
      d * ∑ z, if bad (a, z) then 0 else J.prob (a, z)) :
    (observe J Prod.fst).expect f - (observe J Prod.snd).expect g ≤ eventMass J bad + d := by
  rw [observe_expect, observe_expect]
  simp only [FinDist.expect, ← Finset.sum_sub_distrib, ← mul_sub, Fintype.sum_prod_type,
    eventMass, Finset.sum_filter]
  let badMass := ∑ a, ∑ z, if bad (a, z) then J.prob (a, z) else 0
  let goodMass := ∑ a, ∑ z, if bad (a, z) then 0 else J.prob (a, z)
  have hm : goodMass ≤ 1 := by
    rw [← J.sum_one, Fintype.sum_prod_type]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro z _
    split
    · exact J.nonneg _
    · rfl
  have hbad (a : A) : (∑ z, if bad (a, z) then J.prob (a, z) * (f a - g z) else 0) ≤
      ∑ z, if bad (a, z) then J.prob (a, z) else 0 := by
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : bad (a, z)
    · simp only [hz, ite_true]
      exact mul_le_of_le_one_right (J.nonneg _) (by linarith [hf₁ a, hg₀ z])
    · simp only [hz, ite_false, le_refl]
  change (∑ a, ∑ z, J.prob (a, z) * (f a - g z)) ≤ badMass + d
  calc
    _ = ∑ a, ((∑ z, if bad (a, z) then J.prob (a, z) * (f a - g z) else 0) +
        (∑ z, if bad (a, z) then 0 else J.prob (a, z) * (f a - g z))) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : bad (a, z) <;> simp [hz]
    _ ≤ ∑ a, ((∑ z, if bad (a, z) then J.prob (a, z) else 0) +
        d * ∑ z, if bad (a, z) then 0 else J.prob (a, z)) :=
      Finset.sum_le_sum fun a _ => add_le_add (hbad a) (h a)
    _ = badMass + d * goodMass := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right hd hm)

/-- The error on a continuing branch is weighted by its exact probability
when its ideal conditional distribution is preserved up to reorientation. -/
theorem continuing_branch_gap_le {R : Type} [Fintype R]
    (weight : R → ℝ) (bad : R → Prop) (coeff f d : ℝ) (q : FinDist R)
    (swap : R ≃ R) (g next : R → ℝ) (hc : 0 ≤ coeff)
    (hweight : ∀ z, (if bad z then 0 else weight z) = coeff * q.prob (swap z))
    (hnext : ∀ z, ¬ bad z → g z = next (swap z))
    (htail : f - q.expect next ≤ d) :
    (∑ z, if bad z then 0 else weight z * (f - g z)) ≤
      d * ∑ z, if bad z then 0 else weight z := by
  have hsum : (∑ z, if bad z then 0 else weight z) = coeff := by
    simp_rw [hweight]
    rw [← Finset.mul_sum, Fintype.sum_equiv swap (fun z => q.prob (swap z)) q.prob (fun _ => rfl),
      q.sum_one, mul_one]
  have hfactor (z : R) : (if bad z then 0 else weight z * (f - g z)) =
      (coeff * q.prob (swap z)) * (f - next (swap z)) := by
    rw [← hweight z]
    by_cases hz : bad z
    · simp only [hz, ite_true, zero_mul]
    · simp only [hz, ite_false, hnext z hz]
  simp_rw [hfactor]
  rw [hsum]
  calc
    _ = coeff * ∑ z, q.prob (swap z) * (f - next (swap z)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = coeff * (f - q.expect next) := by
      rw [Fintype.sum_equiv swap (fun z => q.prob (swap z) * (f - next (swap z)))
        (fun z => q.prob z * (f - next z)) (fun _ => rfl)]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, q.sum_one, one_mul, FinDist.expect]
    _ ≤ _ := by rw [mul_comm d coeff]; exact mul_le_mul_of_nonneg_left htail hc

end
end
end QuantumMachineLearning.Papers.MassiveData26
