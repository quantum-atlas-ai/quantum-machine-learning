module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDistTV
import QuantumMachineLearning.Concepts.Probability.PositiveDeficit
import Mathlib.Tactic.Linarith

/-!

# Marginal stability after conditioning a product distribution

The Bayes step of Lemma E.19 of arXiv:2604.07639v2. The row likelihood
is the probability of the observed gadget output with the first input
held fixed. The row lower bound can fail on a small exceptional event.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open QuantumMachineLearning.Concepts.Probability (half_abs_mass_sub_eq_positive_deficit)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {U V : Type*} [Fintype U] [Fintype V]

/-- The likelihood of an observed event on the independent second input
when the first input is held fixed. -/
def rowLikelihood (q : FinDist V) (event : U → V → Prop) (u : U) : ℝ :=
  ∑ v, if event u v then q.prob v else 0

omit [Fintype U] in
theorem rowLikelihood_nonneg (q : FinDist V) (event : U → V → Prop) (u : U) :
    0 ≤ rowLikelihood q event u := by
  unfold rowLikelihood
  apply Finset.sum_nonneg
  intro v _
  split
  · exact q.nonneg v
  · exact le_rfl

/-- The first marginal of the product law conditioned on the observed event. -/
def posteriorProductMarginal (p : FinDist U) (q : FinDist V) (event : U → V → Prop)
    (hpos : 0 < p.expect (rowLikelihood q event)) : FinDist U where
  prob u := p.prob u * rowLikelihood q event u / p.expect (rowLikelihood q event)
  nonneg u := div_nonneg (mul_nonneg (p.nonneg u) (rowLikelihood_nonneg q event u)) hpos.le
  sum_one := by rw [← Finset.sum_div, ← FinDist.expect, div_self hpos.ne']

/-- If the total event probability is at most (1+a) times its reference
mass and every good row has probability at least (1-b) times its reference
mass, the variation is at most the prior bad mass plus a+b. -/
theorem posteriorProductMarginal_tv_le [DecidableEq U] (p : FinDist U) (q : FinDist V)
    (event : U → V → Prop) (hpos : 0 < p.expect (rowLikelihood q event))
    (bad : U → Prop) (s a b : ℝ) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hglobal : p.expect (rowLikelihood q event) ≤ (1 + a) * s)
    (hgood : ∀ u, ¬ bad u → (1 - b) * s ≤ rowLikelihood q event u) :
    tvDist p (posteriorProductMarginal p q event hpos) ≤
      (∑ u, if bad u then p.prob u else 0) + a + b := by
  let post := posteriorProductMarginal p q event hpos
  have htv : tvDist p post = ∑ u, max 0 (p.prob u - post.prob u) := by
    unfold tvDist
    rw [show (1 / 2 : ℝ) * (∑ u, |p.prob u - post.prob u|) =
        (∑ u, |p.prob u - post.prob u|) / 2 by ring]
    exact half_abs_mass_sub_eq_positive_deficit p post
  have hfactor : 1 - (a + b) ≤ (1 - b) / (1 + a) := by
    apply (le_div_iff₀ (by linarith : 0 < 1 + a)).mpr
    nlinarith [mul_nonneg ha (add_nonneg ha hb)]
  have hpoint (u : U) (hu : ¬bad u) : (1 - (a + b)) * p.prob u ≤ post.prob u := by
    have hr : (1 - b) / (1 + a) ≤ rowLikelihood q event u / p.expect (rowLikelihood q event) := by
      calc
        _ = ((1 - b) * s) / ((1 + a) * s) := by
          rw [mul_div_mul_right _ _ hs.ne']
        _ ≤ ((1 - b) * s) / p.expect (rowLikelihood q event) :=
          div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hb₁) hs.le) hpos hglobal
        _ ≤ _ := div_le_div_of_nonneg_right (hgood u hu) hpos.le
    change (1 - (a + b)) * p.prob u ≤ p.prob u * rowLikelihood q event u / _
    rw [mul_div_assoc, mul_comm (p.prob u)]
    exact mul_le_mul_of_nonneg_right (hfactor.trans hr) (p.nonneg u)
  change tvDist p post ≤ _
  rw [htv]
  calc
    _ ≤ ∑ u, ((if bad u then p.prob u else 0) + (a + b) * p.prob u) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hp := p.nonneg u
      have hnonneg := mul_nonneg (add_nonneg ha hb) hp
      by_cases hu : bad u
      · rw [ite_eq_left hu]
        exact max_le (add_nonneg hp hnonneg) (by linarith [post.nonneg u])
      · rw [ite_eq_right hu, zero_add]
        exact max_le hnonneg (by linarith [hpoint u hu])
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, mul_one, add_assoc]

end
end
end QuantumMachineLearning.Papers.MassiveData26
