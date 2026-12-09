module

public import QuantumMachineLearning.Papers.MassiveData26.PosteriorMarginal
import QuantumMachineLearning.Concepts.Probability.PositiveDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Conditioning stability from the balanced-event estimates

The proof of Lemma E.19 in arXiv:2604.07639v2 controls the event
probability after conditioning on any side event of mass at least
one half. This implies the posterior marginal total-variation
bound, using the complement for events of smaller mass.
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

/-- The prior probability of an event on the first input side. -/
def sideEventMass (p : FinDist U) (E : U → Prop) : ℝ :=
  ∑ u, if E u then p.prob u else 0

/-- The event on the first input side and the observed output both occur. -/
def jointSideEventMass (p : FinDist U) (q : FinDist V)
    (event : U → V → Prop) (E : U → Prop) : ℝ :=
  ∑ u, if E u then p.prob u * rowLikelihood q event u else 0

private theorem sideEventMass_nonneg (p : FinDist U) (E : U → Prop) : 0 ≤ sideEventMass p E := by
  refine Finset.sum_nonneg fun u _ => ?_
  split
  · exact p.nonneg u
  · exact le_rfl

private theorem sideEventMass_compl (p : FinDist U) (E : U → Prop) :
    sideEventMass p (fun u => ¬ E u) = 1 - sideEventMass p E := by
  have h : sideEventMass p E + sideEventMass p (fun u => ¬ E u) = 1 := by
    unfold sideEventMass
    rw [← Finset.sum_add_distrib, ← p.sum_one]
    exact Finset.sum_congr rfl fun u _ => by by_cases hu : E u <;> simp [hu]
  linarith

private theorem sideEventMass_le_one (p : FinDist U) (E : U → Prop) : sideEventMass p E ≤ 1 := by
  have hc := sideEventMass_nonneg p (fun u => ¬ E u)
  rw [sideEventMass_compl] at hc
  linarith

private theorem sideEventMass_posterior (p : FinDist U) (q : FinDist V)
    (event : U → V → Prop) (E : U → Prop) (hpos : 0 < p.expect (rowLikelihood q event)) :
    sideEventMass (posteriorProductMarginal p q event hpos) E =
      jointSideEventMass p q event E / p.expect (rowLikelihood q event) := by
  unfold sideEventMass jointSideEventMass
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : E u <;> simp [hu, posteriorProductMarginal]

theorem tvDist_positive_event [DecidableEq U] (p q : FinDist U) :
    tvDist p q = sideEventMass p (fun u => q.prob u ≤ p.prob u) -
      sideEventMass q (fun u => q.prob u ≤ p.prob u) := by
  have he : tvDist p q = ∑ u, max 0 (p.prob u - q.prob u) := by
    unfold tvDist
    rw [show (1 / 2 : ℝ) * (∑ u, |p.prob u - q.prob u|) =
      (∑ u, |p.prob u - q.prob u|) / 2 by ring]
    exact half_abs_mass_sub_eq_positive_deficit p q
  rw [he, sideEventMass, sideEventMass, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : q.prob u ≤ p.prob u
  · simp [h]
  · simp [h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]

/-- Equations (430)–(433) yield variation at most θ. The unconditional
output probability is within relative error θ/8. For every first-side
event of mass at least one half, its conditional output probability
is within relative error θ/4. The hypotheses give these inequalities
in joint-probability form. -/
theorem posterior_tv_of_balanced_events [DecidableEq U]
    (p : FinDist U) (q : FinDist V) (event : U → V → Prop)
    {reference θ : ℝ} (href : 0 < reference) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hglobal : (1 - θ / 8) * reference ≤ p.expect (rowLikelihood q event) ∧
      p.expect (rowLikelihood q event) ≤ (1 + θ / 8) * reference)
    (hcondition : ∀ E : U → Prop, 1 / 2 ≤ sideEventMass p E →
      (1 - θ / 4) * reference * sideEventMass p E ≤ jointSideEventMass p q event E ∧
      jointSideEventMass p q event E ≤ (1 + θ / 4) * reference * sideEventMass p E) :
    let hpos := (mul_pos (by linarith : 0 < 1 - θ / 8) href).trans_le hglobal.1
    tvDist p (posteriorProductMarginal p q event hpos) ≤ θ := by
  let z := p.expect (rowLikelihood q event)
  have hpos : 0 < z := (mul_pos (by linarith : 0 < 1 - θ / 8) href).trans_le hglobal.1
  let post := posteriorProductMarginal p q event hpos
  have hscalar₁ : (1 - θ) * (1 + θ / 8) ≤ 1 - θ / 4 := by nlinarith [sq_nonneg θ]
  have hscalar₂ : 1 + θ / 4 ≤ (1 + θ) * (1 - θ / 8) := by
    nlinarith [mul_nonneg hθ (sub_nonneg.mpr hθ₁)]
  have hmass (E : U → Prop) (hE : (1 : ℝ) / 2 ≤ sideEventMass p E) :
      (1 - θ) * sideEventMass p E ≤ sideEventMass post E ∧
        sideEventMass post E ≤ (1 + θ) * sideEventMass p E := by
    let a := sideEventMass p E
    have ha : 0 ≤ a := sideEventMass_nonneg p E
    rw [sideEventMass_posterior p q event E hpos]
    constructor
    · apply (le_div_iff₀ hpos).mpr
      calc
        _ ≤ (1 - θ) * a * ((1 + θ / 8) * reference) :=
          mul_le_mul_of_nonneg_left hglobal.2 (mul_nonneg (sub_nonneg.mpr hθ₁) ha)
        _ = ((1 - θ) * (1 + θ / 8)) * reference * a := by ring
        _ ≤ (1 - θ / 4) * reference * a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscalar₁ href.le) ha
        _ ≤ _ := (hcondition E hE).1
    · apply (div_le_iff₀ hpos).mpr
      calc
        _ ≤ (1 + θ / 4) * reference * a := (hcondition E hE).2
        _ ≤ ((1 + θ) * (1 - θ / 8)) * reference * a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscalar₂ href.le) ha
        _ = (1 + θ) * a * ((1 - θ / 8) * reference) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hglobal.1 (mul_nonneg (by linarith) ha)
  change tvDist p post ≤ θ
  rw [tvDist_positive_event]
  let E (u : U) := post.prob u ≤ p.prob u
  change sideEventMass p E - sideEventMass post E ≤ θ
  by_cases hE : 1 / 2 ≤ sideEventMass p E
  · have h := (hmass E hE).1
    nlinarith [mul_le_of_le_one_right hθ (sideEventMass_le_one p E)]
  · have hEc : 1 / 2 ≤ sideEventMass p (fun u => ¬ E u) := by
      rw [sideEventMass_compl]
      linarith [not_le.mp hE]
    have h := (hmass (fun u => ¬ E u) hEc).2
    have hle := mul_le_of_le_one_right hθ (sideEventMass_le_one p (fun u => ¬ E u))
    rw [sideEventMass_compl p, sideEventMass_compl post] at h
    rw [sideEventMass_compl p] at hle
    nlinarith

end
end
end QuantumMachineLearning.Papers.MassiveData26
