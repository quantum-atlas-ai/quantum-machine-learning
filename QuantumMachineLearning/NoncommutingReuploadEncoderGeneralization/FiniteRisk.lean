module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.FiniteSymmetrization
public import Qatlib.Concepts.SketchArith.SketchBuild.FiniteBoundedDifferences
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# A uniform loss-gap bound using the empirical signed complexity

This module uses a fresh finite-law ghost record and coordinatewise swaps.
The loss family may have infinitely many parameters, since the record space
is finite and the measured loss is bounded.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

variable {X Θ : Type} [Fintype X] [Nonempty Θ]

/-- Weighted mean on one full independent training record. -/
@[expose] public noncomputable def sampleMean {n : ℕ} (p : FinDist X) (g : (Fin n → X) → ℝ) : ℝ :=
  ∑ s, p.probOf s * g s

/-- The average of two separate single-record observables under the product
law is the sum of their means; the two records have identical marginals. -/
private theorem pairMean_add_sides {n : ℕ} (p : FinDist X) (f g : (Fin n → X) → ℝ) :
    pairMean p (fun q => f q.2 + g q.1) = sampleMean p f + sampleMean p g := by
  unfold pairMean sampleMean
  rw [Fintype.sum_prod_type]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have h (s : Fin n → X) :
      (∑ t : Fin n → X, p.probOf t * g s) = g s := by rw [← Finset.sum_mul, p.sum_probOf, one_mul]
  simp_rw [h]
  rw [← Finset.sum_mul, p.sum_probOf, one_mul]

/-- Positive rescaling commutes with the signed supremum of any nonempty
bounded class, without selecting a maximizing parameter. -/
private theorem signTop_div (u : Θ → ℝ) (hb : BddAbove (Set.range u)) {d : ℝ} (hd : 0 < d) :
    signTop (fun θ => u θ/d) = signTop u/d := by
  obtain ⟨M,hM⟩ := hb
  have hb' : BddAbove (Set.range fun θ => u θ/d) := by
    refine ⟨M/d,?_⟩
    rintro _ ⟨θ,rfl⟩
    exact div_le_div_of_nonneg_right (hM ⟨θ,rfl⟩) hd.le
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨θ,rfl⟩
    exact div_le_div_of_nonneg_right (le_csSup ⟨M,hM⟩ ⟨θ,rfl⟩) hd.le
  · apply (div_le_iff₀ hd).mpr
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨θ,rfl⟩
    exact (div_le_iff₀ hd).mp (le_csSup hb' ⟨θ,rfl⟩)

omit [Fintype X] [Nonempty Θ] in
/-- A bounded real loss evaluated on a record gives a bounded supremum
for every sign word, with the same parameter at all sample points. -/
private theorem signed_sum_bdd {n : ℕ} (f : Θ → X → ℝ) (hf : ∀ θ x, f θ x ∈ Set.Icc 0 1)
    (σ : Fin n → Bool) (s : Fin n → X) :
    BddAbove (Set.range fun θ => ∑ i, fairSign (σ i)*f θ (s i)) := by
  refine ⟨∑ _ : Fin n, (1:ℝ), ?_⟩
  rintro _ ⟨θ,rfl⟩
  apply Finset.sum_le_sum
  intro i _
  have h := hf θ (s i)
  cases he : σ i <;> simp [fairSign] <;> linarith [h.1,h.2]

/-- Expected supremum of the population-minus-empirical loss gap, before
concentration, bounded by twice the mean empirical signed complexity. -/
public theorem mean_gap_le_twice_complexity {n : ℕ} (hn : 0 < n) (p : FinDist X)
    (f : Θ → X → ℝ) (hf : ∀ θ x, f θ x ∈ Set.Icc 0 1) :
    sampleMean p (fun s : Fin n → X => signTop (fun θ => p.expect (f θ) - FinDist.avg (f θ) s)) ≤
      2 * sampleMean p (fun s : Fin n → X => empiricalSignedComplexity (Set.range f) s) := by
  classical
  let d := (n:ℝ)
  have hd : 0 < d := Nat.cast_pos.mpr hn
  let top := fun (σ : Fin n → Bool) (s : Fin n → X) =>
    signTop (fun θ => ∑ i, fairSign (σ i)*f θ (s i))
  let diff := fun (q : (Fin n → X) × (Fin n → X)) =>
    signTop (fun θ => ∑ i, (f θ (q.2 i)-f θ (q.1 i)))
  let signed := fun (σ : Fin n → Bool) (q : (Fin n → X) × (Fin n → X)) =>
    signTop (fun θ => ∑ i, fairSign (σ i)*(f θ (q.2 i)-f θ (q.1 i)))
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrRight (fun _ => Equiv.boolNot)
  have ghost (q : (Fin n → X) × (Fin n → X)) :
      signTop (fun θ => FinDist.avg (f θ) q.2 - FinDist.avg (f θ) q.1) = diff q/d := by
    simp only [FinDist.avg, ← sub_div, ← Finset.sum_sub_distrib]
    apply signTop_div _ _ hd
    refine ⟨∑ _ : Fin n, (1:ℝ),?_⟩
    rintro _ ⟨θ,rfl⟩
    apply Finset.sum_le_sum
    intro i _
    linarith [(hf θ (q.2 i)).2, (hf θ (q.1 i)).1]
  have bound (σ : Fin n → Bool) (q : (Fin n → X) × (Fin n → X)) :
      signed σ q ≤ top σ q.2 + top (flip σ) q.1 := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨θ,rfl⟩
    have hflip (i : Fin n) : fairSign ((flip σ) i) = -fairSign (σ i) := fairSign_not _
    have hpos : (∑ i, fairSign (σ i)*f θ (q.2 i)) ≤ top σ q.2 :=
      le_csSup (signed_sum_bdd f hf σ q.2) ⟨θ,rfl⟩
    have hneg : (∑ i, fairSign ((flip σ) i)*f θ (q.1 i)) ≤ top (flip σ) q.1 :=
      le_csSup (signed_sum_bdd f hf (flip σ) q.1) ⟨θ,rfl⟩
    simp_rw [hflip, neg_mul, Finset.sum_neg_distrib] at hneg
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hpoint (σ : Fin n → Bool) : pairMean p diff ≤
      sampleMean p (top σ) + sampleMean p (top (flip σ)) := by
    rw [← pairMean_add_sides]
    have heq : pairMean p (signed σ) = pairMean p diff := signed_ghost_identity p σ f
    rw [← heq]
    apply Finset.sum_le_sum
    intro q _
    exact mul_le_mul_of_nonneg_left (bound σ q)
      (mul_nonneg (Finset.prod_nonneg fun i _ => p.nonneg (q.1 i))
        (Finset.prod_nonneg fun i _ => p.nonneg (q.2 i)))
  have hm : pairMean p diff ≤ 2 * (𝔼 σ, sampleMean p (top σ)) := by
    have hh := Finset.expect_le_expect (s := Finset.univ) (fun σ _ => hpoint σ)
    have hflip := Fintype.expect_equiv flip (fun σ => sampleMean p (top (flip σ)))
      (fun σ => sampleMean p (top σ)) (fun _ => rfl)
    simpa only [Fintype.expect_const, Finset.expect_add_distrib, hflip, two_mul] using hh
  have he (s : Fin n → X) : (𝔼 σ, top σ s)/d = empiricalSignedComplexity (Set.range f) s := by
    unfold empiricalSignedComplexity
    congr 1
    apply Finset.expect_congr rfl
    intro σ _
    unfold top signTop
    rw [← Set.range_comp]
    rfl
  have hrad : (𝔼 σ, sampleMean p (top σ))/d =
      sampleMean p (fun s : Fin n → X => empiricalSignedComplexity (Set.range f) s) := by
    simp only [sampleMean, Finset.expect_sum_comm, ← Finset.mul_expect, Finset.sum_div,
      mul_div_assoc, he]
  refine (ghostGap_upper hn p f hf).trans ?_
  simp_rw [ghost]
  have hdiv : pairMean p (fun q => diff q/d) = pairMean p diff / d := by
    simp only [pairMean, Finset.sum_div, mul_div_assoc]
  rw [hdiv, ← hrad, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hm hd.le

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
