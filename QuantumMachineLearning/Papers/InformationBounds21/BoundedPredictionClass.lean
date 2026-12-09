module

public import QuantumMachineLearning.Papers.InformationBounds21.FinitePredictionCover
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Finite maximal prediction packings from bounded classes

For finite classical input, a bounded prediction class may contain
infinitely many distinct functions. The finite-dimensional sup metric
bounds the size of its squared-risk packings, so Appendix C of
arXiv:2101.02464v2 can choose a finite maximal packing without requiring
the original class to be finite or closed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {X : Type} [Fintype X]

private theorem predictionRisk_le_dist_sq (p : FinDist X) (f g : X → ℝ) :
    predictionRisk p f g ≤ dist f g ^ 2 := by
  unfold predictionRisk
  calc
    _ ≤ ∑ x, p.prob x * dist f g ^ 2 := by
      apply Finset.sum_le_sum
      intro x _
      have h := dist_le_pi_dist f g x
      rw [Real.dist_eq] at h
      apply mul_le_mul_of_nonneg_left _ (p.nonneg x)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- Any uniformly bounded prediction class on a finite input alphabet has
a finite maximum-cardinality packing for every positive squared radius. -/
theorem exists_maximal_bounded_prediction_packing (p : FinDist X) (family : Set (X → ℝ))
    (hfamily : ∀ f ∈ family, ∀ x, |f x| ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (X → ℝ),
      (∀ f ∈ S, f ∈ family) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g → r < predictionRisk p f g) ∧
      (∀ T : Finset (X → ℝ), (∀ f ∈ T, f ∈ family) →
        (∀ f ∈ T, ∀ g ∈ T, f ≠ g → r < predictionRisk p f g) → T.card ≤ S.card) := by
  let cube : Set (X → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)
  have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsubset : family ⊆ cube := fun f hf x _ => abs_le.mp (hfamily f hf x)
  let a := Real.sqrt r / 2
  have ha : 0 < a := div_pos (Real.sqrt_pos.mpr hr) (by norm_num)
  obtain ⟨centers, hcenters, hcover⟩ :=
    Metric.totallyBounded_iff.mp (hcube.totallyBounded.subset hsubset) a ha
  let _ : Fintype centers := hcenters.fintype
  let admissible (S : Finset (X → ℝ)) :=
    (∀ f ∈ S, f ∈ family) ∧ (∀ f ∈ S, ∀ g ∈ S, f ≠ g → r < predictionRisk p f g)
  have hsize (S : Finset (X → ℝ)) (hS : admissible S) : S.card ≤ Fintype.card centers := by
    have hnear (f : S) : ∃ center : centers, dist (f : X → ℝ) center.val < a := by
      have h := hcover (hS.1 f f.property)
      simp only [Set.mem_iUnion, Metric.mem_ball] at h
      obtain ⟨y, hy, hd⟩ := h
      exact ⟨⟨y, hy⟩, hd⟩
    choose encode hencode using hnear
    have hinj : Function.Injective encode := by
      intro f g hfg
      apply Subtype.ext
      by_contra hne
      have h1 := hencode f
      have h2 := hencode g
      rw [← hfg, dist_comm (g : X → ℝ)] at h2
      have hd := lt_of_le_of_lt (dist_triangle (f : X → ℝ) (encode f).val g) (add_lt_add h1 h2)
      have hradius : a + a = Real.sqrt r := by dsimp [a]; ring
      rw [hradius] at hd
      have hsq := pow_lt_pow_left₀ hd dist_nonneg (by decide : (2 : ℕ) ≠ 0)
      rw [Real.sq_sqrt hr.le] at hsq
      exact (not_lt_of_ge ((predictionRisk_le_dist_sq p f g).trans hsq.le))
        (hS.2 f f.property g g.property hne)
    simpa using Fintype.card_le_of_injective encode hinj
  let possible (k : ℕ) := ∃ S : Finset (X → ℝ), admissible S ∧ S.card = k
  have hzero : possible 0 := ⟨∅, by simp [admissible], rfl⟩
  obtain ⟨S, hS, hSsize⟩ := Nat.findGreatest_spec (Nat.zero_le (Fintype.card centers)) hzero
  refine ⟨S, hS.1, hS.2, fun T hT hpack => ?_⟩
  rw [hSsize]
  exact Nat.le_findGreatest (hsize T ⟨hT, hpack⟩) ⟨T, ⟨hT, hpack⟩, rfl⟩

/-- The packing furnished above covers the original bounded class to the
same squared radius, including when the original class is infinite. -/
theorem exists_bounded_prediction_pack_cover (p : FinDist X) (family : Set (X → ℝ))
    (hfamily : ∀ f ∈ family, ∀ x, |f x| ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (X → ℝ),
      (∀ f ∈ S, f ∈ family) ∧
      (∀ f ∈ S, ∀ g ∈ S, f ≠ g → r < predictionRisk p f g) ∧
      ∀ target ∈ family, ∃ f ∈ S, predictionRisk p f target ≤ r := by
  obtain ⟨S, hS, hpack, hmax⟩ := exists_maximal_bounded_prediction_packing p family hfamily hr
  exact ⟨S, hS, hpack, fun target ht => maximal_prediction_packing_covers p family S r
    hS hpack hmax target ht hr.le⟩

end
end
end QuantumMachineLearning.Papers.InformationBounds21
