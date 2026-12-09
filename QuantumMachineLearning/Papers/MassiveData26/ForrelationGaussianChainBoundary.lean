module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianChainCharacter
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Zero-time faces of the Forrelation interpolation

On an edge between an empty and a nonempty character block, a
Gaussian reflection changes the sign of exactly one factor. If
every block is nonempty, a zero variance kills a whole edge.
These two facts identify every lower face in (5.2).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- A reflection in the sampled row makes the character odd in one of
its orthogonal directions. -/
theorem forrelation_gaussian_orthogonal_odd_character {I J : Type} [Fintype I] [DecidableEq J]
    (u : J → Row I) (A : Finset J) {a : J} (ha : a ∈ A)
    (horth : ∀ b ∈ A, b ≠ a → inner ℝ (u a) (u b) = 0) (r : ℝ) :
    ∫ x, forrelationSmoothedCharacter u A (r • x) ∂(stdGaussian (Row I)) = 0 := by
  let K : Submodule ℝ (Row I) := (ℝ ∙ u a)ᗮ
  let R := K.reflection
  let g (x : Row I) := forrelationSmoothedCharacter u A (r • x)
  have hinner (b : J) (x : Row I) :
      inner ℝ (u b) (R x) = inner ℝ (R (u b)) x := by
    calc
      _ = inner ℝ (R (R (u b))) (R x) := by
        rw [show R (R (u b)) = u b from K.reflection_reflection (u b)]
      _ = _ := R.inner_map_map _ _
  have haR : R (u a) = -u a := Submodule.reflection_orthogonalComplement_singleton_eq_neg (u a)
  have hbR (b : J) (hb : b ∈ A.erase a) : R (u b) = u b :=
    K.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (horth b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1))
  have hodd (x : Row I) : g (R x) = -g x := by
    simp only [g, forrelationSmoothedCharacter, real_inner_smul_right, hinner]
    rw [← Finset.prod_erase_mul A _ ha, ← Finset.prod_erase_mul A _ ha, haR, inner_neg_left,
      mul_neg, forrelationGaussianPhi_neg, mul_neg]
    congr 1
    congr 1
    exact Finset.prod_congr rfl (fun b hb => by rw [hbR b hb])
  have hscale : Continuous (fun x : Row I => r • x) := by fun_prop
  have hg : Continuous g := (forrelation_smoothedCharacter_continuous u A).comp hscale
  have hi : (∫ x, g x ∂(stdGaussian (Row I))) = ∫ x, g (R x) ∂(stdGaussian (Row I)) := by
    rw [← integral_map R.continuous.measurable.aemeasurable hg.measurable.aestronglyMeasurable,
      stdGaussian_map R]
  simp_rw [hodd, integral_neg] at hi
  exact eq_zero_of_neg_eq hi.symm

private theorem link_mean_zero_of_right_empty {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k)
    (hl : (S j.castSucc).Nonempty) (hr : S j.succ = ∅) (t : ℝ) :
    forrelationGaussianLinkMean H S j t = 0 := by
  obtain ⟨a, ha⟩ := hl
  simpa only [forrelationGaussianLinkMean, hr, forrelationSmoothedBlockCharacter, Finset.prod_empty,
    mul_one, forrelationSmoothedCharacter, forrelation_pair_direction_inl] using
    forrelation_gaussian_orthogonal_odd_character (fun i => forrelationGaussianPairDirection H (Sum.inl i))
      (S j.castSucc) ha (fun _ _ hb => forrelation_pair_direction_orth_left H hb.symm) (Real.sqrt t)

private theorem link_mean_zero_of_left_empty {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k)
    (hl : S j.castSucc = ∅) (hr : (S j.succ).Nonempty) (t : ℝ) :
    forrelationGaussianLinkMean H S j t = 0 := by
  obtain ⟨b, hb⟩ := hr
  simpa only [forrelationGaussianLinkMean, hl, forrelationSmoothedBlockCharacter, Finset.prod_empty,
    one_mul, forrelationSmoothedCharacter, forrelation_pair_direction_inr] using
    forrelation_gaussian_orthogonal_odd_character (fun i => forrelationGaussianPairDirection H (Sum.inr i))
      (S j.succ) hb (fun _ _ ha => forrelation_pair_direction_orth_right H horth ha.symm) (Real.sqrt t)

private theorem link_mean_at_zero {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) (hl : (S j.castSucc).Nonempty) :
    forrelationGaussianLinkMean H S j 0 = 0 := by
  unfold forrelationGaussianLinkMean
  have hintegrand (x : Row (Fin N)) :
      forrelationSmoothedBlockCharacter H (S j.castSucc) (S j.succ) (Real.sqrt 0 • x) = 0 := by
    obtain ⟨a, ha⟩ := hl
    rw [Real.sqrt_zero, zero_smul, forrelationSmoothedBlockCharacter]
    rw [Finset.prod_eq_zero ha (by simp [forrelationGaussianPhi]), zero_mul]
  simp_rw [hintegrand, integral_zero]

private theorem link_mean_all_empty {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (hS : ∀ i, S i = ∅) (j : Fin k) (t : ℝ) :
    forrelationGaussianLinkMean H S j t = 1 := by
  simp [forrelationGaussianLinkMean, forrelationSmoothedBlockCharacter, hS]

private theorem link_support_cases {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) :
    (∀ i, S i = ∅) ∨ (∀ j, forrelationGaussianLinkMean H S j 0 = 0) ∨
      ∃ j, ∀ t, forrelationGaussianLinkMean H S j t = 0 := by
  classical
  by_cases h : ∀ j : Fin k, (S j.castSucc).Nonempty ↔ (S j.succ).Nonempty
  · have h0 (i : Fin (k + 1)) : (S 0).Nonempty ↔ (S i).Nonempty := by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact ih.trans (h i)
    by_cases hs : (S 0).Nonempty
    · exact Or.inr (Or.inl (fun j => link_mean_at_zero H S j ((h0 j.castSucc).mp hs)))
    · exact Or.inl (fun i => Finset.not_nonempty_iff_eq_empty.mp (fun hi => hs ((h0 i).mpr hi)))
  · obtain ⟨j, hj⟩ := not_forall.mp h
    right
    right
    refine ⟨j, ?_⟩
    by_cases hl : (S j.castSucc).Nonempty
    · have hr : S j.succ = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hr => hj (iff_of_true hl hr))
      exact link_mean_zero_of_right_empty H S j hl hr
    · have hr : (S j.succ).Nonempty := by_contra (fun hr => hj (iff_of_false hl hr))
      exact link_mean_zero_of_left_empty H horth S j (Finset.not_nonempty_iff_eq_empty.mp hl) hr

/-- A single zero time fixes the expectation to its value at the all-zero vector. -/
theorem forrelation_gaussian_chain_zero_face {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ)
    (j : Fin k) (ht : t j = 0) :
    forrelationGaussianChainCharacterMean H S t =
      forrelationGaussianChainCharacterMean H S (fun _ => 0) := by
  simp only [forrelation_gaussian_chain_character_mean_factor]
  rcases link_support_cases H horth S with hS | hS | ⟨i, hi⟩
  · simp only [link_mean_all_empty H S hS]
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (ht ▸ hS j),
      Finset.prod_eq_zero (Finset.mem_univ j) (hS j)]
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (hi (t i)),
      Finset.prod_eq_zero (Finset.mem_univ i) (hi 0)]

/-- The expanded product of endpoint differences collapses to the two
chain expectations. This is the boundary identity needed for (5.2). -/
theorem forrelation_gaussian_chain_endpoint_difference {N k : ℕ} (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) :
    (∏ j, (forrelationGaussianLinkMean H S j 1 - forrelationGaussianLinkMean H S j 0)) =
      forrelationGaussianChainCharacterMean H S (fun _ => 1) -
        forrelationGaussianChainCharacterMean H S (fun _ => 0) := by
  simp only [forrelation_gaussian_chain_character_mean_factor]
  let j : Fin k := ⟨0, hk⟩
  rcases link_support_cases H horth S with hS | hS | ⟨i, hi⟩
  · simp only [link_mean_all_empty H S hS, sub_self, Finset.prod_const_one]
    exact Finset.prod_eq_zero (Finset.mem_univ j) rfl
  · simp only [hS, sub_zero]
    have hz : (∏ _i : Fin k, (0 : ℝ)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) rfl
    rw [hz, sub_zero]
  · rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, hi, sub_self]),
      Finset.prod_eq_zero (Finset.mem_univ i) (hi 1),
      Finset.prod_eq_zero (Finset.mem_univ i) (hi 0), sub_self]

end
end
end QuantumMachineLearning.Papers.MassiveData26
