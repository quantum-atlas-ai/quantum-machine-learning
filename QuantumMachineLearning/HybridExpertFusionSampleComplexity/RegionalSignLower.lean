module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FiniteGapConfidence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The regional saturation profile for a fixed router

Each region is split into as many equiprobable atoms as it has independent
signs, preserving the prescribed probability of every region.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- Sample a region from `p` and one of its `d j` addresses uniformly. -/
@[expose] public noncomputable def regionalLaw {J : Type} [Fintype J]
    (p : FinDist J) (d : J → ℕ) (hd : ∀ j, 0 < d j) : FinDist (Σ j, Fin (d j)) where
  prob z := p.prob z.1 / (d z.1 : ℝ)
  nonneg z := div_nonneg (p.nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← p.sum_one]
    apply Finset.sum_congr rfl
    intro j _
    have hd' : (d j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd j).ne'
    field_simp

/-- Multiplicity over the distinct coordinates of a region gives its exact normalized profile. -/
public theorem saturationProfile_regionalLaw {J : Type} [Fintype J]
    (p : FinDist J) (d : J → ℕ) (hd : ∀ j, 0 < d j) {n : ℕ} (hn : 0 < n) :
    saturationProfile (regionalLaw p d hd) id n =
      ∑ j, min (p.prob j) (Real.sqrt (p.prob j * (d j : ℝ) / (n : ℝ))) := by
  unfold saturationProfile
  have hm (a : Σ j, Fin (d j)) : addressMass (regionalLaw p d hd) id a =
      p.prob a.1 / (d a.1 : ℝ) := by
    simp [addressMass, id, regionalLaw]
  simp_rw [hm, Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  let q := p.prob j
  let N : ℝ := n
  let k : ℝ := d j
  have hN : 0 < N := Nat.cast_pos.mpr hn
  have hk : 0 < k := Nat.cast_pos.mpr (hd j)
  have hq : 0 ≤ q := p.nonneg j
  let μ := N * (q / k)
  have hμ : 0 ≤ μ := by positivity
  change k * min μ (Real.sqrt μ) / N = min q (Real.sqrt (q * k / N))
  have hl : (k / N) * μ = q := by
    dsimp [μ]
    field_simp
  have hr : (k / N) * Real.sqrt μ = Real.sqrt (q * k / N) := by
    apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hμ, Real.sq_sqrt (by positivity)]
    dsimp [μ]
    field_simp
  calc
    _ = (k / N) * min μ (Real.sqrt μ) := by ring
    _ = _ := by rw [mul_min_of_nonneg _ _ (by positivity), hl, hr]

/-- For the constructed fixed router, the exact regional saturation profile occurs
at the stated scale with constant probability under the actual independent sample. -/
public theorem regional_attainable_gap_lower {J : Type} [Fintype J]
    (p : FinDist J) (d : J → ℕ) (hd : ∀ j, 0 < d j) {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 20 ≤ (fairLabelLaw (regionalLaw p d hd)).probEvent
      (fun s : Fin n → (Σ j, Fin (d j)) × Bool =>
        (∑ j, min (p.prob j) (Real.sqrt (p.prob j * (d j : ℝ) / (n : ℝ)))) / 8 ≤
          sampleGap id (fun _ => true) s) := by
  have h := saturationProfile_prob_lower (regionalLaw p d hd) hn id (fun _ => true)
  rw [saturationProfile_regionalLaw p d hd hn] at h
  exact h

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
