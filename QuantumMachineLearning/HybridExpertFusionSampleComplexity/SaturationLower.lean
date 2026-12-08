module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCountMoments
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saturation in the expected uniform gap

The first absolute moment of a signed count is bounded below using the second
and fourth moments under the same finite sample law.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity
namespace IndependentCount

/-- The finite weighted absolute moment of order `k`. -/
@[expose] public def absMoment {W : Type*} [Fintype W] (weight value : W → ℝ) (k : ℕ) : ℝ :=
  ∑ w, weight w * |value w| ^ k

/-- Successive weighted absolute moments satisfy the Cauchy–Schwarz interpolation inequality. -/
private theorem absMoment_interpolate {W : Type*} [Fintype W] (weight value : W → ℝ)
    (hw : ∀ w, 0 ≤ weight w) (k : ℕ) :
    absMoment weight value (k + 1) ^ 2 ≤
      absMoment weight value k * absMoment weight value (k + 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro w _
    exact mul_nonneg (hw w) (pow_nonneg (abs_nonneg _) _)
  · intro w _
    exact mul_nonneg (hw w) (pow_nonneg (abs_nonneg _) _)
  · intro w _
    simp only [pow_succ, pow_zero, one_mul]
    ring_nf
    exact le_rfl

/-- The first absolute moment controls the second moment when there is a fourth-moment bound. -/
public theorem absMoment_cube_le {W : Type*} [Fintype W] (weight value : W → ℝ)
    (hw : ∀ w, 0 ≤ weight w) :
    absMoment weight value 2 ^ 3 ≤
      absMoment weight value 1 ^ 2 * absMoment weight value 4 := by
  let M := absMoment weight value
  have hnonneg (k : ℕ) : 0 ≤ M k :=
    Finset.sum_nonneg fun w _ => mul_nonneg (hw w) (pow_nonneg (abs_nonneg _) _)
  have h₂ : M 2 ^ 2 ≤ M 1 * M 3 := absMoment_interpolate weight value hw 1
  have h₃ : M 3 ^ 2 ≤ M 2 * M 4 := absMoment_interpolate weight value hw 2
  change M 2 ^ 3 ≤ M 1 ^ 2 * M 4
  obtain hzero | hpos := (hnonneg 2).eq_or_lt
  · rw [← hzero, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (hnonneg 4)
  · apply le_of_mul_le_mul_left _ hpos
    calc
      M 2 * M 2 ^ 3 = (M 2 ^ 2) ^ 2 := by ring
      _ ≤ (M 1 * M 3) ^ 2 := (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hnonneg 1) (hnonneg 3))).mpr h₂
      _ = M 1 ^ 2 * M 3 ^ 2 := mul_pow _ _ _
      _ ≤ M 1 ^ 2 * (M 2 * M 4) := mul_le_mul_of_nonneg_left h₃ (sq_nonneg _)
      _ = _ := by ring

/-- The expected absolute signed count has the sparse-to-dense saturation of the research profile. -/
public theorem signedCount_absMean_lower {X A : Type} [Fintype X] [DecidableEq A] (p : FinDist X)
    (address : X → A) (orient : X → Bool) (a : A) (n : ℕ) :
    let μ := (n : ℝ) * addressMass p address a
    let count (s : Fin n → X × Bool) :=
      signedCount address orient (fun i => (s i).1) (fun i => (s i).2) a
    min μ (Real.sqrt μ) / 2 ≤ recordMean (fairLabelLaw p) (fun s => |count s|) := by
  let μ := (n : ℝ) * addressMass p address a
  let q := fairLabelLaw p
  let count (s : Fin n → X × Bool) :=
    signedCount address orient (fun i => (s i).1) (fun i => (s i).2) a
  let m := recordMean q (fun s => |count s|)
  let w (s : Fin n → X × Bool) := q.probOf s
  change min μ (Real.sqrt μ) / 2 ≤ m
  have hw (s : Fin n → X × Bool) : 0 ≤ w s := Finset.prod_nonneg fun i _ => q.nonneg (s i)
  have hm : 0 ≤ m := Finset.sum_nonneg fun s _ => mul_nonneg (hw s) (abs_nonneg _)
  have hμ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun x _ => by split <;> first | exact p.nonneg x | exact le_rfl)
  obtain ⟨h₂, h₄⟩ := signedCount_second_and_fourth p address orient a n
  change recordMean q (fun s => count s ^ 2) = μ at h₂
  change recordMean q (fun s => count s ^ 4) ≤ μ + 3 * μ ^ 2 at h₄
  have hfour (v : ℝ) : |v| ^ 4 = v ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
  have hb₂ : absMoment w count 2 = μ := by
    simpa only [absMoment, recordMean, sq_abs, w] using h₂
  have hb₄ : absMoment w count 4 ≤ μ + 3 * μ ^ 2 := by
    simpa only [absMoment, recordMean, hfour, w] using h₄
  have hcube : μ ^ 3 ≤ m ^ 2 * (μ + 3 * μ ^ 2) := by
    have h := absMoment_cube_le w count hw
    rw [hb₂] at h
    have hb₁ : absMoment w count 1 = m := by simp only [absMoment, pow_one, w, m, recordMean]
    rw [hb₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left hb₄ (sq_nonneg _))
  obtain hzero | hpos := hμ.eq_or_lt
  · simpa [← hzero] using hm
  by_cases hsparse : μ ≤ 1
  · have hbound : μ + 3 * μ ^ 2 ≤ 4 * μ := by
      nlinarith [mul_nonneg hμ (sub_nonneg.mpr hsparse)]
    have hsq : μ ^ 2 ≤ (2 * m) ^ 2 := by
      apply le_of_mul_le_mul_left _ hpos
      calc
        μ * μ ^ 2 = μ ^ 3 := by ring
        _ ≤ m ^ 2 * (4 * μ) := hcube.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _))
        _ = _ := by ring
    have hlinear := (sq_le_sq₀ hμ (by linarith : 0 ≤ 2 * m)).mp hsq
    linarith [min_le_left μ (Real.sqrt μ)]
  · have hbound : μ + 3 * μ ^ 2 ≤ 4 * μ ^ 2 := by
      nlinarith [mul_nonneg hμ (sub_nonneg.mpr (le_of_not_ge hsparse))]
    have hsq : Real.sqrt μ ^ 2 ≤ (2 * m) ^ 2 := by
      rw [Real.sq_sqrt hμ]
      apply le_of_mul_le_mul_left _ (pow_pos hpos 2)
      calc
        μ ^ 2 * μ = μ ^ 3 := by ring
        _ ≤ m ^ 2 * (4 * μ ^ 2) := hcube.trans (mul_le_mul_of_nonneg_left hbound (sq_nonneg _))
        _ = _ := by ring
    have hlinear := (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith : 0 ≤ 2 * m)).mp hsq
    linarith [min_le_right μ (Real.sqrt μ)]

/-- The actual attainable uniform gap of the sign-table class, expressed using its counts. -/
@[expose] public noncomputable def sampleGap {X A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (address : X → A) (orient : X → Bool) (s : Fin n → X × Bool) : ℝ :=
  (∑ a, |signedCount address orient (fun i => (s i).1) (fun i => (s i).2) a|) /
    (2 * (n : ℝ))

/-- The empirical risk minimizer achieves the count gap, which dominates every other table. -/
public theorem sampleGap_attained {X A : Type} [Fintype A] [DecidableEq A] {n : ℕ}
    (hn : 0 < n) (address : X → A) (orient : X → Bool) (s : Fin n → X × Bool) :
    (∃ h, 1 / 2 - empiricalLoss address orient h (fun i => (s i).1) (fun i => (s i).2) =
      sampleGap address orient s) ∧
    (∀ h, 1 / 2 - empiricalLoss address orient h (fun i => (s i).1) (fun i => (s i).2) ≤
      sampleGap address orient s) :=
  finite_gap_attained hn address orient (fun i => (s i).1) (fun i => (s i).2)

/-- The expected attainable gap has the sum of the saturated coordinate contributions.
Coordinates can be pooled across router regions through the address map. -/
public theorem expected_sampleGap_lower {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n : ℕ}
    (p : FinDist X) (hn : 0 < n) (address : X → A) (orient : X → Bool) :
    (∑ a, min ((n : ℝ) * addressMass p address a)
        (Real.sqrt ((n : ℝ) * addressMass p address a))) / (4 * (n : ℝ)) ≤
      recordMean (fairLabelLaw p) (sampleGap address orient : (Fin n → X × Bool) → ℝ) := by
  let f (s : Fin n → X × Bool) (a : A) :=
    |signedCount address orient (fun i => (s i).1) (fun i => (s i).2) a|
  let φ (a : A) :=
    min ((n : ℝ) * addressMass p address a) (Real.sqrt ((n : ℝ) * addressMass p address a))
  let q := fairLabelLaw p
  have hsum : (∑ a, φ a / 2) ≤ ∑ a, recordMean q (fun s => f s a) :=
    Finset.sum_le_sum fun a _ => signedCount_absMean_lower p address orient a n
  have hN : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  calc
    _ = (∑ a, φ a / 2) / (2 * (n : ℝ)) := by
      rw [← Finset.sum_div, div_div]
      congr 1
      ring
    _ ≤ (∑ a, recordMean q (fun s => f s a)) / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hsum (mul_nonneg (by norm_num) hN.le)
    _ = _ := by
      simp only [recordMean, sampleGap, ← mul_div_assoc, ← Finset.sum_div]
      congr 1
      simp only [f, Finset.mul_sum]
      exact Finset.sum_comm

end IndependentCount
end QuantumMachineLearning.HybridExpertFusionSampleComplexity
