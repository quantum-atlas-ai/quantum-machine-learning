module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPhase
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Moments of the conditional phase variance

For a fixed block law, center the address frequencies under that law.
The conditional variance in (351) of arXiv:2604.07639v2 is their finite Gram
quadratic form in the seed signs. Normalized Jensen bounds its uncentered
positive moment by the trace scale using the same seed as the Walsh flattening.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (finiteDiamondNorm)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- Uniform averaging preserves pointwise inequalities. -/
private theorem state_sketch_mean_mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    uniformMean f ≤ uniformMean g := by
  unfold uniformMean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

/-- A fixed real factor commutes with uniform averaging. -/
private theorem state_sketch_mean_mul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    uniformMean (fun ω => c * f ω) = c * uniformMean f := by
  simp only [uniformMean, ← Finset.mul_sum, mul_div_assoc]

/-- A finite law's mean square of linear signed sums has a moment controlled by
the mean squared coefficient norm, even for a finitely independent sign seed. -/
theorem state_sketch_gram_moment {W Ω : Type} [Fintype W] [Fintype Ω] [Nonempty Ω] {N k : ℕ}
    (p : FinDist W) (a : W → Fin N → ℝ) (X : Ω → SignCube (Fin N))
    (hk : 0 < k) (hX : KWiseIndependent X (2 * k)) :
    uniformMean (fun ω => (p.expect (fun w => stateSketchSignedSum (a w) (X ω) ^ 2)) ^ k) ≤
      ((k : ℝ) * p.expect (fun w => ∑ j, a w j ^ 2)) ^ k := by
  let v (w : W) := ∑ j, a w j ^ 2
  let q (w : W) (ω : Ω) := stateSketchSignedSum (a w) (X ω) ^ 2
  let V := p.expect v
  let z (w : W) (ω : Ω) := q w ω / v w
  have hv (w : W) : 0 ≤ v w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := Finset.sum_nonneg fun w _ => mul_nonneg (p.nonneg w) (hv w)
  have hz (w : W) (ω : Ω) : 0 ≤ z w ω := div_nonneg (sq_nonneg _) (hv w)
  have hscale (w : W) (ω : Ω) : v w * z w ω = q w ω := by
    by_cases h : v w = 0
    · have ha (j : Fin N) : a w j = 0 := by
        have hle : a w j ^ 2 ≤ v w :=
          Finset.single_le_sum (fun j _ => sq_nonneg (a w j)) (Finset.mem_univ j)
        rw [h] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [h, q, stateSketchSignedSum, ha]
    · exact mul_div_cancel₀ _ h
  change uniformMean (fun ω => (p.expect fun w => q w ω) ^ k) ≤ ((k : ℝ) * V) ^ k
  rcases hV.eq_or_lt with hV | hV
  · have hpv (w : W) : p.prob w * v w = 0 := by
      have h : p.prob w * v w ≤ V :=
        Finset.single_le_sum (fun w _ => mul_nonneg (p.nonneg w) (hv w)) (Finset.mem_univ w)
      rw [← hV] at h
      exact le_antisymm h (mul_nonneg (p.nonneg w) (hv w))
    have hzero (ω : Ω) : p.expect (fun w => q w ω) = 0 := by
      unfold FinDist.expect
      simp only [← hscale, ← mul_assoc, hpv, zero_mul, Finset.sum_const_zero]
    simp [hzero, ← hV, hk.ne', uniformMean]
  · let weight (w : W) := p.prob w * v w / V
    have hw (w : W) : 0 ≤ weight w := div_nonneg (mul_nonneg (p.nonneg w) (hv w)) hV.le
    have hwsum : (∑ w, weight w) = 1 := by
      unfold weight
      rw [← Finset.sum_div]
      exact div_self hV.ne'
    have hnorm (w : W) : uniformMean (fun ω => z w ω ^ k) ≤ (k : ℝ) ^ k := by
      by_cases h : v w = 0
      · simp [z, h, uniformMean, hk.ne']
      · have hv' : 0 < v w := lt_of_le_of_ne (hv w) (fun he => h he.symm)
        calc
          _ = (v w ^ k)⁻¹ * uniformMean (fun ω => stateSketchSignedSum (a w) (X ω) ^ (2 * k)) := by
            simp only [z, q, div_eq_inv_mul, mul_pow, ← pow_mul, inv_pow, state_sketch_mean_mul]
          _ ≤ (v w ^ k)⁻¹ * ((k : ℝ) * v w) ^ k :=
            mul_le_mul_of_nonneg_left (state_sketch_seeded_even_moment (a w) X hX hk) (by positivity)
          _ = _ := by
            have hcancel : (v w)⁻¹ * ((k : ℝ) * v w) = k := by field_simp [hv'.ne']
            rw [← inv_pow, ← mul_pow, hcancel]
    have hq (ω : Ω) : p.expect (fun w => q w ω) = V * ∑ w, weight w * z w ω := by
      unfold FinDist.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      change p.prob w * q w ω = V * (weight w * z w ω)
      rw [← hscale w ω]
      simp only [weight]
      field_simp [hV.ne']
    have hJ (ω : Ω) :
        (p.expect (fun w => q w ω)) ^ k ≤ V ^ k * ∑ w, weight w * z w ω ^ k := by
      rw [hq, mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) k).map_sum_le
        (t := Finset.univ) (w := weight) (p := fun w => z w ω)
        (fun w _ => hw w) hwsum (fun w _ => hz w ω)
    calc
      _ ≤ uniformMean (fun ω => V ^ k * ∑ w, weight w * z w ω ^ k) := state_sketch_mean_mono hJ
      _ = V ^ k * ∑ w, weight w * uniformMean (fun ω => z w ω ^ k) := by
        rw [state_sketch_mean_mul, uniformMean_sum_mul]
      _ ≤ V ^ k * ∑ w, weight w * (k : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hnorm w) (hw w)
      _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul, ← mul_pow, mul_comm]

/-- At a fixed output coordinate, the conditional variance of the phase angle is
the expected square of the linear signed sum of the centered address frequencies. -/
theorem state_sketch_phase_variance_eq_gram {L : ℕ} (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n)))
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ) (u : Fin (2 ^ n)) :
    law.variance (FinDist.avg (fun j => stateSketchPhasePayoff n b x t j u)) =
      law.expect (fun w => stateSketchSignedSum (fun j =>
        t * b j * stateSketchWalshSign n u j *
          (stateSketchFrequency w j - law.expect (fun r => stateSketchFrequency r j))) x ^ 2) := by
  unfold FinDist.variance
  congr 1
  funext w
  congr 1
  rw [state_sketch_average_eq_frequency, state_sketch_mean_angle_frequency, ← Finset.sum_sub_distrib]
  unfold stateSketchSignedSum
  apply Finset.sum_congr rfl
  intro j _
  unfold stateSketchPhasePayoff
  ring

/-- A fixed row's conditional phase variance has a seed moment controlled by the
weighted trace of the covariance of address frequencies. -/
theorem state_sketch_phase_variance_moment {L k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ) (t : ℝ)
    (X : Ω → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hX : KWiseIndependent X (2 * k)) (u : Fin (2 ^ n)) :
    uniformMean (fun ω =>
      law.variance (FinDist.avg (fun j => stateSketchPhasePayoff n b (X ω) t j u)) ^ k) ≤
      ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j))) ^ k := by
  let a (w : Fin L → Fin (2 ^ n)) (j : Fin (2 ^ n)) :=
    t * b j * stateSketchWalshSign n u j *
      (stateSketchFrequency w j - law.expect (fun r => stateSketchFrequency r j))
  have htrace : law.expect (fun w => ∑ j, a w j ^ 2) =
      t ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j) := by
    simp only [FinDist.variance, FinDist.expect, a, mul_pow, state_sketch_walsh_sign_sq, mul_one]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl fun w _ => by ring
  simp_rw [state_sketch_phase_variance_eq_gram]
  rw [← htrace]
  exact state_sketch_gram_moment law a X hk hX

/-- A uniformly integrable row family with bounded positive moments has a maximum
whose mean is at most twice the single-row scale when there are at most `2^k` rows. -/
theorem state_sketch_mean_max_of_moment {Ω J : Type} [Fintype Ω] [Nonempty Ω] [Fintype J] [Nonempty J]
    (k : ℕ) (hk : 0 < k) (hJ : Fintype.card J ≤ 2 ^ k) (y : J → Ω → ℝ) (hy : ∀ j ω, 0 ≤ y j ω)
    (c : ℝ) (hc : 0 ≤ c) (hm : ∀ j, uniformMean (fun ω => y j ω ^ k) ≤ c ^ k) :
    uniformMean (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun j => y j ω)) ≤ 2 * c := by
  let z (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun j => y j ω)
  have hz (ω : Ω) : 0 ≤ z ω := by
    obtain ⟨j, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => y j ω)
    change z ω = _ at h
    rw [h]
    exact hy j ω
  have havg : 0 ≤ uniformMean z := div_nonneg (Finset.sum_nonneg fun ω _ => hz ω) (by positivity)
  have hΩ : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmass : (∑ _ω : Ω, (Fintype.card Ω : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hΩ]
  have hJensen : uniformMean z ^ k ≤ uniformMean (fun ω => z ω ^ k) := by
    simpa only [smul_eq_mul, uniformMean, div_eq_inv_mul, Finset.mul_sum] using
      (convexOn_pow (𝕜 := ℝ) k).map_sum_le (t := Finset.univ)
        (w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹) (p := z)
        (fun _ _ => by positivity) hmass (fun ω _ => hz ω)
  apply (pow_le_pow_iff_left₀ havg (by positivity) hk.ne').mp
  calc
    _ ≤ uniformMean (fun ω => z ω ^ k) := hJensen
    _ ≤ uniformMean (fun ω => ∑ j, y j ω ^ k) := by
      apply state_sketch_mean_mono
      intro ω
      obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => y j ω)
      change z ω = _ at he
      rw [he]
      exact Finset.single_le_sum (fun i _ => pow_nonneg (hy i ω) _) hj
    _ = ∑ j, uniformMean (fun ω => y j ω ^ k) := by
      simpa only [one_mul] using uniformMean_sum_mul (fun _ : J => 1) (fun j ω => y j ω ^ k)
    _ ≤ ∑ _j : J, c ^ k := Finset.sum_le_sum fun j _ => hm j
    _ ≤ (2 * c) ^ k := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (pow_nonneg hc _)

/-- The maximum conditional variance, averaged over the independent seed,
is controlled by the trace scale with an explicit factor of twice the moment order. -/
theorem state_sketch_mean_max_phase_variance {L k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ) (t : ℝ)
    (X : Ω → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k) (hX : KWiseIndependent X (2 * k)) :
    uniformMean (fun ω => Finset.univ.sup' Finset.univ_nonempty fun u =>
      law.variance (FinDist.avg (fun j => stateSketchPhasePayoff n b (X ω) t j u))) ≤
      2 * ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j))) := by
  have hvar (f : (Fin L → Fin (2 ^ n)) → ℝ) : 0 ≤ law.variance f :=
    Finset.sum_nonneg fun w _ => mul_nonneg (law.nonneg w) (sq_nonneg _)
  apply state_sketch_mean_max_of_moment k hk
  · simpa only [Fintype.card_fin] using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hnk
  · exact fun _ _ => hvar _
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hvar _)))
  · exact state_sketch_phase_variance_moment n law b t X hk hX

/-- At a fixed output coordinate, the mean angle drift is a linear signed sum
whose coefficients are the deterministic drift vector times the Walsh signs. -/
theorem state_sketch_seeded_phase_drift_moment {k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (n : ℕ) (b Δ : Fin (2 ^ n) → ℝ) (t : ℝ) (X : Ω → SignCube (Fin (2 ^ n)))
    (hk : 0 < k) (hX : KWiseIndependent X (2 * k)) (u : Fin (2 ^ n)) :
    uniformMean (fun ω => |∑ j, Δ j * stateSketchPhasePayoff n b (X ω) t j u| ^ (2 * k)) ≤
      ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2)) ^ k := by
  let a (j : Fin (2 ^ n)) := t * b j * Δ j * stateSketchWalshSign n u j
  have hs (ω : Ω) : (∑ j, Δ j * stateSketchPhasePayoff n b (X ω) t j u) = stateSketchSignedSum a (X ω) := by
    unfold stateSketchSignedSum
    apply Finset.sum_congr rfl
    intro j _
    simp only [a, stateSketchPhasePayoff]
    ring
  have hvar : (∑ j, a j ^ 2) = t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2 := by
    simp only [a, mul_pow, state_sketch_walsh_sign_sq, mul_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [hs, pow_abs_two_mul]
  simpa only [hvar] using state_sketch_seeded_even_moment a X hX hk

/-- The average maximum mean phase drift is bounded by twice its root moment scale,
using the same sign seed as the phase variance bound. -/
theorem state_sketch_mean_max_phase_drift {k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (n : ℕ) (b Δ : Fin (2 ^ n) → ℝ) (t : ℝ) (X : Ω → SignCube (Fin (2 ^ n)))
    (hk : 0 < k) (hnk : n ≤ 2 * k) (hX : KWiseIndependent X (2 * k)) :
    uniformMean (fun ω => Finset.univ.sup' Finset.univ_nonempty fun u =>
      |∑ j, Δ j * stateSketchPhasePayoff n b (X ω) t j u|) ≤
        2 * Real.sqrt ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2)) := by
  let V := (k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2)
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  change _ ≤ 2 * Real.sqrt V
  apply state_sketch_mean_max_of_moment (2 * k) (by omega)
  · simpa only [Fintype.card_fin] using pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hnk
  · exact fun _ _ => abs_nonneg _
  · exact Real.sqrt_nonneg _
  · intro u
    rw [pow_mul, Real.sq_sqrt hV]
    exact state_sketch_seeded_phase_drift_moment n b Δ t X hk hX u

/-- A pointwise error estimate from angle variance and mean drift yields the
same seed average for every circuit to which that estimate applies. -/
theorem state_sketch_seed_mean_of_pointwise_phase_error {L k : ℕ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω]
    (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ) (t : ℝ)
    (X : Ω → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k)) (err : Ω → ℝ)
    (herror : ∀ (ω : Ω) (v d : ℝ), 0 ≤ v → 0 ≤ d →
      (∀ u, law.variance (FinDist.avg (fun j => stateSketchPhasePayoff n b (X ω) t j u)) ≤ v) →
      (∀ u, |∑ j, (law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹) *
          stateSketchPhasePayoff n b (X ω) t j u| ≤ d) →
      err ω ≤ 2 * v + 2 * d) :
    let Δ (j : Fin (2 ^ n)) := law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
    uniformMean err ≤
      4 * (((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j))) +
        Real.sqrt ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2))) := by
  let Δ (j : Fin (2 ^ n)) := law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
  let V (ω : Ω) (u : Fin (2 ^ n)) :=
    law.variance (FinDist.avg (fun j => stateSketchPhasePayoff n b (X ω) t j u))
  let D (ω : Ω) (u : Fin (2 ^ n)) := |∑ j, Δ j * stateSketchPhasePayoff n b (X ω) t j u|
  let v (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (V ω)
  let d (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (D ω)
  have hv (ω : Ω) (u : Fin (2 ^ n)) : V ω u ≤ v ω := Finset.le_sup' _ (Finset.mem_univ u)
  have hd (ω : Ω) (u : Fin (2 ^ n)) : D ω u ≤ d ω := Finset.le_sup' _ (Finset.mem_univ u)
  have hv' (ω : Ω) : 0 ≤ v ω := by
    refine le_trans ?_ (hv ω (Classical.choice inferInstance))
    exact Finset.sum_nonneg fun w _ => mul_nonneg (law.nonneg w) (sq_nonneg _)
  have hd' (ω : Ω) : 0 ≤ d ω := (abs_nonneg _).trans (hd ω (Classical.choice inferInstance))
  have hsum : uniformMean (fun ω => 2 * v ω + 2 * d ω) = 2 * uniformMean v + 2 * uniformMean d := by
    simp only [uniformMean, Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  change _ ≤ 4 * (_ + Real.sqrt ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2)))
  calc
    _ ≤ uniformMean (fun ω => 2 * v ω + 2 * d ω) :=
      state_sketch_mean_mono fun ω => herror ω (v ω) (d ω) (hv' ω) (hd' ω) (hv ω) (hd ω)
    _ = 2 * uniformMean v + 2 * uniformMean d := hsum
    _ ≤ _ := by
      have hmv := state_sketch_mean_max_phase_variance n law b t X hk hnk hX
      have hmd := state_sketch_mean_max_phase_drift n b Δ t X hk (by omega) hX
      change uniformMean v ≤ _ at hmv
      change uniformMean d ≤ _ at hmd
      linarith

/-- Averaged over the seed for a fixed conditional block law, the implemented
phase channel has diamond error controlled by the frequency variance trace
and the squared norm of the reweighted address drift. -/
theorem state_sketch_seed_mean_phase_channel {L k : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ) (t : ℝ)
    (X : Ω → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k) (hX : KWiseIndependent X (2 * k)) :
    let Δ (j : Fin (2 ^ n)) := law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
    uniformMean (fun ω => (finiteDiamondNorm ((∑ w, (law.prob w : ℂ) •
      conjBranch (diagonalPhaseRecord (stateSketchPhasePayoff n b (X ω) t) w)) -
      conjBranch (diagonal (fun u => phase
        (t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b (X ω) u))))).toReal) ≤
      4 * (((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j))) +
        Real.sqrt ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2))) := by
  apply state_sketch_seed_mean_of_pointwise_phase_error n law b t X hk hnk hX
  intro ω v d hv hd hvar hdrift
  have h := state_sketch_phase_channel_error n law b (X ω) t hv hd hvar hdrift
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end
end
end QuantumMachineLearning.Papers.MassiveData26
