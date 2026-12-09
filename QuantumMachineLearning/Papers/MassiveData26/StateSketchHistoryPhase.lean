module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchConditionalVariance
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPhaseMoments
import Qatlib.Papers.Trainability23.VarianceScaling.Elementary
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# History-averaged phase-channel error

The seed-averaged phase-channel estimate and the conditional frequency budget
combine for one actual future window. On a good event with uniformly bounded
squared interaction strength, averaging over the observed history gives a
mean-square-drift bound. This is the finite variant of the estimates in
D.25 of arXiv:2604.07639v2, equations (349)–(367), with a square-root
dependence on the conditional drift budget.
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
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_expect observe_variance)
open Qatlib.Papers.QRegression21.MainResults.FinDist (expect_add expect_const_mul)
open Qatlib.Papers.Trainability23.VarianceScaling.Elementary (var_moments)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- Finite Cauchy--Schwarz, written as a square-root expectation bound. -/
private theorem finDist_expect_sqrt_le_sqrt_expect {B : Type} [Fintype B]
    (p : FinDist B) (f : B → ℝ) (hf : ∀ x, 0 ≤ f x) :
    p.expect (fun x => Real.sqrt (f x)) ≤ Real.sqrt (p.expect f) := by
  have hmean : 0 ≤ p.expect (fun x => Real.sqrt (f x)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (Real.sqrt_nonneg _)
  have hvar : 0 ≤ p.variance (fun x => Real.sqrt (f x)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg _)
  rw [var_moments] at hvar
  have hsq : (∑ x, p.prob x * (Real.sqrt (f x)) ^ 2) = p.expect f := by
    unfold FinDist.expect
    apply Finset.sum_congr rfl
    intro x _
    rw [Real.sq_sqrt (hf x)]
  rw [hsq] at hvar
  have hsquare : (p.expect (fun x => Real.sqrt (f x))) ^ 2 ≤ p.expect f := by
    linarith
  calc
    p.expect (fun x => Real.sqrt (f x)) =
        Real.sqrt ((p.expect (fun x => Real.sqrt (f x))) ^ 2) :=
      (Real.sqrt_sq hmean).symm
    _ ≤ Real.sqrt (p.expect f) := Real.sqrt_le_sqrt hsquare

/-- On a good event with `(t y) ^ 2 ≤ T`, the exact seed-averaged phase-channel
error for the conditioned future window has history mean at most
`4 * (C + Real.sqrt C)`. The budget `C` contains both conditional frequency
variance and squared drift against the uniform address marginal. -/
theorem HierarchicalSamples.history_seed_mean_phase_channel_le
    {A W B : Type} {n k : ℕ} {Ω : Type}
    [Fintype A] [Fintype W] [Fintype B] [Fintype Ω] [Nonempty Ω]
    [Nonempty (Fin (2 ^ n))] {scales : List ℕ} {cycles M : ℕ}
    (H : HierarchicalSamples A (Fin (2 ^ n)) scales)
    (i₀ : Fin scales.prod) (hM : 0 < M)
    (select : Fin M ↪ Fin cycles × Fin scales.prod)
    (p : FinDist W) (history : W → B) (future : W → (Fin M → Fin (2 ^ n)))
    (hfuture : observe p future = H.windowLaw select)
    (b : Fin (2 ^ n) → ℝ) (X : Ω → SignCube (Fin (2 ^ n)))
    (hk : 0 < k) (hnk : n ≤ k) (hX : KWiseIndependent X (2 * k))
    (good : B → Prop) (t : B → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ht : ∀ y, good y → (t y) ^ 2 ≤ T) :
    let law (y : B) := observe (observationFiberLaw p history y) future
    let C := (k : ℝ) * T * (∑ j, (b j) ^ 2 * ((2 : ℝ) ^ n)⁻¹) *
      H.repetitionNumber i₀ / (M : ℝ)
    (observe p history).expect (fun y => if good y then
      uniformMean (fun ω => (finiteDiamondNorm ((∑ w, ((law y).prob w : ℂ) •
        conjBranch (diagonalPhaseRecord (stateSketchPhasePayoff n b (X ω) (t y)) w)) -
        conjBranch (diagonal (fun u => phase
          (t y / Real.sqrt ((2 : ℝ) ^ n) *
            stateSketchSignedHadamard n b (X ω) u))))).toReal)
      else 0) ≤ 4 * (C + Real.sqrt C) := by
  let prior := observe p history
  let posterior := observationFiberLaw p history
  let law (y : B) := observe (posterior y) future
  let Δ (y : B) (j : Fin (2 ^ n)) :=
    (law y).expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
  let V (y : B) := ∑ j, (b j) ^ 2 * (law y).variance (fun w => stateSketchFrequency w j)
  let D (y : B) := ∑ j, (b j) ^ 2 * (Δ y j) ^ 2
  let S (y : B) := V y + D y
  let err (y : B) := uniformMean (fun ω => (finiteDiamondNorm ((∑ w, ((law y).prob w : ℂ) •
    conjBranch (diagonalPhaseRecord (stateSketchPhasePayoff n b (X ω) (t y)) w)) -
    conjBranch (diagonal (fun u => phase
      (t y / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b (X ω) u))))).toReal)
  let Q := (∑ j, (b j) ^ 2 * ((2 : ℝ) ^ n)⁻¹) * H.repetitionNumber i₀ / (M : ℝ)
  let scale := (k : ℝ) * T
  let C := (k : ℝ) * T * (∑ j, (b j) ^ 2 * ((2 : ℝ) ^ n)⁻¹) *
    H.repetitionNumber i₀ / (M : ℝ)
  let f (j : Fin (2 ^ n)) (w : W) :=
    FinDist.avg (fun v => @ite ℝ (v = j) (Classical.propDecidable _) 1 0) (future w)
  have hfreq (j : Fin (2 ^ n)) : (fun w => stateSketchFrequency (future w) j) = f j := by
    funext w
    unfold stateSketchFrequency f
    apply congrArg (fun g : Fin (2 ^ n) → ℝ => FinDist.avg g (future w))
    funext v
    by_cases hv : v = j <;> simp [hv]
  have hV (y : B) : 0 ≤ V y := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun w _ => mul_nonneg ((law y).nonneg w) (sq_nonneg _))
  have hD (y : B) : 0 ≤ D y := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hscale : 0 ≤ scale := mul_nonneg (Nat.cast_nonneg _) hT
  have hVD (y : B) : S y = ∑ j, (b j) ^ 2 *
      ((posterior y).variance (f j) +
        ((posterior y).expect (f j) - H.marginal.prob j) ^ 2) := by
    simp only [S, V, D, Δ, law, observe_variance, observe_expect,
      hfreq, hmarginal, mul_add, ← Finset.sum_add_distrib]
  have hbudget₀ := H.history_weighted_frequency_budget_le
    i₀ hM select p history future hfuture b
  dsimp only at hbudget₀
  have hbudget : prior.expect S ≤ Q := by
    change prior.expect (fun y => S y) ≤ Q
    simp_rw [hVD]
    simpa only [Q, prior, posterior, f, hmarginal] using hbudget₀
  have hphase (y : B) : err y ≤ 4 * (((k : ℝ) * ((t y) ^ 2 * V y)) +
      Real.sqrt ((k : ℝ) * ((t y) ^ 2 * D y))) := by
    have h := state_sketch_seed_mean_phase_channel n (law y) b (t y) X hk hnk hX
    dsimp only at h
    simpa only [err, V, D, Δ] using h
  have hpoint (y : B) : (if good y then err y else 0) ≤
      4 * (scale * S y + Real.sqrt (scale * S y)) := by
    by_cases hy : good y
    · rw [ite_eq_left hy]
      have hkt : (k : ℝ) * (t y) ^ 2 ≤ scale :=
        mul_le_mul_of_nonneg_left (ht y hy) (Nat.cast_nonneg _)
      have hfirst : (k : ℝ) * ((t y) ^ 2 * V y) ≤ scale * S y := by
        calc
          (k : ℝ) * ((t y) ^ 2 * V y) = ((k : ℝ) * (t y) ^ 2) * V y := by ring
          _ ≤ scale * V y := mul_le_mul_of_nonneg_right hkt (hV y)
          _ ≤ scale * S y := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (hD y)) hscale
      have hsecond : Real.sqrt ((k : ℝ) * ((t y) ^ 2 * D y)) ≤
          Real.sqrt (scale * S y) := by
        apply Real.sqrt_le_sqrt
        calc
          (k : ℝ) * ((t y) ^ 2 * D y) = ((k : ℝ) * (t y) ^ 2) * D y := by ring
          _ ≤ scale * D y := mul_le_mul_of_nonneg_right hkt (hD y)
          _ ≤ scale * S y := mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (hV y)) hscale
      exact (hphase y).trans (mul_le_mul_of_nonneg_left
        (add_le_add hfirst hsecond) (by norm_num))
    · rw [ite_eq_right hy]
      exact mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg hscale (add_nonneg (hV y) (hD y))) (Real.sqrt_nonneg _))
  have havg : prior.expect (fun y => if good y then err y else 0) ≤
      prior.expect (fun y => 4 * (scale * S y + Real.sqrt (scale * S y))) := by
    unfold FinDist.expect
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hpoint y) (prior.nonneg y)
  have hlinear : prior.expect (fun y => 4 * (scale * S y + Real.sqrt (scale * S y))) =
      4 * (scale * prior.expect S + prior.expect (fun y => Real.sqrt (scale * S y))) := by
    simp only [expect_const_mul, expect_add]
  have hsqrt := finDist_expect_sqrt_le_sqrt_expect prior (fun y => scale * S y)
    (fun y => mul_nonneg hscale (add_nonneg (hV y) (hD y)))
  rw [expect_const_mul] at hsqrt
  have hsqrt_le : prior.expect (fun y => Real.sqrt (scale * S y)) ≤
      Real.sqrt (scale * Q) :=
    hsqrt.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbudget hscale))
  have hC : scale * Q = C := by
    simp only [scale, Q, C]
    ring
  change prior.expect (fun y => if good y then err y else 0) ≤ 4 * (C + Real.sqrt C)
  calc
    _ ≤ prior.expect (fun y => 4 * (scale * S y + Real.sqrt (scale * S y))) := havg
    _ = 4 * (scale * prior.expect S + prior.expect (fun y => Real.sqrt (scale * S y))) :=
      hlinear
    _ ≤ 4 * (scale * Q + Real.sqrt (scale * Q)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hbudget hscale) hsqrt_le) (by norm_num)
    _ = 4 * (C + Real.sqrt C) := by rw [hC]

end
end
end QuantumMachineLearning.Papers.MassiveData26
