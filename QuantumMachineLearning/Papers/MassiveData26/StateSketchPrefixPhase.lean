module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalPrefixDrift
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchHistoryPhase
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix-conditioned phase-channel error

For the actual chronological stream of readable addresses, conditioning on the
entire prefix before a future window gives the linear-in-window sample budget
used for the state-sketch phase channel. The variance trace is bounded by the
weighted frequency budget. The C.6 prefix estimate controls the address drift
term when the observed addresses determine the situation labels.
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
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The chronological stream gives a common good-event error budget for
phase implementations controlled by the conditional variance and drift. -/
theorem HierarchicalSamples.chronological_phase_error_budget_le
    {A : Type} {n k : ℕ} [Fintype A]
    [Nonempty (Fin (2 ^ n))] {scales : List ℕ} {cycles start M : ℕ}
    (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (hH : LabelsReadable H)
    (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : start + M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ)
    (good : (Fin start → Fin (2 ^ n)) → Prop)
    (time : (Fin start → Fin (2 ^ n)) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (hgood : ∀ y, good y → (time y) ^ 2 ≤ T)
    (error : FinDist (Fin M → Fin (2 ^ n)) → ℝ → ℝ)
    (herror : ∀ (law : FinDist (Fin M → Fin (2 ^ n))) (t : ℝ),
      let Δ (j : Fin (2 ^ n)) := law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
      error law t ≤
        4 * (((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j))) +
          Real.sqrt ((k : ℝ) * (t ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2)))) :
    let p := H.chronologicalStreamLaw cycles
    let hist := chronologicalPrefix
      (Nat.le_trans (Nat.le_add_right start M) hfit)
    let future := chronologicalWindow start M hfit
    let law (y : Fin start → Fin (2 ^ n)) :=
      observe (observationFiberLaw p hist y) future
    (observe p hist).expect (fun y => if good y then error (law y) (time y) else 0) ≤
      4 * ((k : ℝ) * T * ((∑ j, (b j) ^ 2) / (2 : ℝ) ^ n *
          H.repetitionNumber i₀ / (M : ℝ)) +
        Real.sqrt ((k : ℝ) * T * ∑ j, (b j) ^ 2) *
          H.repetitionNumber i₀ / (M : ℝ)) := by
  let N := cycles * scales.prod
  let ht : start ≤ N := Nat.le_trans (Nat.le_add_right start M) hfit
  let p := H.chronologicalStreamLaw cycles
  let hist := chronologicalPrefix (Z := Fin (2 ^ n)) ht
  let future := chronologicalWindow (Z := Fin (2 ^ n)) start M hfit
  let select : Fin M ↪ Fin cycles × Fin scales.prod :=
    consecutivePositions start hfit
  have hfuture : observe p future = H.windowLaw select :=
    H.chronological_window_law hfit
  let prior := observe p hist
  let posterior := observationFiberLaw p hist
  let law (y : Fin start → Fin (2 ^ n)) := observe (posterior y) future
  let Δ (y : Fin start → Fin (2 ^ n)) (j : Fin (2 ^ n)) :=
    (law y).expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
  let V (y : Fin start → Fin (2 ^ n)) :=
    ∑ j, (b j) ^ 2 * (law y).variance (fun w => stateSketchFrequency w j)
  let D (y : Fin start → Fin (2 ^ n)) :=
    ∑ j, (b j) ^ 2 * (Δ y j) ^ 2
  let S (y : Fin start → Fin (2 ^ n)) := V y + D y
  let d (y : Fin start → Fin (2 ^ n)) : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j => |Δ y j|
  let err (y : Fin start → Fin (2 ^ n)) := error (law y) (time y)
  let f (j : Fin (2 ^ n)) (w : Fin N → Fin (2 ^ n)) :=
    FinDist.avg (fun v => @ite ℝ (v = j) (Classical.propDecidable _) 1 0) (future w)
  let normb : ℝ := ∑ j, (b j) ^ 2
  let Q : ℝ := normb / (2 : ℝ) ^ n * H.repetitionNumber i₀ / (M : ℝ)
  let A : ℝ := (k : ℝ) * T
  let B : ℝ := Real.sqrt ((k : ℝ) * T * normb)
  have hfreq (j : Fin (2 ^ n)) :
      (fun w => stateSketchFrequency (future w) j) = f j := by
    funext w
    unfold stateSketchFrequency f
    apply congrArg (fun g : Fin (2 ^ n) → ℝ => FinDist.avg g (future w))
    funext v
    by_cases hv : v = j <;> simp [hv]
  have hV (y : Fin start → Fin (2 ^ n)) : 0 ≤ V y := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun w _ => mul_nonneg ((law y).nonneg w) (sq_nonneg _))
  have hD (y : Fin start → Fin (2 ^ n)) : 0 ≤ D y := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnormb : 0 ≤ normb :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) hT
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hVD (y : Fin start → Fin (2 ^ n)) : S y =
      ∑ j, (b j) ^ 2 * ((posterior y).variance (f j) +
        ((posterior y).expect (f j) - H.marginal.prob j) ^ 2) := by
    simp only [S, V, D, Δ, law, observe_variance, observe_expect,
      hfreq, hmarginal, mul_add, ← Finset.sum_add_distrib]
  have hsum : ∑ j, (b j) ^ 2 * H.marginal.prob j =
      normb * ((2 : ℝ) ^ n)⁻¹ := by
    simp only [hmarginal, normb, ← Finset.sum_mul]
  have hQ : (∑ j, (b j) ^ 2 * H.marginal.prob j) *
      H.repetitionNumber i₀ / (M : ℝ) = Q := by
    rw [hsum]
    dsimp only [Q]
    ring
  have hbudget : prior.expect (fun y => S y) ≤ Q := by
    have hbudget₀ := H.history_weighted_frequency_budget_le
      i₀ hM select p hist future hfuture b
    dsimp only at hbudget₀
    simp_rw [hVD]
    exact hbudget₀.trans_eq hQ
  have hphase (y : Fin start → Fin (2 ^ n)) : err y ≤
      4 * (((k : ℝ) * ((time y) ^ 2 * V y)) +
        Real.sqrt ((k : ℝ) * ((time y) ^ 2 * D y))) := by
    have h := herror (law y) (time y)
    dsimp only at h
    simpa only [err, V, D, Δ] using h
  have hd (y : Fin start → Fin (2 ^ n)) : 0 ≤ d y := by
    refine le_trans ?_ (Finset.le_sup' (fun j => |Δ y j|)
      (Finset.mem_univ (Classical.choice inferInstance)))
    exact abs_nonneg _
  have hDle (y : Fin start → Fin (2 ^ n)) :
      D y ≤ normb * (d y) ^ 2 := by
    calc
      D y = ∑ j, (b j) ^ 2 * (Δ y j) ^ 2 := rfl
      _ ≤ ∑ j, (b j) ^ 2 * (d y) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        have hdj : |Δ y j| ≤ d y :=
          Finset.le_sup' (fun z => |Δ y z|) (Finset.mem_univ j)
        rw [← abs_of_nonneg (hd y)] at hdj
        exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr hdj) (sq_nonneg _)
      _ = normb * (d y) ^ 2 := by
        simp only [normb, Finset.sum_mul]
  have hsecond (y : Fin start → Fin (2 ^ n)) (hy : good y) :
      Real.sqrt ((k : ℝ) * ((time y) ^ 2 * D y)) ≤ B * d y := by
    have hkt : (k : ℝ) * (time y) ^ 2 ≤ A :=
      mul_le_mul_of_nonneg_left (hgood y hy) (Nat.cast_nonneg _)
    have hle : (k : ℝ) * ((time y) ^ 2 * D y) ≤ A * normb * (d y) ^ 2 := by
      calc
        (k : ℝ) * ((time y) ^ 2 * D y) = ((k : ℝ) * (time y) ^ 2) * D y := by ring
        _ ≤ A * D y := mul_le_mul_of_nonneg_right hkt (hD y)
        _ ≤ A * (normb * (d y) ^ 2) :=
          mul_le_mul_of_nonneg_left (hDle y) hA
        _ = A * normb * (d y) ^ 2 := by ring
    calc
      Real.sqrt ((k : ℝ) * ((time y) ^ 2 * D y)) ≤
          Real.sqrt (A * normb * (d y) ^ 2) := Real.sqrt_le_sqrt hle
      _ = B * d y := by
        simp only [B, A, Real.sqrt_mul (mul_nonneg hA hnormb),
          Real.sqrt_sq (hd y)]
  have hpoint (y : Fin start → Fin (2 ^ n)) : (if good y then err y else 0) ≤
      4 * (A * V y + B * d y) := by
    by_cases hy : good y
    · rw [ite_eq_left hy]
      have hkt : (k : ℝ) * (time y) ^ 2 ≤ A :=
        mul_le_mul_of_nonneg_left (hgood y hy) (Nat.cast_nonneg _)
      have hfirst : (k : ℝ) * ((time y) ^ 2 * V y) ≤ A * V y := by
        calc
          (k : ℝ) * ((time y) ^ 2 * V y) = ((k : ℝ) * (time y) ^ 2) * V y := by ring
          _ ≤ A * V y := mul_le_mul_of_nonneg_right hkt (hV y)
      exact (hphase y).trans (mul_le_mul_of_nonneg_left
        (add_le_add hfirst (hsecond y hy)) (by norm_num))
    · rw [ite_eq_right hy]
      exact mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg hA (hV y)) (mul_nonneg hB (hd y)))
  have havg : prior.expect (fun y => if good y then err y else 0) ≤
      prior.expect (fun y => 4 * (A * V y + B * d y)) := by
    unfold FinDist.expect
    exact Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hpoint y) (prior.nonneg y)
  have hlinear : prior.expect (fun y => 4 * (A * V y + B * d y)) =
      4 * (A * prior.expect (fun y => V y) +
        B * prior.expect (fun y => d y)) := by
    simp only [expect_const_mul, expect_add]
  have hEV : prior.expect (fun y => V y) ≤ Q := by
    calc
      prior.expect (fun y => V y) ≤ prior.expect (fun y => S y) := by
        unfold FinDist.expect
        exact Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hD y)) (prior.nonneg y)
      _ ≤ Q := hbudget
  have hcard : (Fintype.card (Fin (2 ^ n)) : ℝ) = (2 : ℝ) ^ n := by
    simp
  have hsqrt : Real.sqrt (((2 : ℝ) ^ n)⁻¹ *
      (Fintype.card (Fin (2 ^ n)) : ℝ)) = 1 := by
    rw [hcard, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), Real.sqrt_one]
  have hp : ∀ z : Fin (2 ^ n), H.marginal.prob z ≤ ((2 : ℝ) ^ n)⁻¹ :=
    fun z => le_of_eq (hmarginal z)
  have hdExpr : (fun y => d y) =
      fun y => Finset.univ.sup' Finset.univ_nonempty
        (fun j => |(posterior y).expect (f j) - H.marginal.prob j|) := by
    funext y
    simp only [d, Δ, law, observe_expect, hfreq, hmarginal]
  have hEd : prior.expect (fun y => d y) ≤
      H.repetitionNumber i₀ / (M : ℝ) := by
    rw [hdExpr]
    have hC6 := HierarchicalSamples.chronological_prefix_mean_max_drift_le
      hH i₀ hM hfit (pmax := ((2 : ℝ) ^ n)⁻¹) (by positivity) hp
    dsimp only at hC6
    rw [hsqrt, mul_one] at hC6
    exact hC6
  change prior.expect (fun y => if good y then err y else 0) ≤
    4 * ((k : ℝ) * T * ((∑ j, (b j) ^ 2) / (2 : ℝ) ^ n *
        H.repetitionNumber i₀ / (M : ℝ)) +
      Real.sqrt ((k : ℝ) * T * ∑ j, (b j) ^ 2) *
        H.repetitionNumber i₀ / (M : ℝ))
  calc
    prior.expect (fun y => if good y then err y else 0) ≤
        prior.expect (fun y => 4 * (A * V y + B * d y)) := havg
    _ = 4 * (A * prior.expect (fun y => V y) +
        B * prior.expect (fun y => d y)) := hlinear
    _ ≤ 4 * (A * Q + B * (H.repetitionNumber i₀ / (M : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hEV hA)
          (mul_le_mul_of_nonneg_left hEd hB)) (by norm_num)
    _ = 4 * ((k : ℝ) * T * ((∑ j, (b j) ^ 2) / (2 : ℝ) ^ n *
          H.repetitionNumber i₀ / (M : ℝ)) +
        Real.sqrt ((k : ℝ) * T * ∑ j, (b j) ^ 2) *
          H.repetitionNumber i₀ / (M : ℝ)) := by
      simp only [A, B, Q, normb]
      ring

/-- The good-event mean of the seed-averaged phase-channel error for a future
window, conditioned on the actual chronological prefix, is bounded by the
repetition-scaled variance trace and prefix drift. -/
theorem HierarchicalSamples.chronological_seed_mean_phase_channel_le
    {A Ω : Type} {n k : ℕ} [Fintype A] [Fintype Ω] [Nonempty Ω]
    [Nonempty (Fin (2 ^ n))] {scales : List ℕ} {cycles start M : ℕ}
    (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (hH : LabelsReadable H)
    (i₀ : Fin scales.prod) (hM : 0 < M)
    (hfit : start + M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (X : Ω → SignCube (Fin (2 ^ n)))
    (hk : 0 < k) (hnk : n ≤ k) (hX : KWiseIndependent X (2 * k))
    (good : (Fin start → Fin (2 ^ n)) → Prop)
    (time : (Fin start → Fin (2 ^ n)) → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (hgood : ∀ y, good y → (time y) ^ 2 ≤ T) :
    let p := H.chronologicalStreamLaw cycles
    let hist := chronologicalPrefix
      (Nat.le_trans (Nat.le_add_right start M) hfit)
    let future := chronologicalWindow start M hfit
    let law (y : Fin start → Fin (2 ^ n)) :=
      observe (observationFiberLaw p hist y) future
    (observe p hist).expect (fun y => if good y then
      uniformMean (fun ω => (finiteDiamondNorm ((∑ w, ((law y).prob w : ℂ) •
        conjBranch (diagonalPhaseRecord (stateSketchPhasePayoff n b (X ω) (time y)) w)) -
        conjBranch (diagonal (fun u => phase
          (time y / Real.sqrt ((2 : ℝ) ^ n) *
            stateSketchSignedHadamard n b (X ω) u))))).toReal)
      else 0) ≤
      4 * ((k : ℝ) * T * ((∑ j, (b j) ^ 2) / (2 : ℝ) ^ n *
          H.repetitionNumber i₀ / (M : ℝ)) +
        Real.sqrt ((k : ℝ) * T * ∑ j, (b j) ^ 2) *
          H.repetitionNumber i₀ / (M : ℝ)) := by
  exact H.chronological_phase_error_budget_le (k := k) hH i₀ hM hfit b good time T hT hmarginal hgood
    (fun law t => uniformMean (fun ω => (finiteDiamondNorm ((∑ w, (law.prob w : ℂ) •
      conjBranch (diagonalPhaseRecord (stateSketchPhasePayoff n b (X ω) t) w)) -
      conjBranch (diagonal (fun u => phase
        (t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b (X ω) u))))).toReal))
    (fun law t => state_sketch_seed_mean_phase_channel n law b t X hk hnk hX)

end
end
end QuantumMachineLearning.Papers.MassiveData26
