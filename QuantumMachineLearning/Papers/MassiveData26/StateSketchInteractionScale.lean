module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchControlledPhase
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sample budget for the controlled phase oracle

The measured norm scale determines the interaction time in (329).
The good-history bound and the deterministic sample count then imply
the finite phase-oracle guarantee (369).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The D.25 interaction time with its zero-estimate convention. -/
def stateSketchInteractionTime (n : ℕ) (B ell : ℝ) : ℝ :=
  if B = 0 then 0 else (2 : ℝ) ^ n / Real.sqrt (4 * B * ell)

/-- A norm estimate of at least half the true squared norm bounds the
squared interaction time in (365). -/
theorem state_sketch_interaction_time_sq_le {n : ℕ} {B s ell : ℝ}
    (hs : 0 < s) (hell : 0 < ell) (hB : s / 2 ≤ B) :
    stateSketchInteractionTime n B ell ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 / (2 * s * ell) := by
  have hBpos : 0 < B := by linarith
  have hden : (2 : ℝ) * s * ell ≤ 4 * B * ell :=
    mul_le_mul_of_nonneg_right (by linarith) hell.le
  have hpositive : 0 < 4 * B * ell := by positivity
  rw [stateSketchInteractionTime, ite_eq_right hBpos.ne', div_pow, Real.sq_sqrt hpositive.le]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden

/-- The variance and drift coefficients together cost at most six times the
sketch dimension, for the choice of interaction time in (329). -/
theorem state_sketch_scalar_budget_le {n k : ℕ} {R T s ell M : ℝ}
    (hR : 0 ≤ R) (hM : 0 < M) (hT : 0 ≤ T) (hs : 0 < s) (hell : 0 < ell)
    (hk : (k : ℝ) ≤ ell) (hbudget : T ≤ ((2 : ℝ) ^ n) ^ 2 / (2 * s * ell)) :
    4 * ((k : ℝ) * T * (s / (2 : ℝ) ^ n * R / M) +
        Real.sqrt ((k : ℝ) * T * s) * R / M) ≤ 6 * R * (2 : ℝ) ^ n / M := by
  let N : ℝ := (2 : ℝ) ^ n
  have hN : 0 < N := by dsimp [N]; positivity
  have hbudget' : T * (2 * s * ell) ≤ N ^ 2 :=
    (le_div_iff₀ (by positivity)).mp hbudget
  have hkt : (k : ℝ) * T * s ≤ N ^ 2 / 2 := by
    have hle : (k : ℝ) * T * s ≤ ell * T * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hT) hs.le
    apply hle.trans
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      ell * T * s * 2 = T * (2 * s * ell) := by ring
      _ ≤ N ^ 2 := hbudget'
  have hsqrt : Real.sqrt ((k : ℝ) * T * s) ≤ N :=
    (Real.sqrt_le_sqrt (hkt.trans (div_le_self (sq_nonneg N) (by norm_num)))).trans_eq
      (Real.sqrt_sq hN.le)
  have hfirst : (k : ℝ) * T * (s / N * R / M) ≤ N / 2 * (R / M) := by
    calc
      _ = ((k : ℝ) * T * s / N) * (R / M) := by ring
      _ ≤ ((N ^ 2 / 2) / N) * (R / M) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hkt hN.le) (div_nonneg hR hM.le)
      _ = _ := by field_simp [hN.ne']
  have hsecond : Real.sqrt ((k : ℝ) * T * s) * R / M ≤ N * (R / M) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hsqrt (div_nonneg hR hM.le)
  calc
    _ ≤ 4 * (N / 2 * (R / M) + N * (R / M)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num)
    _ = _ := by change _ = 6 * R * N / M; ring

/-- The sample budget from the actual preprocessing window applies to either
sign of the interaction time and to any phase implementation with the seed
averaged variance and drift bound. -/
theorem HierarchicalSamples.chronological_phase_sample_budget_with_sign
    {A : Type} {n k : ℕ} [Fintype A]
    [Nonempty (Fin (2 ^ n))] {scales : List ℕ} {cycles preStart preM start M : ℕ}
    (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (hH : LabelsReadable H)
    (i₀ : Fin scales.prod) (hM : 0 < M)
    (hpre : preStart + preM ≤ start) (hfit : start + M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (sign : ℝ) (hsign : sign ^ 2 = 1)
    (error : FinDist (Fin M → Fin (2 ^ n)) → ℝ → ℝ)
    (herror : ∀ (law : FinDist (Fin M → Fin (2 ^ n))) (time : ℝ),
      let Δ (j : Fin (2 ^ n)) :=
        law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹
      error law time ≤
        4 * (((k : ℝ) * (time ^ 2 * ∑ j, b j ^ 2 * law.variance (fun w => stateSketchFrequency w j))) +
          Real.sqrt ((k : ℝ) * (time ^ 2 * ∑ j, b j ^ 2 * Δ j ^ 2)))) :
    let p := H.chronologicalStreamLaw cycles
    let hist := chronologicalPrefix (Nat.le_trans (Nat.le_add_right start M) hfit)
    let future := chronologicalWindow start M hfit
    let law (y : Fin start → Fin (2 ^ n)) := observe (observationFiberLaw p hist y) future
    let B (y : Fin start → Fin (2 ^ n)) :=
      stateSketchSquaredNormEstimate b (chronologicalWindow preStart preM hpre y)
    let s : ℝ := ∑ j, b j ^ 2
    let good (y : Fin start → Fin (2 ^ n)) := s / 2 ≤ B y ∧ B y ≤ 3 * s / 2
    let time (y : Fin start → Fin (2 ^ n)) := sign * stateSketchInteractionTime n (B y) ell
    (observe p hist).expect (fun y => if good y then error (law y) (time y) else 0) ≤ ε := by
  let B (y : Fin start → Fin (2 ^ n)) :=
    stateSketchSquaredNormEstimate b (chronologicalWindow preStart preM hpre y)
  let s : ℝ := ∑ j, b j ^ 2
  let good (y : Fin start → Fin (2 ^ n)) := s / 2 ≤ B y ∧ B y ≤ 3 * s / 2
  let time (y : Fin start → Fin (2 ^ n)) := sign * stateSketchInteractionTime n (B y) ell
  let T := ((2 : ℝ) ^ n) ^ 2 / (2 * s * ell)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have htime (y : Fin start → Fin (2 ^ n)) (hy : good y) : (time y) ^ 2 ≤ T := by
    simpa only [time, mul_pow, hsign, one_mul] using
      state_sketch_interaction_time_sq_le (n := n) hb hell hy.1
  have hphase := H.chronological_phase_error_budget_le (k := k) hH i₀ hM hfit b good time T hT
    hmarginal htime error herror
  have hscale := state_sketch_scalar_budget_le (n := n) (k := k)
    (H.repetition_number_nonneg i₀) (Nat.cast_pos.mpr hM) hT hb hell hOrder (le_refl T)
  have hε' : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM)]
    simpa only [mul_comm ε (M : ℝ)] using (div_le_iff₀ hε).mp hcount
  simpa only [good, time, s, B] using hphase.trans (hscale.trans hε')

/-- A chronological preprocessing window fixes the norm estimate for the
following controlled phase query. On successful histories the deterministic
block length meets the requested diamond-error budget. -/
theorem HierarchicalSamples.chronological_controlled_phase_sample_budget
    {A Ω : Type} {n k : ℕ} [Fintype A] [Fintype Ω] [Nonempty Ω]
    [Nonempty (Fin (2 ^ n))] {scales : List ℕ} {cycles preStart preM start M : ℕ}
    (H : HierarchicalSamples A (Fin (2 ^ n)) scales) (hH : LabelsReadable H)
    (i₀ : Fin scales.prod) (hM : 0 < M)
    (hpre : preStart + preM ≤ start) (hfit : start + M ≤ cycles * scales.prod)
    (b : Fin (2 ^ n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : Ω → SignCube (Fin (2 ^ n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ)) :
    let p := H.chronologicalStreamLaw cycles
    let hist := chronologicalPrefix (Nat.le_trans (Nat.le_add_right start M) hfit)
    let future := chronologicalWindow start M hfit
    let law (y : Fin start → Fin (2 ^ n)) := observe (observationFiberLaw p hist y) future
    let B (y : Fin start → Fin (2 ^ n)) :=
      stateSketchSquaredNormEstimate b (chronologicalWindow preStart preM hpre y)
    let s : ℝ := ∑ j, b j ^ 2
    let good (y : Fin start → Fin (2 ^ n)) := s / 2 ≤ B y ∧ B y ≤ 3 * s / 2
    let time (y : Fin start → Fin (2 ^ n)) := stateSketchInteractionTime n (B y) ell
    (observe p hist).expect (fun y => if good y then
      uniformMean (fun ω => (stateSketchControlledPhaseError n (law y) b (X ω) (time y)).toReal)
      else 0) ≤ ε := by
  simpa only [one_mul] using
    H.chronological_phase_sample_budget_with_sign hH i₀ hM hpre hfit b hb hmarginal ell ε hell
      hOrder hε hcount 1 (by norm_num)
      (fun law time => uniformMean (fun ω => (stateSketchControlledPhaseError n law b (X ω) time).toReal))
      (fun law time => state_sketch_seed_mean_controlled_phase_channel n law b time X hk hnk hX)

end
end
end QuantumMachineLearning.Papers.MassiveData26
