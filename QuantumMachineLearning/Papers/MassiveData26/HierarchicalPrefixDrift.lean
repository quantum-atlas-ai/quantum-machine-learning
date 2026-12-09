module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalStreamSeparation
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion

/-!
# Conditional drift from the entire chronological prefix

This instantiates Lemma C.6 of arXiv:2604.07639v2 with the actual finite
refresh stream. The reference is the first sample in the future window.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26.HierarchicalSamples

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_expect observe_mass)
open Qatlib.Papers.QRegression21.MainResults.FinDist (expect_const_mul expect_finset_sum)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Select a consecutive window from the chronological record. -/
def chronologicalWindow {N : ℕ} (t M : ℕ) (h : t + M ≤ N)
    (w : Fin N → Z) (j : Fin M) : Z :=
  w ⟨t + j.val, by omega⟩

/-- The window read out from the full chronological record has the actual
law of the corresponding positions in the independent refresh blocks. -/
theorem chronological_window_law {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles t M : ℕ} (h : t + M ≤ cycles * scales.prod) :
    observe (H.chronologicalStreamLaw cycles) (chronologicalWindow t M h) =
      H.windowLaw (consecutivePositions t h) := by
  apply finiteLaw_ext_of_expect
  intro f
  simp only [observe_expect, chronologicalStreamLaw, windowLaw]
  rfl

/-- The expected maximum drift of the actual future-window frequencies
given the entire prefix is bounded by the repetition number as in C.6. -/
theorem chronological_prefix_mean_max_drift_le {scales : List ℕ} [Nonempty Z]
    {H : HierarchicalSamples A Z scales} (hH : LabelsReadable H) (i₀ : Fin scales.prod)
    {cycles t M : ℕ} (hM : 0 < M) (hfit : t + M ≤ cycles * scales.prod)
    {pmax : ℝ} (hpmax : 0 ≤ pmax) (hp : ∀ z : Z, H.marginal.prob z ≤ pmax) :
    let p := H.chronologicalStreamLaw cycles
    let history := chronologicalPrefix (Nat.le_trans (Nat.le_add_right t M) hfit)
    let future := chronologicalWindow t M hfit
    (observe p history).expect (fun y => Finset.univ.sup' Finset.univ_nonempty
      (fun z => |(observationFiberLaw p history y).expect
        (fun w => FinDist.avg (fun v => if v = z then 1 else 0) (future w)) -
          H.marginal.prob z|)) ≤
      H.repetitionNumber i₀ / (M : ℝ) * Real.sqrt (pmax * Fintype.card Z) := by
  let p := H.chronologicalStreamLaw cycles
  let N := cycles * scales.prod
  let ht : t ≤ N := Nat.le_trans (Nat.le_add_right t M) hfit
  let history := chronologicalPrefix (Z := Z) ht
  let future := chronologicalWindow (Z := Z) t M hfit
  let select : Fin M ↪ Fin cycles × Fin scales.prod := consecutivePositions t hfit
  let first : Fin M := ⟨0, hM⟩
  let i : Fin N := ⟨t, by dsimp [N]; omega⟩
  have href : (fun w => future w first) = fun w => w i := by
    funext w
    rfl
  have hfuture : observe p future = H.windowLaw select :=
    H.chronological_window_law hfit
  have hbase : observe p (fun w => w i) = H.marginal := by
    apply finiteLaw_ext_of_expect
    intro g
    rw [← href, observe_expect, ← observe_expect p future (fun w => g (w first)),
      hfuture, H.window_expect_coord]
  change (observe p history).expect _ ≤ _
  apply H.history_mean_max_drift_of_reference i₀ hM select first p history future hfuture
    _ hpmax hp
  intro y hy z
  rw [href]
  let q := observe (observationFiberLaw p history y) (fun w => w i)
  let stat (v : Z) : ℝ := if v = z then 1 else 0
  let freq (w : Fin N → Z) := FinDist.avg stat (future w)
  let refLaw (r : Z) := observationFiberLaw p (fun w => w i) r
  have hlin (law : FinDist (Fin N → Z)) :
      law.expect freq = ((M : ℝ)⁻¹) * ∑ j, law.expect (fun w => stat (future w j)) := by
    simp only [freq, FinDist.avg, div_eq_inv_mul, expect_const_mul, expect_finset_sum]
  have hcoord (j : Fin M) :
      (observationFiberLaw p history y).expect (fun w => stat (future w j)) =
        q.expect (fun r => (refLaw r).expect (fun w => stat (future w j))) := by
    let k : Fin N := ⟨t + j.val, by dsimp [N]; omega⟩
    have hj : i ≤ k := by
      change t ≤ t + j.val
      omega
    exact stream_prefix_coordinate_mean hH ht i k rfl hj y stat hy.ne'
  have haverage : (observationFiberLaw p history y).expect freq =
      q.expect (fun r => (refLaw r).expect freq) := by
    simp only [hlin, expect_const_mul, expect_finset_sum]
    apply congrArg (((M : ℝ)⁻¹) * ·)
    exact Finset.sum_congr rfl fun j _ => hcoord j
  change (observationFiberLaw p history y).expect freq = q.expect _
  rw [haverage]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : H.marginal.prob r = 0
  · have hz : q.prob r = 0 := by
      change (observe (observationFiberLaw p history y) (fun w => w i)).prob r = 0
      rw [observe_mass]
      apply Finset.sum_eq_zero
      intro w _
      by_cases hw : w i = r
      · rw [ite_eq_left hw]
        have hh := observation_fiber_weighted_prob p (fun w => w i) r w
        rw [hbase, hr, zero_mul, ite_eq_left hw] at hh
        have hpost := observation_fiber_weighted_prob p history y w
        rw [← hh] at hpost
        have hprod : (observe p history).prob y * (observationFiberLaw p history y).prob w = 0 := by
          simpa only [ite_self] using hpost
        exact (mul_eq_zero.mp hprod).resolve_left hy.ne'
      · rw [ite_eq_right hw]
    rw [hz, zero_mul, zero_mul]
  · congr 1
    have hr' : (observe p (fun w => w i)).prob r ≠ 0 := by rw [hbase]; exact hr
    change (observationFiberLaw p (fun w => w i) r).expect freq = H.referenceFrequency select first r z
    rw [observation_fiber_expect p (fun w => w i) r freq hr', hbase, referenceFrequency]
    have hf : (fun w => (if w i = r then (1 : ℝ) else 0) * freq w) =
        (fun w => (if w first = r then (1 : ℝ) else 0) * FinDist.avg stat w) ∘ future := by
      funext w
      have hw := congrFun href w
      simp only [Function.comp_apply, hw, freq]
    have hpull (g : (Fin M → Z) → ℝ) :
        p.expect (g ∘ future) = (observe p future).expect g :=
      (observe_expect p future g).symm
    rw [hf, hpull, hfuture]

end
end
end QuantumMachineLearning.Papers.MassiveData26.HierarchicalSamples
