module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalConditioning
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion
import Qatlib.Papers.Trainability23.VarianceScaling.Elementary
import Mathlib.Tactic.Ring

/-!
# Conditional variances in a state sketch

The average of the posterior variances is bounded by the unconditional
variance of the same statistic. This is the variance step in (353) of
arXiv:2604.07639v2, applied to the address frequencies of the actual window.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect observe_variance)
open Qatlib.Papers.QRegression21.MainResults.FinDist (expect_const_mul expect_finset_sum expect_sub)
open Qatlib.Papers.Trainability23.VarianceScaling.Elementary (var_moments)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The record variance splits into the mean of the posterior variances and
the variance of the posterior means, with exact observation weights. -/
theorem observation_fiber_total_variance {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (read : X → Y) (f : X → ℝ) :
    p.variance f =
      (observe p read).expect (fun y => (observationFiberLaw p read y).variance f) +
        (observe p read).variance (fun y => (observationFiberLaw p read y).expect f) := by
  let prior := observe p read
  let posterior := observationFiberLaw p read
  have hmix (g : X → ℝ) : prior.expect (fun y => (posterior y).expect g) = p.expect g := by
    rw [← finiteMixtureLaw_expect]
    exact congrArg (fun q : FinDist X => q.expect g) (observation_fiber_mixture p read)
  have hmoms {S : Type} [Fintype S] (q : FinDist S) (g : S → ℝ) :
      q.variance g = q.expect (fun x => (g x) ^ 2) - (q.expect g) ^ 2 :=
    var_moments q g
  change p.variance f =
    prior.expect (fun y => (posterior y).variance f) +
      prior.variance (fun y => (posterior y).expect f)
  simp only [hmoms]
  rw [expect_sub, hmix f, hmix (fun x => (f x) ^ 2)]
  ring

/-- In an actual selected window, the posterior variance of an empirical
frequency, averaged over any observed history, is bounded by the same
repetition estimate as the unconditional frequency variance. -/
theorem HierarchicalSamples.history_mean_frequency_variance_le
    {A Z W B : Type} [Fintype A] [Fintype Z] [Nonempty Z] [Fintype W] [Fintype B]
    {scales : List ℕ} {cycles M : ℕ} (H : HierarchicalSamples A Z scales)
    (i₀ : Fin scales.prod) (hM : 0 < M) (select : Fin M ↪ Fin cycles × Fin scales.prod)
    (p : FinDist W) (history : W → B) (future : W → (Fin M → Z))
    (hfuture : observe p future = H.windowLaw select) (z : Z) :
    (observe p history).expect (fun y => (observationFiberLaw p history y).variance
      (fun w => FinDist.avg (fun v => if v = z then 1 else 0) (future w))) ≤
      H.marginal.prob z * H.repetitionNumber i₀ / (M : ℝ) := by
  let frequency : (Fin M → Z) → ℝ := FinDist.avg (fun v => if v = z then 1 else 0)
  let f : W → ℝ := fun w => frequency (future w)
  calc
    _ ≤ p.variance f := by
      rw [observation_fiber_total_variance p history f]
      apply le_add_of_nonneg_right
      exact Finset.sum_nonneg fun y _ => mul_nonneg ((observe p history).nonneg y) (sq_nonneg _)
    _ = (H.windowLaw select).variance frequency := by rw [← hfuture, observe_variance]
    _ ≤ _ := H.window_frequency_variance_le i₀ hM select z

/-- The weighted mean of the conditional frequency variances plus the weighted
mean squared frequency drift is at most the unconditional frequency budget.
The drift is measured against the actual marginal of the window. -/
theorem HierarchicalSamples.history_weighted_frequency_budget_le
    {A Z W B : Type} [Fintype A] [Fintype Z] [Nonempty Z] [Fintype W] [Fintype B]
    {scales : List ℕ} {cycles M : ℕ} (H : HierarchicalSamples A Z scales)
    (i₀ : Fin scales.prod) (hM : 0 < M) (select : Fin M ↪ Fin cycles × Fin scales.prod)
    (p : FinDist W) (history : W → B) (future : W → (Fin M → Z))
    (hfuture : observe p future = H.windowLaw select) (b : Z → ℝ) :
    let f (z : Z) (w : W) := FinDist.avg (fun v => if v = z then 1 else 0) (future w)
    (observe p history).expect (fun y => ∑ z, (b z) ^ 2 *
      ((observationFiberLaw p history y).variance (f z) +
        ((observationFiberLaw p history y).expect (f z) - H.marginal.prob z) ^ 2)) ≤
      (∑ z, (b z) ^ 2 * H.marginal.prob z) * H.repetitionNumber i₀ / (M : ℝ) := by
  let freq (z : Z) : (Fin M → Z) → ℝ := FinDist.avg (fun v => if v = z then 1 else 0)
  let f (z : Z) (w : W) := freq z (future w)
  let prior := observe p history
  let posterior := observationFiberLaw p history
  have hmean (z : Z) : prior.expect (fun y => (posterior y).expect (f z)) = H.marginal.prob z := by
    rw [← finiteMixtureLaw_expect]
    change (finiteMixtureLaw (observe p history) (observationFiberLaw p history)).expect (f z) = _
    rw [observation_fiber_mixture]
    change p.expect (fun w => freq z (future w)) = _
    rw [← observe_expect p future, hfuture]
    exact H.window_frequency_expect hM select z
  have hpoint (z : Z) : prior.expect (fun y => (posterior y).variance (f z) +
        ((posterior y).expect (f z) - H.marginal.prob z) ^ 2) = p.variance (f z) := by
    rw [Qatlib.Papers.QRegression21.MainResults.FinDist.expect_add]
    rw [← hmean z]
    exact (observation_fiber_total_variance p history (f z)).symm
  change prior.expect (fun y => ∑ z, (b z) ^ 2 * ((posterior y).variance (f z) +
      ((posterior y).expect (f z) - H.marginal.prob z) ^ 2)) ≤ _
  simp only [expect_finset_sum, expect_const_mul, hpoint]
  calc
    _ ≤ ∑ z, (b z) ^ 2 * (H.marginal.prob z * H.repetitionNumber i₀ / (M : ℝ)) := by
      apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      change p.variance (fun w => freq z (future w)) ≤ _
      rw [← observe_variance p future, hfuture]
      exact H.window_frequency_variance_le i₀ hM select z
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun z _ => by ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
