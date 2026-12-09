module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledHybrid

/-!

# Conditioning on the retained seed and data prefix

In the state-sketch protocol, the seed is independent of the raw data stream.
Observing the seed along with the data prefix leaves the same conditional law
on later samples. Taking the seed average inside the history average gives
the same expectation as using the joint observation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open HierarchicalSamples (chronologicalPrefix)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect observe_mass)

noncomputable section
@[expose] public section

/-- Observing the independent seed and a record statistic gives the product
of the seed law and the law of the statistic. -/
theorem stateSketch_seeded_observation_prob {S W H : Type}
    [Fintype S] [Fintype W] [Fintype H]
    (seed : FinDist S) (p : FinDist W) (stat : W → H) (s : S) (h : H) :
    (observe (seed.independentPair p) (fun sw => (sw.1, stat sw.2))).prob (s, h) =
      seed.prob s * (observe p stat).prob h := by
  classical
  rw [observe_mass, observe_mass, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : stat w = h <;> simp [hw, FinDist.independentPair]
  · intro t _ hts
    simp [hts]
  · simp

/-- Conditional record weights under a retained seed are its deterministic
value paired with the original data posterior. -/
theorem stateSketch_seeded_observation_fiber_prob {S W H : Type}
    [Fintype S] [DecidableEq S] [Fintype W] [Fintype H]
    (seed : FinDist S) (p : FinDist W) (stat : W → H) (s : S) (h : H)
    (hs : 0 < seed.prob s) (hh : 0 < (observe p stat).prob h) (t : S) (w : W) :
    (observationFiberLaw (seed.independentPair p) (fun sw => (sw.1, stat sw.2)) (s, h)).prob (t, w) =
      if t = s then (observationFiberLaw p stat h).prob w else 0 := by
  classical
  have ht := observation_fiber_weighted_prob (seed.independentPair p)
    (fun sw => (sw.1, stat sw.2)) (s, h) (t, w)
  rw [stateSketch_seeded_observation_prob] at ht
  have hp := observation_fiber_weighted_prob p stat h w
  apply mul_left_cancel₀ (mul_pos hs hh).ne'
  rw [ht]
  by_cases hts : t = s
  · subst t
    simp only [Prod.mk.injEq, true_and, ite_true, FinDist.independentPair]
    rw [mul_assoc, hp]
    split <;> simp
  · simp [hts]

/-- Averaging a bound on retained seeds and data histories uses the exact
product weights, including histories of probability zero. -/
theorem stateSketch_seeded_observation_expect {S W H : Type}
    [Fintype S] [Fintype W] [Fintype H]
    (seed : FinDist S) (p : FinDist W) (stat : W → H) (f : S → H → ℝ) :
    (observe (seed.independentPair p) (fun sw => (sw.1, stat sw.2))).expect (fun sh => f sh.1 sh.2) =
      (observe p stat).expect (fun h => seed.expect (fun s => f s h)) := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [stateSketch_seeded_observation_prob]
  ring

private theorem observation_fiber_of_injective_readout {W H Y : Type}
    [Fintype W] [Fintype H] [Fintype Y] (p : FinDist W) (stat : W → H)
    (encode : H → Y) (hinj : Function.Injective encode) (h : H) :
    observationFiberLaw p (fun w => encode (stat w)) (encode h) = observationFiberLaw p stat h := by
  classical
  have hm : (observe p (fun w => encode (stat w))).prob (encode h) = (observe p stat).prob h := by
    rw [observe_mass, observe_mass]
    simp only [hinj.eq_iff]
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro w
  by_cases hz : (observe p stat).prob h = 0
  · simp only [observationFiberLaw, hm, hz, dite_true]
  · apply mul_left_cancel₀ hz
    rw [← hm, observation_fiber_weighted_prob, hm, observation_fiber_weighted_prob]
    simp only [hinj.eq_iff]

/-- Encode the exact visible prefix in the observation mask used by D.17. -/
def stateSketchPadPrefix {Z : Type} {N start : ℕ} (_hfit : start ≤ N)
    (history : Fin start → Z) : Fin N → Option Z :=
  fun i => if hi : i.val < start then some (history ⟨i.val, hi⟩) else none

private theorem stateSketchPadPrefix_injective {Z : Type} {N start : ℕ} (hfit : start ≤ N) :
    Function.Injective (stateSketchPadPrefix (Z := Z) hfit) := by
  intro x y h
  funext i
  have he := congrFun h (i.castLE hfit)
  simpa [stateSketchPadPrefix, i.isLt] using he


private theorem stateSketchScheduledObservation_apply_prefix {S Z : Type} {N base Q M : ℕ}
    (q : Fin Q) (hp : base + q.val * M ≤ N) (sw : S × (Fin N → Z)) :
    stateSketchScheduledObservation (M := M) (base := base) q sw =
      (sw.1, stateSketchPadPrefix hp (chronologicalPrefix hp sw.2)) := by
  apply Prod.ext rfl
  funext i
  rfl

/-- The conditional law used by the scheduled channel hybrid is the same raw
record law that enters the local phase estimates, with the seed held fixed. -/
theorem stateSketch_scheduled_observation_fiber_prob {S Z : Type}
    [Fintype S] [DecidableEq S] [Fintype Z] {N base Q M : ℕ}
    (hfit : base + Q * M ≤ N) (q : Fin Q)
    (seed : FinDist S) (p : FinDist (Fin N → Z)) (s : S)
    (h : Fin (base + q.val * M) → Z) (hs : 0 < seed.prob s) (t : S) (w : Fin N → Z) :
    let hp : base + q.val * M ≤ N :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right M q.isLt.le) base).trans hfit
    let read := chronologicalPrefix (Z := Z) hp
    0 < (observe p read).prob h →
      (observationFiberLaw (seed.independentPair p)
        (stateSketchScheduledObservation (M := M) (base := base) q)
        (s, stateSketchPadPrefix hp h)).prob (t, w) =
        if t = s then (observationFiberLaw p read h).prob w else 0 := by
  dsimp only
  intro hh
  let hp : base + q.val * M ≤ N :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right M q.isLt.le) base).trans hfit
  let read := chronologicalPrefix (Z := Z) hp
  let stat (sw : S × (Fin N → Z)) := (sw.1, read sw.2)
  let encode (sh : S × (Fin (base + q.val * M) → Z)) := (sh.1, stateSketchPadPrefix hp sh.2)
  have hencode : Function.Injective encode := by
    intro xy zw he
    have hf := congrArg (fun v : S × (Fin N → Option Z) => v.1) he
    have hs := congrArg (fun v : S × (Fin N → Option Z) => v.2) he
    exact Prod.ext hf (stateSketchPadPrefix_injective hp hs)
  have heq : (fun sw => encode (stat sw)) = stateSketchScheduledObservation (M := M) (base := base) q := by
    funext sw
    exact (stateSketchScheduledObservation_apply_prefix q hp sw).symm
  have hf := observation_fiber_of_injective_readout (seed.independentPair p) stat encode hencode (s, h)
  rw [heq] at hf
  rw [show (s, stateSketchPadPrefix hp h) = encode (s, h) from rfl, hf]
  exact stateSketch_seeded_observation_fiber_prob seed p read s h hs hh t w

/-- Expected error in the scheduled hybrid can be calculated by first
averaging over the independent seed, then over unpadded data prefixes. -/
theorem stateSketch_scheduled_observation_expect {S Z : Type} [Fintype S] [Fintype Z]
    {N base Q M : ℕ} (q : Fin Q) (hp : base + q.val * M ≤ N)
    (seed : FinDist S) (p : FinDist (Fin N → Z)) (f : S × (Fin N → Option Z) → ℝ) :
    (observe (seed.independentPair p)
      (stateSketchScheduledObservation (M := M) (base := base) q)).expect f =
    (observe p (chronologicalPrefix hp)).expect
      (fun h => seed.expect (fun s => f (s, stateSketchPadPrefix hp h))) := by
  classical
  calc
    _ = (seed.independentPair p).expect
      (fun sw => f (stateSketchScheduledObservation (M := M) (base := base) q sw)) :=
        observe_expect _ _ _
    _ = (seed.independentPair p).expect
      (fun sw => f (sw.1, stateSketchPadPrefix hp (chronologicalPrefix hp sw.2))) := by
        exact congrArg (fun g => (seed.independentPair p).expect g)
          (funext fun sw => congrArg f (stateSketchScheduledObservation_apply_prefix q hp sw))
    _ = _ := by
      rw [← stateSketch_seeded_observation_expect seed p (chronologicalPrefix hp)
        (fun s h => f (s, stateSketchPadPrefix hp h))]
      exact (observe_expect (seed.independentPair p)
        (fun sw => (sw.1, chronologicalPrefix hp sw.2))
        (fun sh => f (sh.1, stateSketchPadPrefix hp sh.2))).symm

end
end
end QuantumMachineLearning.Papers.MassiveData26
