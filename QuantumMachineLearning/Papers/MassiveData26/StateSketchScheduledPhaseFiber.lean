module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchSeededHistory
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchControlledPhase

/-!

# Channel mean on a chronological query window

The actual controlled phase uses the base samples to set its angle, the
retained seed for its signs, and the next chronological window as its record.
Conditioning as in D.17 gives exactly the window law used in the D.25 estimate.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.AdaptiveCP.BranchTrace
open HierarchicalSamples (chronologicalPrefix)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_mass)
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)

noncomputable section
@[expose] public section

/-- A channel that only uses a record readout is averaged using the
pushforward law of that readout. -/
theorem oracleChannelMean_observe_map {D : ℕ} {W X : Type}
    [Fintype W] [Fintype X] [DecidableEq X]
    (p : FinDist W) (read : W → X) (C : X → QuantumChannel D D) :
    (oracleChannelMean (observe p read) C).map = (oracleChannelMean p (fun w => C (read w))).map := by
  rw [oracleChannelMean_map, oracleChannelMean_map,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := read)
      (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro x _
  rw [observe_mass, Complex.ofReal_sum, Finset.sum_smul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hx : read w = x
  · simp only [hx, ite_true]
  · simp [hx]

/-- The actual controlled rotation channel from a window of samples. Negative
interaction time selects the inverse rotation. -/
def stateSketchSampledControlledChannel {n M : ℕ}
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (time : ℝ)
    (record : Fin M → Fin (2 ^ n)) : QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n) :=
  oracleAngleChannel (fun i => FinDist.avg (fun j => stateSketchControlledPayoff n b x time j i) record)

/-- The target controlled phase channel at the same signed interaction time. -/
def stateSketchReferenceControlledChannel {n : ℕ}
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (time : ℝ) :
    QuantumChannel (2 * 2 ^ n) (2 * 2 ^ n) :=
  oracleAngleChannel (stateSketchControlledTargetAngle n b x time)

/-- The diamond norm of the two actual channel maps is exactly the D.25
controlled phase error functional. -/
theorem stateSketch_sampled_controlled_channel_error {n M : ℕ}
    (p : FinDist (Fin M → Fin (2 ^ n))) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (time : ℝ) :
    Qatlib.Concepts.SchattenDiamond.DiamondNorm.finiteDiamondNorm
      ((oracleChannelMean p (stateSketchSampledControlledChannel b x time)).map -
        (stateSketchReferenceControlledChannel b x time).map) =
      stateSketchControlledPhaseError n p b x time := by
  rw [oracleChannelMean_map]
  simp only [stateSketchSampledControlledChannel, stateSketchReferenceControlledChannel,
    stateSketchControlledPhaseError, diagonalPhaseRecord_eq]
  rfl

set_option maxHeartbeats 700000 in
/-- The channel mean on a scheduled fiber is the mean over the next window
conditioned on the raw prefix. In this mean the seed and the base samples
are taken from the observed history. -/
theorem stateSketch_scheduled_window_channel_mean_map {D N Q M base : ℕ} {S Z : Type}
    [Fintype S] [DecidableEq S] [Fintype Z] [DecidableEq Z]
    (hfit : base + Q * M ≤ N) (q : Fin Q) (seed : FinDist S) (p : FinDist (Fin N → Z))
    (s : S) (history : Fin (base + q.val * M) → Z) (hs : 0 < seed.prob s)
    (C : S → (Fin base → Z) → (Fin M → Z) → QuantumChannel D D) :
    let hp : base + q.val * M ≤ N :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right M q.isLt.le) base).trans hfit
    let hbase : base ≤ base + q.val * M := Nat.le_add_right _ _
    let hist := chronologicalPrefix (Z := Z) hp
    let window := stateSketchScheduledWindow hfit q
    0 < (observe p hist).prob history →
      (oracleChannelMean (observationFiberLaw (seed.independentPair p)
        (stateSketchScheduledObservation (M := M) (base := base) q)
        (s, stateSketchPadPrefix hp history))
        (fun sw => C sw.1 (chronologicalPrefix (hbase.trans hp) sw.2) (window sw.2))).map =
      (oracleChannelMean (observe (observationFiberLaw p hist history) window)
        (C s (chronologicalPrefix hbase history))).map := by
  let hp : base + q.val * M ≤ N :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right M q.isLt.le) base).trans hfit
  let hbase : base ≤ base + q.val * M := Nat.le_add_right _ _
  let hist := chronologicalPrefix (Z := Z) hp
  let window := stateSketchScheduledWindow (Z := Z) hfit q
  let law := observationFiberLaw p hist history
  dsimp only
  intro hh
  rw [oracleChannelMean_observe_map, oracleChannelMean_map, oracleChannelMean_map,
    Fintype.sum_prod_type]
  simp_rw [stateSketch_scheduled_observation_fiber_prob hfit q seed p s history hs _ _ hh]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases hw : law.prob w = 0
    · simp [law, hist] at hw ⊢
      rw [hw]
      simp
    have hread : hist w = history := by
      by_contra hne
      have hweighted := observation_fiber_weighted_prob p hist history w
      rw [ite_eq_right hne] at hweighted
      exact (mul_ne_zero hh.ne' hw) hweighted
    have hpre : chronologicalPrefix (hbase.trans hp) w = chronologicalPrefix hbase history := by
      rw [← hread]
      rfl
    simp [hpre]
  · intro t _ ht
    simp [ht]
  · simp

end
end
end QuantumMachineLearning.Papers.MassiveData26
