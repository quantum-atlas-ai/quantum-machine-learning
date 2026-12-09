module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedNumberedWord
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledPhaseFiber

/-!

# The actual phase windows of the numbered nested word

Each phase query is the canonical signed controlled phase for its own sample
window, expressed in the primitive's active control basis.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor (phase)
open scoped BigOperators

noncomputable section
@[expose] public section

/-- A backward outer slot reverses the sign of its original phase. -/
def sampledSineNestedTime (out second : Bool) (time : ℝ) : ℝ :=
  if Bool.xor out second then time else -time

private theorem stateSketch_sampled_mean_signed_time {n M : ℕ}
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (time : ℝ)
    (w : Fin M → Fin (2 ^ n)) (out second : Bool) (u : Fin (2 ^ n)) :
    (if second then
      (if out then -FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w
        else FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w)
      else
        -(if out then -FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w
          else FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w)) =
      FinDist.avg (fun j => stateSketchPhasePayoff n b x
        (sampledSineNestedTime out second time) j u) w := by
  cases out <;> cases second <;>
    simp [sampledSineNestedTime, stateSketchPhasePayoff, FinDist.avg, Finset.sum_neg_distrib, neg_div]

/-- The sample-window primitive uses the actual scheduled controlled payoff,
with the signed interaction time and control basis selected by the label. -/
theorem sampledSineNested_sampled_phase {J : Type} [DecidableEq J] {n M : ℕ}
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (time : ℝ)
    (w : Fin M → Fin (2 ^ n)) (out inn second : Bool) (q : ℕ) :
    sampledSineNestedIdealPrimitive (J := J)
        (fun u => FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w) out inn second q =
      sampledSineCPPLift (J := J)
        (Matrix.reindex (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second).symm
          (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second).symm
          (diagonalPhaseRecord (stateSketchControlledPayoff n b x
            (sampledSineNestedTime out second time)) w)) := by
  rw [sampledSineNestedIdealPrimitive_eq_signed, sampledSineIdealPrimitive_eq_reindexedPhase,
    diagonalPhaseRecord_eq]
  have h : (fun i => FinDist.avg
      (fun j => stateSketchControlledPayoff n b x (sampledSineNestedTime out second time) j i) w) =
      controlledPhaseAngle (fun u => if second then
        (if out then -FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w
          else FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w)
        else -(if out then -FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w
          else FinDist.avg (fun j => stateSketchPhasePayoff n b x time j u) w)) := by
    funext i
    rw [state_sketch_controlled_mean_angle]
    apply congrArg (fun f => controlledPhaseAngle f i)
    funext u
    exact (stateSketch_sampled_mean_signed_time b x time w out second u).symm
  simp_rw [congrFun h]

/-- The same basis and signed time identify the ideal target used in the
window error comparison. -/
theorem sampledSineNested_reference_phase {J : Type} [DecidableEq J] {n : ℕ}
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (time : ℝ)
    (out inn second : Bool) (q : ℕ) :
    sampledSineNestedIdealPrimitive (J := J)
        (fun u => time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u) out inn second q =
      sampledSineCPPLift (J := J)
        (Matrix.reindex (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second).symm
          (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second).symm
          (diagonal fun i => phase
            (stateSketchControlledTargetAngle n b x (sampledSineNestedTime out second time) i))) := by
  rw [sampledSineNestedIdealPrimitive_eq_signed, sampledSineIdealPrimitive_eq_reindexedPhase]
  cases out <;> cases second <;> simp [sampledSineNestedTime, stateSketchControlledTargetAngle, neg_div, neg_mul]


end
end
end QuantumMachineLearning.Papers.MassiveData26
