module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedInertPhase

/-!

# Channel schedule of the actual sampled nested state sketch

Each source phase uses the window at its chronological index. The fixed
segments absorb the basis permutations determined by the original label.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.QsvtCore.QsVtMain (CPPStep cppCounts)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)

noncomputable section
@[expose] public section

variable {J : Type} [Fintype J] [DecidableEq J]

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Inner(" n ")" => (J × (Bool × (Bool × Data(n))))
local notation "Inert" => (J × (Bool × (J × Bool)))

/-- The phase matrix at a chronological query address, prior to its outer lift. -/
def sampledSineNestedWindowPrimitive {n M : ℕ}
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ) (window : ℕ → Fin M → Data(n))
    (out inn second : Bool) (j : ℕ) : Matrix (Inner(n)) (Inner(n)) ℂ :=
  sampledSineNestedIdealPrimitive
    (fun u => FinDist.avg (fun a => stateSketchPhasePayoff n b x time a u) (window j))
    out inn second j

/-- The original fixed CPP segments with the basis changes of each numbered
phase query absorbed into the adjoining segments. -/
def sampledSineNestedScheduledFixed {n W : ℕ}
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (inner outer : List (CPPStep J)) :
    Fin (sampledSineNestedRecordWidth inner * (cppCounts outer).1 + 1) →
      QuantumChannel ((2 * 2 ^ n) * W) ((2 * 2 ^ n) * W) :=
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let fixed := sampledSineNestedFixedChannels number hP hQ hPo hQo
  let tag := sampledSineNestedPhaseTagAt inner outer
  let σ q := sampledSineNestedPhaseRelabel (N := 2 ^ n) inert (tag q).2.1 (tag q).2.2
  let F := stateSketchFixedQuerySegments (sampledSineNestedSchedule fixed inner outer)
    (sampledSineNestedSchedule_queries fixed inner outer)
  stateSketchAbsorbQueryBasis F
    (fun q => stateSketchBasisPermutation (σ q).symm) (fun q => stateSketchBasisPermutation (σ q))

set_option maxHeartbeats 1000000 in
/-- The sampled matrix word, numbered once for its complete workspace, is
the fixed-segment schedule of the native window channels. -/
theorem sampledSineNested_sampled_word_scheduled_map {n M W : ℕ}
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ)
    (window : ℕ → Fin M → Data(n)) (inner outer : List (CPPStep J)) :
    let N := 2 ^ n
    let queries := sampledSineNestedRecordWidth inner * (cppCounts outer).1
    let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv N)
    let primitive := sampledSineNestedWindowPrimitive (J := J) b x time window
    let F := sampledSineNestedScheduledFixed inert hP hQ hPo hQo inner outer
    let tag := sampledSineNestedPhaseTagAt inner outer
    let raw (q : Fin queries) := stateSketchInertChannel W
      (stateSketchSampledControlledChannel b x
        (sampledSineNestedTime (tag q).1 (tag q).2.2 time) (window q))
    (run (sampledSineNestedChannels number hP hQ hPo hQo (primitive := primitive)
      (fun out inn second j => sampledSineNestedIdealPrimitive_unitary _ out inn second j)
      inner outer)).map =
      (stateSketchFixedQueryWord F raw).map := by
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let phase (out inn second : Bool) (j : ℕ) :=
    let σ := sampledSineNestedPhaseRelabel (N := 2 ^ n) inert inn second
    let T := stateSketchInertChannel W (stateSketchSampledControlledChannel b x
      (sampledSineNestedTime out second time) (window j))
    (stateSketchBasisPermutation σ).comp (T.comp (stateSketchBasisPermutation σ.symm))
  let primitive := sampledSineNestedWindowPrimitive (J := J) b x time window
  have hU : ∀ out inn second j, primitive out inn second j ∈ unitaryGroup (Inner(n)) ℂ :=
    fun out inn second j => sampledSineNestedIdealPrimitive_unitary _ out inn second j
  have hPhase (out inn second : Bool) (j : ℕ) :
      (phase out inn second j).map = conjBranch
        ((nestedSampledSineLift (J := J) (primitive out inn second j)).submatrix
          number.symm number.symm) :=
    (sampledSineNested_sampled_phase_fixed_map inert b x time (window j) out inn second j).symm
  dsimp only [sampledSineNestedScheduledFixed]
  rw [stateSketchFixedQueryWord_absorb_basis]
  exact sampledSineNestedChannels_scheduled_map number hP hQ hPo hQo hU phase inner outer
    (fun out inn second j _ => hPhase out inn second j)

private theorem stateSketch_full_window_expect {N : ℕ} [Nonempty (Fin N)] (f : Fin N → ℝ) :
    FinDist.avg f id = (uniformLaw (Fin N)).expect f := by
  change (∑ j, f j) / (N : ℝ) = (uniformLaw (Fin N)).expect f
  simp only [FinDist.expect, uniformLaw, Fintype.card_fin, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- A window containing each address exactly once realizes the reference
controlled channel, including coherences between its control values. -/
theorem stateSketchSampledControlledChannel_full_window {n : ℕ}
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ) :
    stateSketchSampledControlledChannel b x time id = stateSketchReferenceControlledChannel b x time := by
  unfold stateSketchSampledControlledChannel stateSketchReferenceControlledChannel
  congr 1
  funext i
  rw [state_sketch_controlled_mean_angle]
  unfold stateSketchControlledTargetAngle
  apply congrArg (fun f => controlledPhaseAngle f i)
  funext u
  rw [stateSketch_full_window_expect (fun j => stateSketchPhasePayoff n b x time j u),
    state_sketch_uniform_target]

set_option maxHeartbeats 1000000 in
/-- The ideal nested word uses the same original fixed segments and before
and after basis maps as the sampled word. -/
theorem sampledSineNested_reference_word_scheduled_map {n W : ℕ}
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ) (inner outer : List (CPPStep J)) :
    let N := 2 ^ n
    let queries := sampledSineNestedRecordWidth inner * (cppCounts outer).1
    let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv N)
    let a (u : Data(n)) := time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u
    let primitive := sampledSineNestedIdealPrimitive (J := J) a
    let F := sampledSineNestedScheduledFixed inert hP hQ hPo hQo inner outer
    let tag := sampledSineNestedPhaseTagAt inner outer
    let raw (q : Fin queries) := stateSketchInertChannel W
      (stateSketchReferenceControlledChannel b x (sampledSineNestedTime (tag q).1 (tag q).2.2 time))
    (run (sampledSineNestedChannels number hP hQ hPo hQo (primitive := primitive)
      (fun out inn second j => sampledSineNestedIdealPrimitive_unitary a out inn second j)
      inner outer)).map =
      (stateSketchFixedQueryWord F raw).map := by
  have hprimitive :
      sampledSineNestedWindowPrimitive (J := J) b x time (fun _ => id : ℕ → Data(n) → Data(n)) =
        sampledSineNestedIdealPrimitive
          (fun u => time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u) := by
    funext out inn second j
    unfold sampledSineNestedWindowPrimitive
    apply congrArg (fun a => sampledSineNestedIdealPrimitive a out inn second j)
    funext u
    rw [stateSketch_full_window_expect (fun j => stateSketchPhasePayoff n b x time j u),
      state_sketch_uniform_target]
  simpa only [hprimitive, stateSketchSampledControlledChannel_full_window] using
    (sampledSineNested_sampled_word_scheduled_map inert hP hQ hPo hQo b x time (fun _ => id : ℕ → Data(n) → Data(n)) inner outer)

end
end
end QuantumMachineLearning.Papers.MassiveData26
