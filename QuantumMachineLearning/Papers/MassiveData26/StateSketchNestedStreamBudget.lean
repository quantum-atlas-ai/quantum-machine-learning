module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedWindowChannels
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledPhaseBudget

/-!

# Sampled error of the numbered nested CPP circuit

The chronological windows of the numbered source circuit are drawn from one
hierarchical sample stream. The comparison also allows a common abort channel
on records whose norm estimate is outside the normalization window.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open HierarchicalSamples (chronologicalPrefix)
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open Qatlib.Concepts.QsvtCore.QsVtMain (CPPStep cppCounts cppEvaluate cppCompile sourceRealFamily sourceRealWord)
open Qatlib.Concepts.RawChannelWord.CptpWordBound (run)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private theorem oracleChannelMean_sub_congr {D : ℕ} {Z : Type} [Fintype Z]
    (p : FinDist Z) (A R A' R' : Z → QuantumChannel D D)
    (h : ∀ z, (A z).map - (R z).map = (A' z).map - (R' z).map) :
    (oracleChannelMean p A).map - (oracleChannelMean p R).map =
      (oracleChannelMean p A').map - (oracleChannelMean p R').map := by
  simp only [oracleChannelMean_map, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = (p.prob z : ℂ) • ((A z).map - (R z).map) := (smul_sub _ _ _).symm
    _ = (p.prob z : ℂ) • ((A' z).map - (R' z).map) := by rw [h z]
    _ = _ := smul_sub _ _ _

variable {J : Type} [Fintype J] [DecidableEq J]

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Inner(" n ")" => (J × (Bool × (Bool × Data(n))))
local notation "Inert" => (J × (Bool × (J × Bool)))
local notation "Queries(" inner "," outer ")" => (sampledSineNestedRecordWidth inner * Prod.fst (cppCounts outer))
local notation "Dimension(" n "," W ")" => ((2 * 2 ^ n) * W)

/-- On the source circuit, a query index outside the compiled word can be
assigned an arbitrary window. Every source query is in range. -/
def sampledSineNestedStreamWindows {N base Q M n : ℕ}
    (hfit : base + Q * M ≤ N) (record : Fin N → Data(n)) (j : ℕ) : Fin M → Data(n) :=
  if h : j < Q then stateSketchScheduledWindow hfit ⟨j, h⟩ record else fun _ => 0

/-- Execute the sampled nested CPP gates on the full numbered work space. -/
def sampledSineNestedSampledCircuit {n W M : ℕ}
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ)
    (window : ℕ → Fin M → Data(n)) (inner outer : List (CPPStep J)) :
    QuantumChannel (Dimension(n,W)) (Dimension(n,W)) :=
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let primitive := sampledSineNestedWindowPrimitive (J := J) b x time window
  run (sampledSineNestedChannels number hP hQ hPo hQo (primitive := primitive)
    (fun out inn second j => sampledSineNestedIdealPrimitive_unitary _ out inn second j) inner outer)

/-- Execute the reference nested CPP gates with the same numbered work space. -/
def sampledSineNestedReferenceCircuit {n W : ℕ}
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ) (inner outer : List (CPPStep J)) :
    QuantumChannel (Dimension(n,W)) (Dimension(n,W)) :=
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let a (u : Data(n)) := time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u
  run (sampledSineNestedChannels number hP hQ hPo hQo
    (primitive := sampledSineNestedIdealPrimitive (J := J) a)
    (fun out inn second j => sampledSineNestedIdealPrimitive_unitary a out inn second j)
    inner outer)

/-- The reference channels implement the actual two ideal CPP evaluations
on the same numbered work space. -/
theorem sampledSineNestedReferenceCircuit_map {n W : ℕ}
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ) (inner outer : List (CPPStep J)) :
    let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
    let a (u : Data(n)) := time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u
    let U := cppEvaluate (cppEvaluate (select (stateSketchSineSelection a)) P Q inner)
      Pouter Qouter outer
    (sampledSineNestedReferenceCircuit inert hP hQ hPo hQo b x time inner outer).map =
      conjBranch (U.submatrix number.symm number.symm) := by
  dsimp only [sampledSineNestedReferenceCircuit]
  rw [sampledSineNestedChannels_run_map, sampledSineNestedEvaluate_ideal]

/-- At the odd degrees of state preparation, the reference circuit is
the same nested real QSVT word used in the deterministic approximation. -/
theorem sampledSineNestedReferenceCircuit_source_word {n W : ℕ}
    (inert : (Bool × (Bool × (Bool × Bool))) ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Bool × (Bool × (Bool × Data(n))))
      (Bool × (Bool × (Bool × Data(n)))) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (time : ℝ) (φ ψ : List ℝ)
    (hφ : φ.length % 2 = 1) (hψ : ψ.length % 2 = 1) :
    let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
    let a (u : Data(n)) := time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u
    let U := sourceRealWord (sourceRealWord (select (stateSketchSineSelection a)) P Q φ)
      Pouter Qouter ψ
    (sampledSineNestedReferenceCircuit inert hP hQ hPo hQo b x time
      (cppCompile (sourceRealFamily φ)) (cppCompile (sourceRealFamily ψ))).map =
      conjBranch (U.submatrix number.symm number.symm) := by
  rw [sampledSineNestedReferenceCircuit_map]
  simp only [sourceRealWord, ite_eq_left hφ, ite_eq_left hψ]

set_option maxHeartbeats 2000000 in
private theorem stateSketch_nested_stream_budget_core
    {A S : Type} {n k M base cycles W : ℕ} [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Data(n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (inner outer : List (CPPStep J))
    (hfit : base + Queries(inner,outer) * M ≤ cycles * scales.prod)
    (b : Data(n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Data(n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (finish : S → QuantumChannel (Dimension(n,W)) (Dimension(n,W)))
    (fallback : S × (Fin (cycles * scales.prod) → Data(n)) →
      QuantumChannel (Dimension(n,W)) (Dimension(n,W))) :
    let hbase : base ≤ cycles * scales.prod := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B (sw : S × (Fin (cycles * scales.prod) → Data(n))) :=
      stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good sw := normSq / 2 ≤ B sw ∧ B sw ≤ 3 * normSq / 2
    let time sw := stateSketchInteractionTime n (B sw) ell
    let actual sw := if good sw then
      (finish sw.1).comp (sampledSineNestedSampledCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
        (sampledSineNestedStreamWindows hfit sw.2) inner outer) else fallback sw
    let ref sw := if good sw then
      (finish sw.1).comp (sampledSineNestedReferenceCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
        inner outer) else fallback sw
    let retained := stateSketchRetainedObservation (S := S) (Z := Data(n)) hbase
    finiteDiamondNorm ((oracleChannelMean p actual).map - (oracleChannelMean p ref).map) ≤
      ENNReal.ofReal (((Queries(inner,outer) : ℕ) : ℝ) * ε) ∧
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g) actual).map -
          (oracleChannelMean (observationFiberLaw p retained g) ref).map) ≤
      ENNReal.ofReal (((Queries(inner,outer) : ℕ) : ℝ) * ε) := by
  let N := cycles * scales.prod
  let hbase : base ≤ N := by omega
  let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
  let Record := S × (Fin N → Data(n))
  let B (sw : Record) := stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
  let normSq : ℝ := ∑ j, b j ^ 2
  let good (sw : Record) := normSq / 2 ≤ B sw ∧ B sw ≤ 3 * normSq / 2
  let time (sw : Record) := stateSketchInteractionTime n (B sw) ell
  let actual (sw : Record) := if good sw then
    (finish sw.1).comp (sampledSineNestedSampledCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
      (sampledSineNestedStreamWindows hfit sw.2) inner outer) else fallback sw
  let ref (sw : Record) := if good sw then
    (finish sw.1).comp (sampledSineNestedReferenceCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
      inner outer) else fallback sw
  let F := sampledSineNestedScheduledFixed inert hP hQ hPo hQo inner outer
  let finished (s : S) := stateSketchFinishFixedSegments F (finish s)
  let tag := sampledSineNestedPhaseTagAt inner outer
  let sign (q : Fin (Queries(inner,outer))) : ℝ :=
    if Bool.xor (tag q).1 (tag q).2.2 then 1 else -1
  have hsign (q : Fin (Queries(inner,outer))) : (sign q) ^ 2 = 1 := by
    dsimp only [sign]
    split <;> norm_num
  have htime (sw : Record) (q : Fin (Queries(inner,outer))) :
      sampledSineNestedTime (tag q).1 (tag q).2.2 (time sw) = sign q * time sw := by
    simp only [sampledSineNestedTime, sign]
    split <;> simp
  let A (q : Fin (Queries(inner,outer))) (sw : Record) :=
    stateSketchInertChannel W (if good sw then
      stateSketchSampledControlledChannel b (X sw.1) (sign q * time sw)
        (stateSketchScheduledWindow hfit q sw.2) else QuantumChannel.id (2 * 2 ^ n))
  let R (q : Fin (Queries(inner,outer))) (sw : Record) :=
    stateSketchInertChannel W (if good sw then
      stateSketchReferenceControlledChannel b (X sw.1) (sign q * time sw)
      else QuantumChannel.id (2 * 2 ^ n))
  have hs := H.stateSketch_scheduled_inert_controlled_phase_budget hH i₀ hM hfit b hb X hk hnk hX
    hmarginal ell ε hell hOrder hε hcount sign hsign (fun s _ => finished s)
  change finiteDiamondNorm
    ((oracleChannelMean p (fun sw => stateSketchFixedQueryWord (finished sw.1) (fun q => A q sw))).map -
      (oracleChannelMean p (fun sw => stateSketchFixedQueryWord (finished sw.1) (fun q => R q sw))).map) ≤ _ at hs
  let retained := stateSketchRetainedObservation (S := S) (Z := Data(n)) hbase
  have hret := H.stateSketch_scheduled_inert_controlled_phase_retained_budget hH i₀ hM hfit
    b hb X hk hnk hX hmarginal ell ε hell hOrder hε hcount sign hsign (fun s _ => finished s)
  let As (sw : Record) := stateSketchFixedQueryWord (finished sw.1) (fun q => A q sw)
  let Rs (sw : Record) := stateSketchFixedQueryWord (finished sw.1) (fun q => R q sw)
  have hdiff (sw : Record) : (actual sw).map - (ref sw).map = (As sw).map - (Rs sw).map := by
    dsimp only [As, Rs]
    by_cases hg : good sw
    · have ha := sampledSineNested_sampled_word_scheduled_map inert hP hQ hPo hQo b (X sw.1) (time sw)
        (sampledSineNestedStreamWindows hfit sw.2) inner outer
      have hr := sampledSineNested_reference_word_scheduled_map inert hP hQ hPo hQo b (X sw.1) (time sw)
        inner outer
      simp only [actual, ref, A, R, ite_eq_left hg, sampledSineNestedSampledCircuit,
        sampledSineNestedReferenceCircuit, finished, stateSketchFixedQueryWord_finish, QuantumChannel.comp]
      rw [ha, hr]
      simp only [F, ← htime, sampledSineNestedStreamWindows, dite_eq_left (Fin.isLt _), Fin.eta]
      simp only [tag]
    · simp only [actual, ref, A, R, ite_eq_right hg, sub_self]
  constructor
  · exact (le_of_eq (congrArg finiteDiamondNorm
      (oracleChannelMean_sub_congr p actual ref As Rs hdiff))).trans hs
  · have hEq :
        (∑ g, ENNReal.ofReal ((observe p retained).prob g) *
          finiteDiamondNorm
            ((oracleChannelMean (observationFiberLaw p retained g) actual).map -
              (oracleChannelMean (observationFiberLaw p retained g) ref).map)) =
        ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
          finiteDiamondNorm
            ((oracleChannelMean (observationFiberLaw p retained g) As).map -
              (oracleChannelMean (observationFiberLaw p retained g) Rs).map) := by
      apply Finset.sum_congr rfl
      intro g _
      exact congrArg (fun T => ENNReal.ofReal ((observe p retained).prob g) * finiteDiamondNorm T)
        (oracleChannelMean_sub_congr (observationFiberLaw p retained g) actual ref As Rs hdiff)
    exact (le_of_eq hEq).trans hret

set_option maxHeartbeats 2000000 in
/-- The actual numbered sampled and reference circuits differ by at most the
number of phase calls times the single-window tolerance, after averaging over
the independent seed and the same correlated chronological stream. A shared
terminal channel may depend on the seed. -/
theorem HierarchicalSamples.stateSketch_nested_stream_diamond_le
    {A S : Type} {n k M base cycles W : ℕ} [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Data(n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (inner outer : List (CPPStep J))
    (hfit : base + Queries(inner,outer) * M ≤ cycles * scales.prod)
    (b : Data(n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Data(n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (finish : S → QuantumChannel (Dimension(n,W)) (Dimension(n,W)))
    (fallback : S × (Fin (cycles * scales.prod) → Data(n)) →
      QuantumChannel (Dimension(n,W)) (Dimension(n,W))) :
    let hbase : base ≤ cycles * scales.prod := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B (sw : S × (Fin (cycles * scales.prod) → Data(n))) :=
      stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good sw := normSq / 2 ≤ B sw ∧ B sw ≤ 3 * normSq / 2
    let time sw := stateSketchInteractionTime n (B sw) ell
    let actual sw := if good sw then
      (finish sw.1).comp (sampledSineNestedSampledCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
        (sampledSineNestedStreamWindows hfit sw.2) inner outer) else fallback sw
    let ref sw := if good sw then
      (finish sw.1).comp (sampledSineNestedReferenceCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
        inner outer) else fallback sw
    finiteDiamondNorm ((oracleChannelMean p actual).map - (oracleChannelMean p ref).map) ≤
      ENNReal.ofReal (((Queries(inner,outer) : ℕ) : ℝ) * ε) := by
  exact (stateSketch_nested_stream_budget_core
    H hH i₀ hM inert hP hQ hPo hQo inner outer hfit b hb X hk hnk hX hmarginal ell ε hell hOrder hε
    hcount finish fallback).1

/-- After conditioning on the observed preprocessing record, the actual
nested word obeys the same expected diamond error budget. -/
theorem HierarchicalSamples.stateSketch_nested_stream_retained_diamond_le
    {A S : Type} {n k M base cycles W : ℕ} [Fintype A] [Fintype S] [Nonempty S]
    {scales : List ℕ} (H : HierarchicalSamples A (Data(n)) scales)
    (hH : H.LabelsReadable) (i₀ : Fin scales.prod) (hM : 0 < M)
    (inert : Inert ≃ Fin W)
    {P Q : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ}
    {Pouter Qouter : Matrix (Inner(n)) (Inner(n)) ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q)
    (hPo : IsOrthogonalProjector Pouter) (hQo : IsOrthogonalProjector Qouter)
    (inner outer : List (CPPStep J))
    (hfit : base + Queries(inner,outer) * M ≤ cycles * scales.prod)
    (b : Data(n) → ℝ) (hb : 0 < ∑ j, b j ^ 2)
    (X : S → SignCube (Data(n))) (hk : 0 < k) (hnk : n ≤ k)
    (hX : KWiseIndependent X (2 * k))
    (hmarginal : ∀ j, H.marginal.prob j = ((2 : ℝ) ^ n)⁻¹)
    (ell ε : ℝ) (hell : 0 < ell) (hOrder : (k : ℝ) ≤ ell) (hε : 0 < ε)
    (hcount : 6 * H.repetitionNumber i₀ * (2 : ℝ) ^ n / ε ≤ (M : ℝ))
    (finish : S → QuantumChannel (Dimension(n,W)) (Dimension(n,W)))
    (fallback : S × (Fin (cycles * scales.prod) → Data(n)) →
      QuantumChannel (Dimension(n,W)) (Dimension(n,W))) :
    let hbase : base ≤ cycles * scales.prod := by omega
    let p := (uniformLaw S).independentPair (H.chronologicalStreamLaw cycles)
    let B (sw : S × (Fin (cycles * scales.prod) → Data(n))) :=
      stateSketchSquaredNormEstimate b (chronologicalPrefix hbase sw.2)
    let normSq : ℝ := ∑ j, b j ^ 2
    let good sw := normSq / 2 ≤ B sw ∧ B sw ≤ 3 * normSq / 2
    let time sw := stateSketchInteractionTime n (B sw) ell
    let actual sw := if good sw then
      (finish sw.1).comp (sampledSineNestedSampledCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
        (sampledSineNestedStreamWindows hfit sw.2) inner outer) else fallback sw
    let ref sw := if good sw then
      (finish sw.1).comp (sampledSineNestedReferenceCircuit inert hP hQ hPo hQo b (X sw.1) (time sw)
        inner outer) else fallback sw
    let retained := stateSketchRetainedObservation (S := S) (Z := Data(n)) hbase
    ∑ g, ENNReal.ofReal ((observe p retained).prob g) *
      finiteDiamondNorm
        ((oracleChannelMean (observationFiberLaw p retained g) actual).map -
          (oracleChannelMean (observationFiberLaw p retained g) ref).map) ≤
      ENNReal.ofReal (((Queries(inner,outer) : ℕ) : ℝ) * ε) := by
  exact (stateSketch_nested_stream_budget_core
    H hH i₀ hM inert hP hQ hPo hQo inner outer hfit b hb X hk hnk hX hmarginal ell ε hell hOrder hε
    hcount finish fallback).2

end
end
end QuantumMachineLearning.Papers.MassiveData26
