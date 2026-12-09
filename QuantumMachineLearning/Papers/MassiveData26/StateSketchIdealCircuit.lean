module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchExactTarget
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchDecoder
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchExactPreparationBlock
import Qatlib.Concepts.BlockEncoding.EncodingCore.AncillaErrorLaws
import Qatlib.Concepts.LchsSimulation.StaticLchs.HybridError

/-!

# The ideal state-preparation word for D.25

A counted fixed-point word over the exact half-diagonal encoding prepares
the signed Walsh state. The appended decoder recovers the original logical
amplitudes in the output frame, and the nearby target unitary prepares them
exactly with the prescribed phase.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.BlockEncoding.EncodingCore (IsIsometry.mul)
open Qatlib.Concepts.LchsSimulation.StaticLchs (norm_applyGate_of_mem_unitaryGroup)
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle)
open Qatlib.Concepts.QspSimulation.Achievability (averageFrame_isIsometry)
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

private theorem normalized_on_frame {H I : Type}
    [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {F : Matrix H I ℂ} (hF : IsIsometry F) {x : QState I} (hx : Normalized x) :
    Normalized (F *ᵥ x) := by
  apply (normalized_iff_inner_self _).2
  rw [inner_mulVec_left_rect, Matrix.mulVec_mulVec, show Fᴴ * F = 1 from hF, Matrix.one_mulVec]
  exact (normalized_iff_inner_self _).1 hx

/-- The averaged clean frame preserves the input isometry. -/
theorem sourceAverageClean_isometry {H I : Type}
    [Fintype H] [Fintype I] [DecidableEq I] {F : Matrix H I ℂ}
    (hF : IsIsometry F) : IsIsometry (sourceAverageClean F) := by
  let _ : DecidableEq H := Classical.decEq H
  exact averageFrame_isIsometry (cppCleanFrame_isIsometry hF)

/-- The uniform input column is a one-dimensional isometry. -/
theorem stateSketchUniformColumn_isometry (n : ℕ) : IsIsometry (stateSketchUniformColumn n) := by
  have hnormUniform : Normalized (Uniform (Fin (2 ^ n))) :=
    normalized_uniform (by rw [Fintype.card_fin]; positivity)
  exact (rankOne_column_gram (stateSketchUniformColumn n) (r := 1) (Uniform (Fin (2 ^ n)))
    (fun i => by simp [stateSketchUniformColumn]) hnormUniform).trans (by simp)

set_option maxHeartbeats 1000000 in
/-- Decode the fixed-point word from a phase table chosen before the
input, seed, and norm estimate. The exact comparison unitary may depend on them. -/
theorem stateSketch_decoded_fixedPoint_target_uniform {ell ε : ℝ}
    (hell : 1 / 8 ≤ ell) (hε : 0 < ε) (hεone : ε < 1) :
    let δ := 1 / (2 * Real.sqrt (6 * ell))
    ∃ Φ : List ℝ,
      Φ.length % 2 = 1 ∧
      (Φ.length : ℝ) ≤ 12000 * (1 + (1 / δ) * Real.log (2 / ε ^ 2)) + 1 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      ∀ {n : ℕ} {H : Type} [Fintype H] [DecidableEq H] [Nonempty H]
        (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) {B : ℝ}
        {U : Matrix H H ℂ} {L R : Matrix H (Fin (2 ^ n)) ℂ},
        ProjectedUnitaryEncoding
          ((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell) U L R →
        0 < (∑ j, b j ^ 2) →
        (∑ j, b j ^ 2) / 2 ≤ B →
        B ≤ 3 * (∑ j, b j ^ 2) / 2 →
        let R₀ := R * stateSketchUniformColumn n
        let L₀ := sourceAverageClean L
        let input := sourceAverageClean R₀ *ᵥ Ket ()
        let target := L₀ *ᵥ (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))
        let W := stateSketchFrameDecode L₀ (stateSketchDecoder n x) *
          sourceRealWord U (rangeProjector R₀) (rangeProjector L) Φ
        W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
        ‖toEuclidean_fromVec target - toEuclidean_fromVec (W *ᵥ input)‖ ≤ ε ∧
        ∃ P : Matrix (Bool × (Bool × H)) (Bool × (Bool × H)) ℂ,
          P ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧ P *ᵥ input = target ∧
          ‖P - W‖ ≤ 4 * ε ∧ ‖Pᴴ - Wᴴ‖ ≤ 4 * ε ∧
          ‖controlOracle P - controlOracle W‖ ≤ 4 * ε ∧
          ‖controlOracle Pᴴ - controlOracle Wᴴ‖ ≤ 4 * ε := by
  let u := ε ^ 2 / 2
  have hu : 0 < u := by dsimp only [u]; positivity
  have huhalf : u < 1 / 2 := by
    dsimp only [u]
    nlinarith [mul_pos hε (sub_pos.mpr hεone)]
  obtain ⟨Φ, hodd, hlen, hcount, hphase⟩ :=
    stateSketchPreparation_fixedPoint_uniform hell hu huhalf
  have hlen' : (Φ.length : ℝ) ≤
      12000 * (1 + (1 / (1 / (2 * Real.sqrt (6 * ell)))) * Real.log (2 / ε ^ 2)) + 1 := by
    have harg : (1 : ℝ) / u = 2 / ε ^ 2 := by dsimp only [u]; field_simp [ne_of_gt hε]
    simpa only [harg] using hlen
  refine ⟨Φ, hodd, hlen', hcount, ?_⟩
  intro n H _ _ _ b x B U L R h hb hlo hhi
  let R₀ := R * stateSketchUniformColumn n
  let L₀ := sourceAverageClean L
  let input := sourceAverageClean R₀ *ᵥ Ket ()
  obtain ⟨hword, herror⟩ := hphase b x h hb hlo hhi
  let V := sourceRealWord U (rangeProjector R₀) (rangeProjector L) Φ
  let D := stateSketchFrameDecode L₀ (stateSketchDecoder n x)
  let v := L₀ *ᵥ stateSketchNormalizedWalsh n b x
  let y := L₀ *ᵥ (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))
  have hL₀ : IsIsometry L₀ := sourceAverageClean_isometry h.left_isometry
  have hD : D ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ :=
    (stateSketchFrameDecode_spec hL₀ (stateSketchDecoder_unitary n x)).1
  have hdecode : D *ᵥ v = y := stateSketchFrameDecode_mulVec n b x hL₀
  have hW : D * V ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ :=
    (Matrix.unitaryGroup _ ℂ).mul_mem hD hword
  have hE := stateSketchUniformColumn_isometry n
  have hinput : Normalized input :=
    normalized_on_frame (sourceAverageClean_isometry
      (IsIsometry.mul h.right_isometry hE)) (normalized_ket ())
  have hy : Normalized y := by
    rw [← hdecode]
    exact normalized_applyGate hD
      (normalized_on_frame hL₀ (state_sketch_normalized_walsh n b x hb))
  have hVerr : ‖toEuclidean_fromVec v - toEuclidean_fromVec (V *ᵥ input)‖ ≤ ε := by
    apply (sq_le_sq₀ (norm_nonneg _) hε.le).mp
    exact herror.trans_eq (by dsimp only [u]; ring)
  have herr : ‖toEuclidean_fromVec y - toEuclidean_fromVec ((D * V) *ᵥ input)‖ ≤ ε := by
    rw [← hdecode, ← Matrix.mulVec_mulVec]
    change ‖toEuclidean_fromVec (D *ᵥ v - D *ᵥ (V *ᵥ input))‖ ≤ ε
    rw [← Matrix.mulVec_sub]
    change ‖toEuclidean_fromVec (ApplyGate D (v - V *ᵥ input))‖ ≤ ε
    rw [norm_applyGate_of_mem_unitaryGroup hD]
    exact hVerr
  exact ⟨hW, herr, stateSketch_exact_target_unitary (D * V) hW hinput hy herr⟩

/-- The ideal query word followed by the recorded decoder has Euclidean error
at most ε in the full workspace. The exact reference has the same input
and output frames and the prescribed output phase. -/
theorem stateSketch_decoded_fixedPoint_target {n : ℕ} {H : Type}
    [Fintype H] [DecidableEq H] [Nonempty H]
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) {B ell ε : ℝ}
    {U : Matrix H H ℂ} {L R : Matrix H (Fin (2 ^ n)) ℂ}
    (h : ProjectedUnitaryEncoding
      ((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell) U L R)
    (hb : 0 < ∑ j, b j ^ 2) (hell : 1 / 8 ≤ ell)
    (hlo : (∑ j, b j ^ 2) / 2 ≤ B) (hhi : B ≤ 3 * (∑ j, b j ^ 2) / 2)
    (hε : 0 < ε) (hεone : ε < 1) :
    let δ := 1 / (2 * Real.sqrt (6 * ell))
    let R₀ := R * stateSketchUniformColumn n
    let L₀ := sourceAverageClean L
    let input := sourceAverageClean R₀ *ᵥ Ket ()
    let target := L₀ *ᵥ (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))
    ∃ Φ : List ℝ,
      (Φ.length : ℝ) ≤ 12000 * (1 + (1 / δ) * Real.log (2 / ε ^ 2)) + 1 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      let W := stateSketchFrameDecode L₀ (stateSketchDecoder n x) *
        sourceRealWord U (rangeProjector R₀) (rangeProjector L) Φ
      W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
      ‖toEuclidean_fromVec target - toEuclidean_fromVec (W *ᵥ input)‖ ≤ ε ∧
      ∃ P : Matrix (Bool × (Bool × H)) (Bool × (Bool × H)) ℂ,
        P ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧ P *ᵥ input = target ∧
        ‖P - W‖ ≤ 4 * ε ∧ ‖Pᴴ - Wᴴ‖ ≤ 4 * ε ∧
        ‖controlOracle P - controlOracle W‖ ≤ 4 * ε ∧
        ‖controlOracle Pᴴ - controlOracle Wᴴ‖ ≤ 4 * ε := by
  obtain ⟨Φ, _, hlen, hcount, hphase⟩ :=
    stateSketch_decoded_fixedPoint_target_uniform hell hε hεone
  obtain ⟨hW, herr, hP⟩ := hphase b x h hb hlo hhi
  exact ⟨Φ, hlen, hcount, hW, herr, hP⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
