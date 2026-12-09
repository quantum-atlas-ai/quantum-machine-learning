module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchExactPreparationBlock
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchIdealCircuit
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchConcreteCounts
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchCPPStability

/-!

# Deterministic nesting of the D.25 state-sketch circuit

An outer query bound fixed before constructing either phase table sets the
inner accuracy. The resulting inverse-sine word can replace the exact
half-diagonal encoding inside the actual decoded outer word.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.EncodingCore (IsIsometry.mul)
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle)
open Qatlib.Concepts.NativeNumerics.LayeredMean (norm_controlOracle_sub)
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement (IsOrthogonalProjector)
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_unitary_le_one)
open Qatlib.Foundations.PureStateMath (Ket)
open scoped Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- The actual real phase word is unitary for both parity conventions. -/
private theorem source_real_word_unitary {H : Type} [Fintype H] [DecidableEq H]
    {U P Q : Matrix H H ℂ} (hU : U ∈ Matrix.unitaryGroup H ℂ)
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q) (φ : List ℝ) :
    sourceRealWord U P Q φ ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ := by
  unfold sourceRealWord
  split
  · exact cppEvaluate_unitary hU hP hQ _
  · rw [cppEvaluate_swapData]
    exact cppEvaluate_unitary (adjoint_unitary hU) hQ hP _

/-- This outer query bound depends only on the known flattening and error
parameters. It can be chosen before the inner word. -/
def stateSketchNestedOuterBudget (ell ε : ℝ) : ℝ :=
  160000 * Real.sqrt ell * (1 + Real.log (1 / (ε / 8)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1300000 in
/-- Both phase tables can be set before the input, sign seed and normalization
estimate. On every successful preprocessing record the same tables approximate
the exact normalized output with the announced query budgets. -/
theorem stateSketch_nested_deterministic_target_uniform {ell ε : ℝ}
    (hell : 1 ≤ ell) (hε : 0 < ε) (hεone : ε ≤ 1) :
    let g := stateSketchNestedOuterBudget ell ε
    ∃ φ ψ : List ℝ,
      (φ.length : ℝ) ≤ (stateSketchConcreteInnerCountConstant + 2) * (1 + Real.log (g / ε)) ∧
      (ψ.length : ℝ) ≤ g ∧
      (cppCounts (cppCompile (sourceRealFamily φ))).1 = φ.length ∧
      (cppCounts (cppCompile (sourceRealFamily ψ))).1 = ψ.length ∧
      φ.length % 2 = 1 ∧ ψ.length % 2 = 1 ∧
      ∀ (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) {B : ℝ},
        0 < (∑ j, b j ^ 2) →
        (∑ j, b j ^ 2) / 2 ≤ B →
        B ≤ 3 * (∑ j, b j ^ 2) / 2 →
        (∀ i, |stateSketchSignedHadamard n b x i| ≤
          Real.sqrt (2 * ell * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n))) →
        let I := Fin (2 ^ n)
        let H := Bool × (Bool × (Bool × I))
        let L : Matrix (Bool × I) I ℂ := stateSketchSineLeftFrame
        let R : Matrix (Bool × I) I ℂ := stateSketchSineRightFrame
        let L₀ := sourceAverageClean L
        let R₀ := sourceAverageClean R * stateSketchUniformColumn n
        let L₁ := sourceAverageClean L₀
        let input := sourceAverageClean R₀ *ᵥ Ket ()
        let target := L₁ *ᵥ (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))
        let U := select (stateSketchSineSelection (stateSketchPreparationAngle n b x B ell))
        let G : Matrix H H ℂ := sourceRealWord U (rangeProjector R) (rangeProjector L) φ
        let W := stateSketchFrameDecode L₁ (stateSketchDecoder n x) *
          sourceRealWord G (rangeProjector R₀) (rangeProjector L₀) ψ
        W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
        ∃ P : Matrix (Bool × (Bool × H)) (Bool × (Bool × H)) ℂ,
          P ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧ P *ᵥ input = target ∧
          ‖P - W‖ ≤ ε ∧ ‖Pᴴ - Wᴴ‖ ≤ ε ∧
          ‖controlOracle P - controlOracle W‖ ≤ ε ∧
          ‖controlOracle Pᴴ - controlOracle Wᴴ‖ ≤ ε := by
  let u := ε / 8
  let g := stateSketchNestedOuterBudget ell ε
  let η := stateSketchConcreteInnerAccuracy g ε
  have hu : 0 < u := by dsimp only [u]; positivity
  have huone : u < 1 := by dsimp only [u]; linarith
  have hg : 1 ≤ g := by
    have hs : 1 ≤ Real.sqrt ell := by simpa using Real.sqrt_le_sqrt hell
    have hl : 1 ≤ 1 + Real.log (1 / u) := by
      have hm : 1 ≤ 1 / u := (le_div_iff₀ hu).2 (by linarith)
      linarith [Real.log_nonneg hm]
    change 1 ≤ (160000 : ℝ) * Real.sqrt ell * (1 + Real.log (1 / u))
    rw [mul_assoc]
    exact (by norm_num : (1 : ℝ) ≤ 160000).trans
      (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 160000)
        (one_le_mul_of_one_le_of_one_le hs hl))
  obtain ⟨hη, hηm, _, hηlength⟩ := stateSketch_concrete_inner_count hg hε hεone
  have hηquarter : η ≤ 1 / 4 := hηm.trans (min_le_right _ _)
  have hηC : η ≤ stateSketchArcsinApproxFactor := hηm.trans (min_le_left _ _)
  obtain ⟨φ, hφodd, hφbound, hφcount, hInner⟩ :=
    stateSketch_exact_half_diagonal_of_flattening_uniform hη hηquarter hηC
  obtain ⟨ψ, hψodd, hψbound, hψcount, hOuter⟩ :=
    stateSketch_decoded_fixedPoint_target_uniform (by linarith : 1 / 8 ≤ ell) hu huone
  have hgψ : (ψ.length : ℝ) ≤ g := hψbound.trans
    (stateSketch_concrete_outer_count hell hu huone.le)
  have hlog : 0 ≤ Real.log (g / ε) := Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hφlength : (φ.length : ℝ) ≤
      (stateSketchConcreteInnerCountConstant + 2) * (1 + Real.log (g / ε)) := by
    have hceil := Nat.le_ceil (stateSketchArcsinRealOrder η)
    push_cast at hηlength
    nlinarith
  refine ⟨φ, ψ, hφlength, hgψ, hφcount, hψcount, hφodd, hψodd, ?_⟩
  intro n b x B hb hlo hhi hflat
  let I := Fin (2 ^ n)
  let L : Matrix (Bool × I) I ℂ := stateSketchSineLeftFrame
  let R : Matrix (Bool × I) I ℂ := stateSketchSineRightFrame
  let L₀ := sourceAverageClean L
  let R₀ := sourceAverageClean R * stateSketchUniformColumn n
  let L₁ := sourceAverageClean L₀
  let a := stateSketchPreparationAngle n b x B ell
  obtain ⟨G', hG', hGerr, _, _, _⟩ := hInner n b x B ell hb hlo (by linarith) hflat
  obtain ⟨_, _, P, hP, htarget, hPerr, _, _, _⟩ := hOuter b x hG' hb hlo hhi
  let G := sourceRealWord (select (stateSketchSineSelection a))
    (rangeProjector R) (rangeProjector L) φ
  let decoder := stateSketchFrameDecode L₁ (stateSketchDecoder n x)
  let W := decoder * sourceRealWord G (rangeProjector R₀) (rangeProjector L₀) ψ
  let W' := decoder * sourceRealWord G' (rangeProjector R₀) (rangeProjector L₀) ψ
  have hG : G ∈ Matrix.unitaryGroup _ ℂ := by
    have hsin := stateSketchSine_projectedUnitaryEncoding a
    exact source_real_word_unitary hsin.unitary
      (rangeProjector_isOrthogonalProjector hsin.right_isometry)
      (rangeProjector_isOrthogonalProjector hsin.left_isometry) φ
  have hL : IsIsometry L₀ := hG'.left_isometry
  have hR : IsIsometry R₀ := IsIsometry.mul hG'.right_isometry (stateSketchUniformColumn_isometry n)
  have hD : decoder ∈ Matrix.unitaryGroup _ ℂ :=
    (stateSketchFrameDecode_spec (sourceAverageClean_isometry hL) (stateSketchDecoder_unitary n x)).1
  have hW : W ∈ Matrix.unitaryGroup _ ℂ :=
    (Matrix.unitaryGroup _ ℂ).mul_mem hD (source_real_word_unitary hG
      (rangeProjector_isOrthogonalProjector hR) (rangeProjector_isOrthogonalProjector hL) ψ)
  have hηG : g * (10 * η) ≤ ε / 32 := by
    change g * (10 * (min stateSketchArcsinApproxFactor (1 / 4) * ε / (80 * g))) ≤ ε / 32
    have hgpos : 0 < g := by linarith
    have hcancel :
        g * (10 * (min stateSketchArcsinApproxFactor (1 / 4) * ε / (80 * g))) =
          min stateSketchArcsinApproxFactor (1 / 4) * ε / 8 := by
      field_simp [hgpos.ne']
      ring
    rw [hcancel]
    have hm := mul_le_mul_of_nonneg_right (min_le_right stateSketchArcsinApproxFactor (1 / 4)) hε.le
    linarith
  have hdiff : ‖W' - W‖ ≤ ε / 32 := by
    let A := sourceRealWord G' (rangeProjector R₀) (rangeProjector L₀) ψ
    let B := sourceRealWord G (rangeProjector R₀) (rangeProjector L₀) ψ
    have h := stateSketch_sourceRealWord_oracle_replacement_le hG'.unitary hG
      (rangeProjector_isOrthogonalProjector hR) (rangeProjector_isOrthogonalProjector hL) ψ
    change ‖decoder * A - decoder * B‖ ≤ _
    rw [← Matrix.mul_sub]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (l2_norm_unitary_le_one hD)).trans
        (h.trans ((mul_le_mul hgψ hGerr (norm_nonneg _) (by linarith)).trans hηG)))
  have hdist : ‖P - W‖ ≤ ε := by
    calc
      _ ≤ ‖P - W'‖ + ‖W' - W‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 4 * u + ε / 32 := add_le_add hPerr hdiff
      _ ≤ ε := by dsimp only [u]; linarith
  have hadj : ‖Pᴴ - Wᴴ‖ ≤ ε := by
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    exact hdist
  exact ⟨hW, P, hP, htarget, hdist, hadj,
    (norm_controlOracle_sub _ _).trans hdist, (norm_controlOracle_sub _ _).trans hadj⟩

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1300000 in
/-- For a successfully flattened input with an accurate norm estimate, both
actual phase tables exist within their announced budgets. The resulting decoded
word and its three adjoint or controlled variants are within ε of the exact
preparation in the same workspace. -/
theorem stateSketch_nested_deterministic_target (n : ℕ)
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) {B ell ε : ℝ}
    (hb : 0 < ∑ j, b j ^ 2) (hell : 1 ≤ ell)
    (hlo : (∑ j, b j ^ 2) / 2 ≤ B) (hhi : B ≤ 3 * (∑ j, b j ^ 2) / 2)
    (hflat : ∀ i, |stateSketchSignedHadamard n b x i| ≤
      Real.sqrt (2 * ell * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n)))
    (hε : 0 < ε) (hεone : ε ≤ 1) :
    let I := Fin (2 ^ n)
    let H := Bool × (Bool × (Bool × I))
    let g := stateSketchNestedOuterBudget ell ε
    let L : Matrix (Bool × I) I ℂ := stateSketchSineLeftFrame
    let R : Matrix (Bool × I) I ℂ := stateSketchSineRightFrame
    let L₀ := sourceAverageClean L
    let R₀ := sourceAverageClean R * stateSketchUniformColumn n
    let L₁ := sourceAverageClean L₀
    let input := sourceAverageClean R₀ *ᵥ Ket ()
    let target := L₁ *ᵥ (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))
    ∃ φ ψ : List ℝ,
      (φ.length : ℝ) ≤ (stateSketchConcreteInnerCountConstant + 2) * (1 + Real.log (g / ε)) ∧
      (ψ.length : ℝ) ≤ g ∧
      (cppCounts (cppCompile (sourceRealFamily φ))).1 = φ.length ∧
      (cppCounts (cppCompile (sourceRealFamily ψ))).1 = ψ.length ∧
      let U := select (stateSketchSineSelection (stateSketchPreparationAngle n b x B ell))
      let G : Matrix H H ℂ := sourceRealWord U (rangeProjector R) (rangeProjector L) φ
      let W := stateSketchFrameDecode L₁ (stateSketchDecoder n x) *
        sourceRealWord G (rangeProjector R₀) (rangeProjector L₀) ψ
      W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
      ∃ P : Matrix (Bool × (Bool × H)) (Bool × (Bool × H)) ℂ,
        P ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧ P *ᵥ input = target ∧
        ‖P - W‖ ≤ ε ∧ ‖Pᴴ - Wᴴ‖ ≤ ε ∧
        ‖controlOracle P - controlOracle W‖ ≤ ε ∧
        ‖controlOracle Pᴴ - controlOracle Wᴴ‖ ≤ ε := by
  obtain ⟨φ, ψ, hφbound, hψbound, hφcount, hψcount, _, _, hphase⟩ :=
    stateSketch_nested_deterministic_target_uniform hell hε hεone
  exact ⟨φ, ψ, hφbound, hψbound, hφcount, hψcount, hphase n b x hb hlo hhi hflat⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
