module

public import QuantumMachineLearning.Papers.MassiveData26.ExactBlockCompletion
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchArcsinOrder
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFixedPointApplication

/-!
# The exact reference block for D.25

On the flattening and norm-estimation event, the counted sine-and-arcsine
word approximates the signed half-diagonal. D.24 supplies an exact reference
unitary in the very same encoding frames for the fixed-point argument.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle)
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- A phase table chosen from the accuracy tolerance alone supports the exact
half-diagonal reference block for every admissible flattened sketch. -/
theorem stateSketch_exact_half_diagonal_of_flattening_uniform {η : ℝ}
    (hη : 0 < η) (hηquarter : η ≤ 1 / 4)
    (hηC : η ≤ stateSketchArcsinApproxFactor) :
    ∃ Φ : List ℝ,
      Φ.length % 2 = 1 ∧
      (Φ.length : ℝ) < 2 * stateSketchArcsinRealOrder η + 3 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      ∀ (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (B ell : ℝ),
        0 < ∑ j, b j ^ 2 →
        (∑ j, b j ^ 2) / 2 ≤ B →
        0 < ell →
        (∀ i, |stateSketchSignedHadamard n b x i| ≤
          Real.sqrt (2 * ell * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n))) →
        let I := Fin (2 ^ n)
        let a := stateSketchPreparationAngle n b x B ell
        let L : Matrix (Bool × I) I ℂ := stateSketchSineLeftFrame
        let R : Matrix (Bool × I) I ℂ := stateSketchSineRightFrame
        let G := sourceRealWord (select (stateSketchSineSelection a))
          (rangeProjector R) (rangeProjector L) Φ
        ∃ G' : Matrix (Bool × (Bool × (Bool × I))) (Bool × (Bool × (Bool × I))) ℂ,
          ProjectedUnitaryEncoding ((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell)
            G' (sourceAverageClean L) (sourceAverageClean R) ∧
          ‖G' - G‖ ≤ 10 * η ∧ ‖G'ᴴ - Gᴴ‖ ≤ 10 * η ∧
          ‖controlOracle G' - controlOracle G‖ ≤ 10 * η ∧
          ‖controlOracle G'ᴴ - controlOracle Gᴴ‖ ≤ 10 * η := by
  obtain ⟨Φ, hlen, hbound, hcounts, hphase⟩ :=
    stateSketchArcsin_counted_accuracy_uniform hη hηC
  refine ⟨Φ, by rw [hlen]; omega, hbound, ?_, ?_⟩
  · rw [hcounts, hlen]
  intro n b x B ell hb hB hell hflat
  let I := Fin (2 ^ n)
  let a := stateSketchPreparationAngle n b x B ell
  let A := (1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell
  have ha (i : I) : |a i| ≤ 1 :=
    state_sketch_preparation_angle_abs_le_one n b x hb hB hell i (hflat i)
  obtain ⟨hencoded, hblock⟩ := hphase a ha
  have hA : ‖A‖ ≤ 1 / 2 := by
    have hdiag := state_sketch_preparation_diagonal_norm_le_one n b x hb hB hell hflat
    dsimp only [A]
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hdiag (norm_nonneg _)).trans (by norm_num [norm_div])
  have herr : ‖compress (sourceAverageClean stateSketchSineLeftFrame)
      (sourceRealWord (select (stateSketchSineSelection a))
        (rangeProjector stateSketchSineRightFrame) (rangeProjector stateSketchSineLeftFrame) Φ)
      (sourceAverageClean stateSketchSineRightFrame) - A‖ ≤ η := by
    rw [hencoded.encoded]
    exact hblock
  exact exists_strictBlock_exact_completion _ _ _ A hencoded.unitary
    hencoded.left_isometry hencoded.right_isometry hA hηquarter herr

/-- The flattened sketch has an exact half-diagonal reference encoding near the
counted QSVT word. The word length has the accuracy-dependent logarithmic bound. -/
theorem stateSketch_exact_half_diagonal_of_flattening (n : ℕ)
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) {B ell η : ℝ}
    (hb : 0 < ∑ j, b j ^ 2) (hB : (∑ j, b j ^ 2) / 2 ≤ B) (hell : 0 < ell)
    (hflat : ∀ i, |stateSketchSignedHadamard n b x i| ≤
      Real.sqrt (2 * ell * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n)))
    (hη : 0 < η) (hηquarter : η ≤ 1 / 4) (hηC : η ≤ stateSketchArcsinApproxFactor) :
    let I := Fin (2 ^ n)
    let a := stateSketchPreparationAngle n b x B ell
    let L : Matrix (Bool × I) I ℂ := stateSketchSineLeftFrame
    let R : Matrix (Bool × I) I ℂ := stateSketchSineRightFrame
    ∃ Φ : List ℝ,
      (Φ.length : ℝ) < 2 * stateSketchArcsinRealOrder η + 3 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      let G := sourceRealWord (select (stateSketchSineSelection a))
        (rangeProjector R) (rangeProjector L) Φ
      ∃ G' : Matrix (Bool × (Bool × (Bool × I))) (Bool × (Bool × (Bool × I))) ℂ,
        ProjectedUnitaryEncoding ((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell)
          G' (sourceAverageClean L) (sourceAverageClean R) ∧
        ‖G' - G‖ ≤ 10 * η ∧ ‖G'ᴴ - Gᴴ‖ ≤ 10 * η ∧
        ‖controlOracle G' - controlOracle G‖ ≤ 10 * η ∧
        ‖controlOracle G'ᴴ - controlOracle Gᴴ‖ ≤ 10 * η := by
  obtain ⟨Φ, _, hbound, hcounts, hgeneral⟩ :=
    stateSketch_exact_half_diagonal_of_flattening_uniform hη hηquarter hηC
  exact ⟨Φ, hbound, hcounts, hgeneral n b x B ell hb hB hell hflat⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
