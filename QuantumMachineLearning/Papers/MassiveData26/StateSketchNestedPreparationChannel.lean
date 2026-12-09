module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedDeterministic
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedStreamBudget

/-!

# Deterministic error of the physical reference preparation channel

The same two phase tables and decoded reference word act on the numbered
work space of the sampled circuit. A good norm estimate and a flattened
seed give a nearby channel which prepares the normalized data exactly.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.BlockEncoding.EncodingCore (IsIsometry.mul)
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PureStateMath (Ket QState)
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Workspace(" n ")" => (Bool × (Bool × (Bool × (Bool × (Bool × Data(n))))))
local notation "Inert" => (Bool × (Bool × (Bool × Bool)))

/-- The data-independent input to the two compiled preparation words. -/
def stateSketchNestedPreparationInput (n : ℕ) : QState (Workspace(n)) :=
  sourceAverageClean (sourceAverageClean (stateSketchSineRightFrame :
    Matrix (Bool × Data(n)) (Data(n)) ℂ) * stateSketchUniformColumn n) *ᵥ Ket ()

/-- The normalized data vector on the actual left output frame. -/
def stateSketchNestedPreparationTarget (n : ℕ) (b : Data(n) → ℝ) : QState (Workspace(n)) :=
  sourceAverageClean (sourceAverageClean (stateSketchSineLeftFrame :
    Matrix (Bool × Data(n)) (Data(n)) ℂ)) *ᵥ
      (fun i => ((b i / Real.sqrt (∑ j, b j ^ 2) : ℝ) : ℂ))

/-- The data decoder on the left frame, with the identity on its complement. -/
def stateSketchNestedDecoderChannel {n W : ℕ} (inert : Inert ≃ Fin W)
    (x : SignCube (Data(n))) : QuantumChannel ((2 * 2 ^ n) * W) ((2 * 2 ^ n) * W) :=
  let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
  let h := stateSketchSine_projectedUnitaryEncoding (fun _ : Data(n) => (0 : ℝ))
  let L₁ := sourceAverageClean (sourceAverageClean (stateSketchSineLeftFrame :
    Matrix (Bool × Data(n)) (Data(n)) ℂ))
  stateSketchNumberedUnitaryChannel number (stateSketchFrameDecode L₁ (stateSketchDecoder n x))
    (stateSketchFrameDecode_spec (sourceAverageClean_isometry
      (sourceAverageClean_isometry h.left_isometry)) (stateSketchDecoder_unitary n x)).1

/-- The numbered reference CPP circuit followed by the shared data decoder. -/
def stateSketchNestedReferencePreparation {n W : ℕ} (inert : Inert ≃ Fin W)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) (B ell : ℝ) (φ ψ : List ℝ) :
    QuantumChannel ((2 * 2 ^ n) * W) ((2 * 2 ^ n) * W) :=
  let h := stateSketchSine_projectedUnitaryEncoding (fun _ : Data(n) => (0 : ℝ))
  let hL := sourceAverageClean_isometry h.left_isometry
  let hR := IsIsometry.mul (sourceAverageClean_isometry h.right_isometry)
    (stateSketchUniformColumn_isometry n)
  (stateSketchNestedDecoderChannel inert x).comp
    (sampledSineNestedReferenceCircuit inert
      (rangeProjector_isOrthogonalProjector h.right_isometry)
      (rangeProjector_isOrthogonalProjector h.left_isometry)
      (rangeProjector_isOrthogonalProjector hR)
      (rangeProjector_isOrthogonalProjector hL)
      b x (stateSketchInteractionTime n B ell)
      (cppCompile (sourceRealFamily φ)) (cppCompile (sourceRealFamily ψ)))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
/-- The decoded reference channel is conjugation by the actual compiled
matrix used in the deterministic target proof. -/
theorem stateSketchNestedReferencePreparation_map {n W : ℕ} (inert : Inert ≃ Fin W)
    (b : Data(n) → ℝ) (x : SignCube (Data(n))) {B ell : ℝ} (hB : 0 < B)
    (φ ψ : List ℝ) (hφ : φ.length % 2 = 1) (hψ : ψ.length % 2 = 1) :
    let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
    let L : Matrix (Bool × Data(n)) (Data(n)) ℂ := stateSketchSineLeftFrame
    let R : Matrix (Bool × Data(n)) (Data(n)) ℂ := stateSketchSineRightFrame
    let L₀ := sourceAverageClean L
    let R₀ := sourceAverageClean R * stateSketchUniformColumn n
    let a := stateSketchPreparationAngle n b x B ell
    let G := sourceRealWord (select (stateSketchSineSelection a)) (rangeProjector R) (rangeProjector L) φ
    let U := stateSketchFrameDecode (sourceAverageClean L₀) (stateSketchDecoder n x) *
      sourceRealWord G (rangeProjector R₀) (rangeProjector L₀) ψ
    (stateSketchNestedReferencePreparation inert b x B ell φ ψ).map =
      conjBranch (U.submatrix number.symm number.symm) := by
  have ha := funext (state_sketch_preparation_angle_eq n b x (ell := ell) hB)
  dsimp only [stateSketchNestedReferencePreparation, QuantumChannel.comp]
  rw [sampledSineNestedReferenceCircuit_source_word _ _ _ _ _ _ _ _ _ _ hφ hψ]
  dsimp only [stateSketchNestedDecoderChannel, stateSketchNumberedUnitaryChannel]
  rw [conjBranch_comp, submatrix_mul_equiv, ← ha]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1500000 in
/-- One pair of phase tables serves every normalized and flattened record.
The fully decoded, numbered reference preparation is within diamond error
twice the deterministic operator-norm tolerance of an exact preparation. -/
theorem stateSketch_nested_reference_preparation_uniform {ell ε : ℝ}
    (hell : 1 ≤ ell) (hε : 0 < ε) (hεone : ε ≤ 1) :
    let g := stateSketchNestedOuterBudget ell ε
    ∃ φ ψ : List ℝ,
      (φ.length : ℝ) ≤ (stateSketchConcreteInnerCountConstant + 2) * (1 + Real.log (g / ε)) ∧
      (ψ.length : ℝ) ≤ g ∧
      (cppCounts (cppCompile (sourceRealFamily φ))).1 = φ.length ∧
      (cppCounts (cppCompile (sourceRealFamily ψ))).1 = ψ.length ∧
      φ.length % 2 = 1 ∧ ψ.length % 2 = 1 ∧
      ∀ (n W : ℕ) (inert : Inert ≃ Fin W) (b : Data(n) → ℝ) (x : SignCube (Data(n))) {B : ℝ},
        0 < (∑ j, b j ^ 2) →
        (∑ j, b j ^ 2) / 2 ≤ B →
        B ≤ 3 * (∑ j, b j ^ 2) / 2 →
        (∀ i, |stateSketchSignedHadamard n b x i| ≤
          Real.sqrt (2 * ell * ((∑ j, b j ^ 2) / (2 : ℝ) ^ n))) →
        let number := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
        ∃ (P : Matrix (Workspace(n)) (Workspace(n)) ℂ) (hP : P ∈ Matrix.unitaryGroup (Workspace(n)) ℂ),
          P *ᵥ stateSketchNestedPreparationInput n = stateSketchNestedPreparationTarget n b ∧
          finiteDiamondNorm ((stateSketchNestedReferencePreparation inert b x B ell φ ψ).map -
            (stateSketchNumberedUnitaryChannel number P hP).map) ≤ ENNReal.ofReal (2 * ε) := by
  obtain ⟨φ, ψ, hφlen, hψlen, hφcnt, hψcnt, hφ, hψ, hdet⟩ :=
    stateSketch_nested_deterministic_target_uniform hell hε hεone
  refine ⟨φ, ψ, hφlen, hψlen, hφcnt, hψcnt, hφ, hψ, ?_⟩
  intro n W inert b x B hb hlo hhi hflat
  obtain ⟨hU, P, hP, htarget, hdist, _, _, _⟩ := hdet n b x hb hlo hhi hflat
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < (∑ j, b j ^ 2) / 2) hlo
  refine ⟨P, hP, htarget, ?_⟩
  rw [stateSketchNestedReferencePreparation_map inert b x hB φ ψ hφ hψ]
  exact stateSketch_numbered_unitary_diamond_le _ _ P hU hP hε.le
    (by simpa only [norm_sub_rev] using hdist)

end
end
end QuantumMachineLearning.Papers.MassiveData26
