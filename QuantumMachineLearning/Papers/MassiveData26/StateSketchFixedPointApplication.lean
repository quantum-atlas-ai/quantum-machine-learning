module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFixedPointWord
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchPreparationBlock

/-!
# Fixed-point state preparation from the exact half-diagonal block

The uniform input column compresses an exact D.25 half-diagonal encoding
to the one-column success block of the phase-sensitive fixed-point word.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.QsvtCore.QsVtMain
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The one-column uniform input frame of the state preparation circuit. -/
def stateSketchUniformColumn (n : ℕ) : Matrix (Fin (2 ^ n)) Unit ℂ :=
  Matrix.of fun i _ => Uniform (Fin (2 ^ n)) i

/-- Multiplying by the uniform column applies the matrix to the uniform state. -/
theorem stateSketchUniformColumn_apply {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (i : Fin (2 ^ n)) :
    (A * stateSketchUniformColumn n) i () = (A *ᵥ Uniform (Fin (2 ^ n))) i := rfl

/-- The outer fixed-point phase table is determined by the flattening
bound and the error tolerance. Every good normalization estimate can use it. -/
theorem stateSketchPreparation_fixedPoint_uniform {ell ε : ℝ}
    (hell : 1 / 8 ≤ ell) (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    let δ := 1 / (2 * Real.sqrt (6 * ell))
    ∃ Φ : List ℝ,
      Φ.length % 2 = 1 ∧
      (Φ.length : ℝ) ≤ 12000 * (1 + (1 / δ) * Real.log (1 / ε)) + 1 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      ∀ {n : ℕ} {H : Type} [Fintype H] [DecidableEq H]
        (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) {B : ℝ}
        {U : Matrix H H ℂ} {L R : Matrix H (Fin (2 ^ n)) ℂ},
        ProjectedUnitaryEncoding
          ((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell) U L R →
        0 < (∑ j, b j ^ 2) →
        (∑ j, b j ^ 2) / 2 ≤ B →
        B ≤ 3 * (∑ j, b j ^ 2) / 2 →
        let R₀ := R * stateSketchUniformColumn n
        let W := sourceRealWord U (rangeProjector R₀) (rangeProjector L) Φ
        W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
        ‖toEuclidean_fromVec (sourceAverageClean L *ᵥ stateSketchNormalizedWalsh n b x) -
          toEuclidean_fromVec (W *ᵥ (sourceAverageClean R₀ *ᵥ Ket ()))‖ ^ 2 ≤ 2 * ε := by
  let δ := 1 / (2 * Real.sqrt (6 * ell))
  have hrad : 0 < 6 * ell := by linarith
  have hroot : 1 / 2 ≤ Real.sqrt (6 * ell) := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hrad.le]
    linarith
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδ2 : δ ≤ 2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  obtain ⟨Φ, hodd, hlen, hcount, hphase⟩ :=
    rankOne_phaseSensitive_fixedPoint_uniform hδ hδ2 hε hεhalf
  refine ⟨Φ, hodd, hlen, hcount, ?_⟩
  intro n H _ _ b x B U L R h hb hlo hhi
  let s := ∑ j, b j ^ 2
  let r := Real.sqrt s / (2 * Real.sqrt (4 * B * ell))
  let E := stateSketchUniformColumn n
  let A := (1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell
  let v := stateSketchNormalizedWalsh n b x
  let R₀ := R * E
  have hs : 0 < s := hb
  have hB : 0 < B := by linarith [show s / 2 ≤ B from hlo]
  have he : 0 < ell := by linarith
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrsq : r ^ 2 = s / (16 * B * ell) := by
    dsimp only [r]
    rw [div_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt (by positivity)]
    ring
  have hδsq : δ ^ 2 = 1 / (24 * ell) := by
    dsimp only [δ]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  obtain ⟨hrlo, hrhi⟩ := state_sketch_preparation_success_probability_bounds n b hb he hlo hhi
  have hδr : δ ≤ r := by
    apply (sq_le_sq₀ hδ.le hr.le).mp
    rw [hδsq, hrsq]
    exact hrlo
  have hr1 : r ≤ 1 := by
    apply (sq_le_sq₀ hr.le zero_le_one).mp
    rw [hrsq, one_pow]
    refine hrhi.trans ((div_le_iff₀ (by positivity : 0 < 8 * ell)).2 ?_)
    linarith
  have hnormUniform : Normalized (Uniform (Fin (2 ^ n))) :=
    normalized_uniform (by rw [Fintype.card_fin]; positivity)
  have hE : Eᴴ * E = 1 := by
    have hEG := rankOne_column_gram E (r := 1) (Uniform (Fin (2 ^ n)))
      (fun i => by simp [E, stateSketchUniformColumn]) hnormUniform
    simpa using hEG
  have hR : Rᴴ * R = 1 := h.right_isometry
  have hR₀ : IsIsometry R₀ := by
    change (R * E)ᴴ * (R * E) = 1
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Eᴴ, hR, Matrix.mul_one, hE]
  have hEnc : ProjectedUnitaryEncoding (A * E) U L R₀ := by
    refine ⟨h.unitary, h.left_isometry, hR₀, ?_⟩
    change Lᴴ * U * (R * E) = A * E
    rw [← Matrix.mul_assoc, show Lᴴ * U * R = A from h.encoded]
  have hcolumn : ∀ i, (A * E) i () = (r : ℂ) * v i := by
    intro i
    rw [stateSketchUniformColumn_apply A i]
    exact congrFun (state_sketch_preparation_half_diagonal_apply n b x hb hB he) i
  exact hphase v (state_sketch_normalized_walsh n b x hb) hcolumn hEnc hδr hr1

/-- The exact half-diagonal sketch supplies the success block for phase-sensitive preparation,
with the query bound set by the preprocessing lower bound on success amplitude. -/
theorem stateSketchPreparation_fixedPoint {n : ℕ} {H : Type}
    [Fintype H] [DecidableEq H]
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) {B ell ε : ℝ}
    {U : Matrix H H ℂ} {L R : Matrix H (Fin (2 ^ n)) ℂ}
    (h : ProjectedUnitaryEncoding
      ((1 / 2 : ℂ) • stateSketchPreparationDiagonal n b x B ell) U L R)
    (hb : 0 < ∑ j, b j ^ 2) (hell : 1 / 8 ≤ ell)
    (hlo : (∑ j, b j ^ 2) / 2 ≤ B) (hhi : B ≤ 3 * (∑ j, b j ^ 2) / 2)
    (hε : 0 < ε) (hεhalf : ε < 1 / 2) :
    let δ := 1 / (2 * Real.sqrt (6 * ell))
    let R₀ := R * stateSketchUniformColumn n
    ∃ Φ : List ℝ,
      Φ.length % 2 = 1 ∧
      (Φ.length : ℝ) ≤ 12000 * (1 + (1 / δ) * Real.log (1 / ε)) + 1 ∧
      (cppCounts (cppCompile (sourceRealFamily Φ))).1 = Φ.length ∧
      let W := sourceRealWord U (rangeProjector R₀) (rangeProjector L) Φ
      W ∈ Matrix.unitaryGroup (Bool × (Bool × H)) ℂ ∧
      ‖toEuclidean_fromVec (sourceAverageClean L *ᵥ stateSketchNormalizedWalsh n b x) -
        toEuclidean_fromVec (W *ᵥ (sourceAverageClean R₀ *ᵥ Ket ()))‖ ^ 2 ≤ 2 * ε := by
  obtain ⟨Φ, hodd, hlen, hcount, hphase⟩ :=
    stateSketchPreparation_fixedPoint_uniform hell hε hεhalf
  exact ⟨Φ, hodd, hlen, hcount, hphase b x h hb hlo hhi⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
