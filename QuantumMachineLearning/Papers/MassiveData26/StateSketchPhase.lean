module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchFlatten
public import QuantumMachineLearning.Papers.MassiveData26.DiagonalPhaseChannel
import Qatlib.Concepts.ReferenceError.RefTraceError.FiniteReferenceTraceError
public import Qatlib.Papers.ElecStructure10.MainResults.PauliAlgebra.PauliOperators
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FieldSimp

/-!
# Signed Pauli rotations for streaming state sketching

Equations (328), (340)–(349) of arXiv:2604.07639v2 identify the physical
rotation record, the uniform-marginal target, and the variance and conditional
drift terms. The phase-channel bound applies to the conditional law of a
whole block, holding the hash and the scale fixed.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace (conjBranch)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube boolSign)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor
open Qatlib.Papers.ElecStructure10.MainResults.PauliAlgebra (zString zString_apply)
open Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT (walshKernel)
open scoped BigOperators Classical Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

/-- The Walsh character associated with an output address and a sampled input address. -/
def stateSketchWalshSign (n : ℕ) (u j : Fin (2 ^ n)) : ℝ :=
  walshKernel (forrelationAddressEquiv n u) (forrelationAddressEquiv n j)

/-- The character is the normalized Walsh matrix entry times the square root of the dimension. -/
theorem state_sketch_walsh_sign_eq (n : ℕ) (u j : Fin (2 ^ n)) :
    stateSketchWalshSign n u j = Real.sqrt ((2 : ℝ) ^ n) * forrelationHadamard n u j := by
  simp only [stateSketchWalshSign, forrelationHadamard, Matrix.submatrix_apply, innerProductMatrix]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 ^ n))]

/-- Each Walsh character has squared value one. -/
theorem state_sketch_walsh_sign_sq (n : ℕ) (u j : Fin (2 ^ n)) :
    stateSketchWalshSign n u j ^ 2 = 1 := by
  rw [state_sketch_walsh_sign_eq, mul_pow, Real.sq_sqrt (by positivity), forrelationHadamard_entry_sq]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- Pauli Z on the support of the sampled address, in numbered coordinates. -/
def stateSketchZString (n : ℕ) (j : Fin (2 ^ n)) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (zString (Finset.univ.filter fun i => forrelationAddressEquiv n j i)).submatrix
    (forrelationAddressEquiv n) (forrelationAddressEquiv n)

/-- The Pauli string has the Walsh character along its diagonal, including the empty support. -/
theorem state_sketch_zstring_diagonal (n : ℕ) (j : Fin (2 ^ n)) :
    stateSketchZString n j = diagonal (fun u => (stateSketchWalshSign n u j : ℂ)) := by
  ext u v
  by_cases h : u = v
  · subst v
    simp only [stateSketchZString, Matrix.submatrix_apply, zString_apply, ite_true,
      Matrix.diagonal_apply_eq, stateSketchWalshSign, walshKernel, Complex.ofReal_prod, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    cases forrelationAddressEquiv n u i <;> cases forrelationAddressEquiv n j i <;> norm_num
  · have he : forrelationAddressEquiv n u ≠ forrelationAddressEquiv n v :=
      fun hv => h ((forrelationAddressEquiv n).injective hv)
    simp [stateSketchZString, Matrix.diagonal_apply_ne _ h, he]

/-- The signed phase payoff for one sample before division by the block length. -/
def stateSketchPhasePayoff (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ)
    (j u : Fin (2 ^ n)) : ℝ :=
  t * boolSign (x j) * b j * stateSketchWalshSign n u j

/-- Exponentiating the sampled Pauli string yields the diagonal phase of the signed payoff. -/
theorem state_sketch_pauli_rotation (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) (L : ℕ) (j : Fin (2 ^ n)) :
    NormedSpace.exp ((Complex.I * ((t * boolSign (x j) * b j / (L : ℝ) : ℝ) : ℂ)) •
        stateSketchZString n j) =
      diagonal (fun u => phase (stateSketchPhasePayoff n b x t j u / (L : ℝ))) := by
  rw [state_sketch_zstring_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext u
  rw [Pi.exp_def]
  simp only [← Complex.exp_eq_exp_ℂ, phase]
  congr 1
  simp only [stateSketchPhasePayoff, Complex.ofReal_div, Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The ordered product of physical sample rotations is the diagonal sketch record. -/
theorem state_sketch_pauli_record (n : ℕ) (b : Fin (2 ^ n) → ℝ)
    (x : SignCube (Fin (2 ^ n))) (t : ℝ) {L : ℕ} (w : Fin L → Fin (2 ^ n)) :
    ((List.ofFn w).map fun j =>
      NormedSpace.exp ((Complex.I * ((t * boolSign (x j) * b j / (L : ℝ) : ℝ) : ℂ)) •
        stateSketchZString n j)).prod = diagonalPhaseRecord (stateSketchPhasePayoff n b x t) w := by
  simp only [state_sketch_pauli_rotation, diagonalPhaseRecord]

/-- The fraction of the sample block equal to a specified address. -/
def stateSketchFrequency {N L : ℕ} (w : Fin L → Fin N) (j : Fin N) : ℝ :=
  FinDist.avg (fun z => if z = j then 1 else 0) w

/-- An empirical payoff is the sum of its values weighted by empirical address frequencies. -/
theorem state_sketch_average_eq_frequency {N L : ℕ} (w : Fin L → Fin N) (f : Fin N → ℝ) :
    FinDist.avg f w = ∑ j, stateSketchFrequency w j * f j := by
  simp only [stateSketchFrequency, FinDist.avg, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- The expectation of an empirical payoff under a block law uses its mean frequencies. -/
theorem state_sketch_mean_angle_frequency {N L : ℕ} (law : FinDist (Fin L → Fin N)) (f : Fin N → ℝ) :
    law.expect (FinDist.avg f) = ∑ j, law.expect (fun w => stateSketchFrequency w j) * f j := by
  simp only [FinDist.expect, state_sketch_average_eq_frequency, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc]

/-- A uniform address gives the signed-Hadamard angle as the mean payoff. -/
theorem state_sketch_uniform_target (n : ℕ) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n)))
    (t : ℝ) (u : Fin (2 ^ n)) :
    (uniformLaw (Fin (2 ^ n))).expect (fun j => stateSketchPhasePayoff n b x t j u) =
      t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u := by
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.2 (by positivity)
  simp only [FinDist.expect, uniformLaw, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    stateSketchPhasePayoff, state_sketch_walsh_sign_eq, stateSketchSignedHadamard,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hN : (2 : ℝ) ^ n = Real.sqrt ((2 : ℝ) ^ n) ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  calc
    _ = ((Real.sqrt ((2 : ℝ) ^ n) ^ 2)⁻¹ * Real.sqrt ((2 : ℝ) ^ n)) *
        (t * boolSign (x j) * b j * forrelationHadamard n u j) := by
      rw [← hN]
      ring
    _ = _ := by field_simp [hs.ne']

/-- The shift from the ideal angle is the signed transform of the address drifts reweighted by the input. -/
theorem state_sketch_mean_angle_drift {L : ℕ} (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n)))
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ) (u : Fin (2 ^ n)) :
    law.expect (FinDist.avg (fun j => stateSketchPhasePayoff n b x t j u)) -
      t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u =
    ∑ j, (law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹) *
      stateSketchPhasePayoff n b x t j u := by
  rw [state_sketch_mean_angle_frequency, ← state_sketch_uniform_target]
  unfold FinDist.expect at *
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [uniformLaw, sub_mul]

/-- Diagonal phase matrices are unitary for every real vector of angles. -/
theorem state_sketch_phase_unitary {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) :
    diagonal (fun i => phase (a i)) ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  change star (phase (a i)) * phase (a i) = 1
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_phase, one_pow]
  norm_num

/-- Conjugations by two unitaries differ in finite diamond norm by at most
twice their induced operator-norm distance. -/
theorem state_sketch_unitary_diamond_le {N : ℕ} (A C : Matrix (Fin N) (Fin N) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ) (hC : C ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {d : ℝ} (hd : 0 ≤ d) (hop : ‖A - C‖ ≤ d) :
    finiteDiamondNorm (conjBranch A - conjBranch C) ≤ ENNReal.ofReal (2 * d) := by
  apply (finiteDiamondNorm_le_iff_uniform N N _ _ (by positivity)).2
  intro r W
  rw [diamond_tensorLeft_map_sub, tensorLeft_conjBranch, tensorLeft_conjBranch]
  exact (finite_reference_conjugation_error A C r W hA hC).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop (by norm_num)) (Matrix.traceNorm_nonneg _))

/-- Coordinatewise angle drift bounds the diamond error between two deterministic diagonal phases. -/
theorem diagonal_phase_channel_drift_le {N : ℕ} (a c : Fin N → ℝ)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, |a i - c i| ≤ d) :
    finiteDiamondNorm (conjBranch (diagonal (fun i => phase (a i))) -
      conjBranch (diagonal (fun i => phase (c i)))) ≤ ENNReal.ofReal (2 * d) := by
  let A := diagonal fun i => phase (a i)
  let C := diagonal fun i => phase (c i)
  have hop : ‖A - C‖ ≤ d := by
    dsimp only [A, C]
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hd]
    exact fun i => (chord_le_arc (c i) (a i)).trans (h i)
  exact state_sketch_unitary_diamond_le A C (state_sketch_phase_unitary a)
    (state_sketch_phase_unitary c) hd hop

/-- For a fixed conditional block law, the physical rotation mixture incurs at most
twice the maximum angle variance plus twice the maximum mean angle drift. -/
theorem state_sketch_phase_channel_error {L : ℕ} (n : ℕ) (law : FinDist (Fin L → Fin (2 ^ n)))
    (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n))) (t : ℝ) {v d : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hvar : ∀ u, law.variance (FinDist.avg (fun j => stateSketchPhasePayoff n b x t j u)) ≤ v)
    (hdrift : ∀ u, |∑ j, (law.expect (fun w => stateSketchFrequency w j) - ((2 : ℝ) ^ n)⁻¹) *
      stateSketchPhasePayoff n b x t j u| ≤ d) :
    finiteDiamondNorm ((∑ w, (law.prob w : ℂ) •
      conjBranch (diagonalPhaseRecord (stateSketchPhasePayoff n b x t) w)) -
      conjBranch (diagonal (fun u => phase
        (t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u)))) ≤
      ENNReal.ofReal (2 * v + 2 * d) := by
  let angle (w : Fin L → Fin (2 ^ n)) (u : Fin (2 ^ n)) :=
    FinDist.avg (fun j => stateSketchPhasePayoff n b x t j u) w
  let C := conjBranch (diagonal (fun u => phase (law.expect (fun w => angle w u))))
  let U := conjBranch (diagonal (fun u => phase
    (t / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u)))
  let V := diagonalPhaseMixture law angle
  have hv' : finiteDiamondNorm (V - C) ≤ ENNReal.ofReal (2 * v) :=
    diagonalPhaseMixture_diamond_le law angle hv hvar
  have hd' : finiteDiamondNorm (C - U) ≤ ENNReal.ofReal (2 * d) := by
    apply diagonal_phase_channel_drift_le _ _ hd
    intro u
    rw [state_sketch_mean_angle_drift n law b x t u]
    exact hdrift u
  simp only [diagonalPhaseRecord_eq]
  change finiteDiamondNorm (V - U) ≤ _
  calc
    _ = finiteDiamondNorm ((V - C) + (C - U)) := by rw [sub_add_sub_cancel]
    _ ≤ finiteDiamondNorm (V - C) + finiteDiamondNorm (C - U) :=
      (finiteDiamondNorm_algebra _ _ _ _ _ U).1
    _ ≤ ENNReal.ofReal (2 * v) + ENNReal.ofReal (2 * d) := add_le_add hv' hd'
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

end
end
end QuantumMachineLearning.Papers.MassiveData26
