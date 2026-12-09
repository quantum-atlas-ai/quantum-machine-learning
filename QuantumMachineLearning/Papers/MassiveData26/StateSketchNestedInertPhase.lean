module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedSampledAngles
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchNestedUnitaryChannels
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchScheduledPhaseFiber
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchDiamondRegister
public import Qatlib.Papers.QCircApprox95.MainResults.PhaseConjugation

/-!

# Inert registers of the two nested CPP phase queries

The two CPP lifts leave both family and both ancilla coordinates unchanged.
The active control and data register use the numbered single-control interface.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.ReferenceError.RefTraceError (tensorLeft_conjBranch)
open Qatlib.Foundations.BooleanFourier.CubeExpansion (SignCube)
open Qatlib.Foundations.PureStateMath (Operator TensorGate)
open Qatlib.Papers.QCircApprox95.MainResults
  (permMatrix permMatrix_mul mul_permMatrix permMatrix_mem_unitaryGroup)
open scoped Kronecker

noncomputable section
@[expose] public section

variable {J : Type} [DecidableEq J]

local notation "Workspace(" N ")" => (J × (Bool × (J × (Bool × (Bool × Fin N)))))
local notation "Inert" => J × (Bool × (J × Bool))

/-- Separate the active control and data from the four inert coordinates. -/
def sampledSineNestedWorkspaceSplit (N : ℕ) :
    Workspace(N) ≃ (Bool × Fin N) × Inert where
  toFun x := (x.2.2.2.2, (x.1, x.2.1, x.2.2.1, x.2.2.2.1))
  invFun x := (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, x.1)
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _, _, _, _⟩; rfl

/-- Number the active pair and inert coordinates independently on the full workspace. -/
def sampledSineNestedInertNumber {N W : ℕ} (inert : Inert ≃ Fin W)
    (number : Bool × Fin N ≃ Fin (2 * N)) : Workspace(N) ≃ Fin ((2 * N) * W) :=
  (sampledSineNestedWorkspaceSplit N).trans ((Equiv.prodCongr number inert).trans finProdFinEquiv)

private theorem sampledSineNested_lift_submatrix {N W : ℕ}
    (inert : Inert ≃ Fin W) (number : Bool × Fin N ≃ Fin (2 * N))
    (U : Operator (2 * N)) :
    let e := sampledSineNestedInertNumber inert number
    (nestedSampledSineLift (J := J) (sampledSineCPPLift (J := J)
      (U.submatrix number number))).submatrix e.symm e.symm =
      (TensorGate U (1 : Operator W)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  let e := sampledSineNestedInertNumber inert number
  change (nestedSampledSineLift (J := J) (sampledSineCPPLift (J := J)
    (U.submatrix number number))).submatrix e.symm e.symm = _
  ext i j
  obtain ⟨⟨a, c, b, d, h, x⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨a', c', b', d', h', x'⟩, rfl⟩ := e.surjective j
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  simp only [e, sampledSineNestedInertNumber, Equiv.trans_apply, Equiv.symm_apply_apply,
    sampledSineNestedWorkspaceSplit, Equiv.coe_fn_mk, Equiv.prodCongr_apply,
    sampledSineCPPLift, nestedSampledSineLift, sampledSine_select_const_kronecker,
    TensorGate, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;>
    by_cases hb : b = b' <;> by_cases hd : d = d' <;> simp [ha, hc, hb, hd]

private theorem stateSketchInertRegister_conjBranch {D W : ℕ} (U : Operator D) :
    stateSketchInertRegister W (conjBranch U) =
      conjBranch ((TensorGate U (1 : Operator W)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm) := by
  let e : Fin D × Fin W ≃ Fin (D * W) := finProdFinEquiv
  let K := TensorGate U (1 : Operator W)
  apply LinearMap.ext
  intro ρ
  change (tensorLeft (conjBranch U) (ρ.submatrix e e)).submatrix e.symm e.symm =
    conjBranch (K.submatrix e.symm e.symm) ρ
  rw [tensorLeft_conjBranch, conjBranch_apply]
  change (K * ρ.submatrix e e * Kᴴ).submatrix e.symm e.symm = _
  rw [← Matrix.submatrix_mul_equiv (K * ρ.submatrix e e) Kᴴ e.symm e.symm e.symm,
    ← Matrix.submatrix_mul_equiv K (ρ.submatrix e e) e.symm e.symm e.symm,
    ← Matrix.conjTranspose_submatrix]
  have hr : (ρ.submatrix e e).submatrix e.symm e.symm = ρ := by
    ext i j
    simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]
  rw [hr]

/-- With the numbering of its active coordinates, a doubly lifted phase
acts as the original numbered channel tensored with an inert register. -/
theorem sampledSineNested_lifted_phase_conjBranch {N W : ℕ}
    (inert : Inert ≃ Fin W) (number : Bool × Fin N ≃ Fin (2 * N))
    (U : Operator (2 * N)) :
    let e := sampledSineNestedInertNumber inert number
    conjBranch ((nestedSampledSineLift (J := J) (sampledSineCPPLift (J := J)
      (U.submatrix number number))).submatrix e.symm e.symm) =
      stateSketchInertRegister W (conjBranch U) := by
  dsimp only
  rw [sampledSineNested_lift_submatrix inert number U, stateSketchInertRegister_conjBranch]

/-- The actual phase from a chronological window agrees with the scheduled
sampled channel on the active pair and does nothing to the four inert coordinates. -/
theorem sampledSineNested_sampled_phase_inert_map {n M W : ℕ}
    (inert : Inert ≃ Fin W) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n)))
    (time : ℝ) (w : Fin M → Fin (2 ^ n)) (out inn second : Bool) (q : ℕ) :
    let e := sampledSineNestedInertNumber inert (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second)
    let U := nestedSampledSineLift (J := J) (sampledSineNestedIdealPrimitive (J := J)
      (fun u => Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg
        (fun j => stateSketchPhasePayoff n b x time j u) w) out inn second q)
    conjBranch (U.submatrix e.symm e.symm) =
      (stateSketchInertChannel W
        (stateSketchSampledControlledChannel b x (sampledSineNestedTime out second time) w)).map := by
  dsimp only
  rw [sampledSineNested_sampled_phase, diagonalPhaseRecord_eq]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, stateSketchSampledControlledChannel,
    oracleAngleChannel, stateSketchInertChannel]
  exact sampledSineNested_lifted_phase_conjBranch inert
    (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second) _

/-- The reference phase uses the same active coordinate numbering. -/
theorem sampledSineNested_reference_phase_inert_map {n W : ℕ}
    (inert : Inert ≃ Fin W) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n)))
    (time : ℝ) (out inn second : Bool) (q : ℕ) :
    let e := sampledSineNestedInertNumber inert (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second)
    let U := nestedSampledSineLift (J := J) (sampledSineNestedIdealPrimitive (J := J)
      (fun u => time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u)
      out inn second q)
    conjBranch (U.submatrix e.symm e.symm) =
      (stateSketchInertChannel W
        (stateSketchReferenceControlledChannel b x (sampledSineNestedTime out second time))).map := by
  dsimp only
  rw [sampledSineNested_reference_phase]
  simp only [Matrix.reindex_apply, Equiv.symm_symm, stateSketchReferenceControlledChannel,
    oracleAngleChannel, stateSketchInertChannel]
  exact sampledSineNested_lifted_phase_conjBranch inert
    (sampledSinePrimitiveIndexEquiv (2 ^ n) inn second) _

/-- The permutation from a fixed workspace number to the active numbering
of one phase query. It is independent of the data, seed and sample window. -/
def sampledSineNestedPhaseRelabel {N W : ℕ} (inert : Inert ≃ Fin W)
    (inn second : Bool) : Equiv.Perm (Fin ((2 * N) * W)) :=
  (sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv N)).symm.trans
    (sampledSineNestedInertNumber inert (sampledSinePrimitiveIndexEquiv N inn second))

omit [DecidableEq J] in
/-- The basis permutation is the identity or a flip of the single active
control. The data coordinate and every inert coordinate are preserved. -/
theorem sampledSineNestedPhaseRelabel_apply {N W : ℕ} (inert : Inert ≃ Fin W)
    (inn second c : Bool) (i : Fin N) (r : Fin W) :
    sampledSineNestedPhaseRelabel (N := N) inert inn second
        (finProdFinEquiv (sampledSineControlledIndexEquiv N (c, i), r)) =
      finProdFinEquiv
        (sampledSineControlledIndexEquiv N
          (if Bool.xor inn second then c else !c, i), r) := by
  let w := (sampledSineNestedWorkspaceSplit (J := J) N).symm ((c, i), inert.symm r)
  have hfixed : sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv N) w =
      finProdFinEquiv (sampledSineControlledIndexEquiv N (c, i), r) := by
    simp [sampledSineNestedInertNumber, w]
  rw [← hfixed]
  simp only [sampledSineNestedPhaseRelabel, Equiv.trans_apply, Equiv.symm_apply_apply]
  cases h : Bool.xor inn second <;>
    simp [sampledSineNestedInertNumber, w, sampledSinePrimitiveIndexEquiv, h]

/-- Apply the permutation matrix corresponding to a numbering change.
Its row at a fixed index selects the entry at the corresponding active index. -/
def stateSketchBasisPermutation {D : ℕ} (σ : Equiv.Perm (Fin D)) : QuantumChannel D D :=
  ⟨conjBranch (permMatrix σ), completelyPositive_conjBranch _,
    trace_conjBranch_unitary _ (permMatrix_mem_unitaryGroup σ)⟩

private theorem stateSketch_phase_number_change {H : Type} {D : ℕ}
    (fixed active : H ≃ Fin D) (U : Matrix H H ℂ) (T : QuantumChannel D D)
    (h : conjBranch (U.submatrix active.symm active.symm) = T.map) :
    let σ := fixed.symm.trans active
    conjBranch (U.submatrix fixed.symm fixed.symm) =
      ((stateSketchBasisPermutation σ).comp (T.comp (stateSketchBasisPermutation σ.symm))).map := by
  let σ := fixed.symm.trans active
  let A := U.submatrix active.symm active.symm
  change conjBranch (U.submatrix fixed.symm fixed.symm) =
    (conjBranch (permMatrix σ)).comp (T.map.comp (conjBranch (permMatrix σ.symm)))
  rw [← h, conjBranch_comp, conjBranch_comp]
  have he : permMatrix σ * (A * permMatrix σ.symm) = U.submatrix fixed.symm fixed.symm := by
    rw [permMatrix_mul, mul_permMatrix]
    ext i j
    simp only [A, σ, Matrix.submatrix_apply, id_eq, Equiv.symm_symm, Equiv.trans_apply,
      Equiv.symm_apply_apply]
  rw [he]

/-- In a single fixed numbering, the physical sampled query is the scheduled
inert phase preceded and followed by its fixed basis changes. -/
theorem sampledSineNested_sampled_phase_fixed_map {n M W : ℕ}
    (inert : Inert ≃ Fin W) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n)))
    (time : ℝ) (w : Fin M → Fin (2 ^ n)) (out inn second : Bool) (q : ℕ) :
    let e := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
    let σ := sampledSineNestedPhaseRelabel (J := J) (N := 2 ^ n) inert inn second
    let U := nestedSampledSineLift (J := J) (sampledSineNestedIdealPrimitive (J := J)
      (fun u => Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist.avg
        (fun j => stateSketchPhasePayoff n b x time j u) w) out inn second q)
    let T := stateSketchInertChannel W
      (stateSketchSampledControlledChannel b x (sampledSineNestedTime out second time) w)
    conjBranch (U.submatrix e.symm e.symm) =
      ((stateSketchBasisPermutation σ).comp (T.comp (stateSketchBasisPermutation σ.symm))).map :=
  stateSketch_phase_number_change _ _ _ _ (sampledSineNested_sampled_phase_inert_map
    inert b x time w out inn second q)

/-- The reference uses exactly the same before and after gates. -/
theorem sampledSineNested_reference_phase_fixed_map {n W : ℕ}
    (inert : Inert ≃ Fin W) (b : Fin (2 ^ n) → ℝ) (x : SignCube (Fin (2 ^ n)))
    (time : ℝ) (out inn second : Bool) (q : ℕ) :
    let e := sampledSineNestedInertNumber inert (sampledSineControlledIndexEquiv (2 ^ n))
    let σ := sampledSineNestedPhaseRelabel (J := J) (N := 2 ^ n) inert inn second
    let U := nestedSampledSineLift (J := J) (sampledSineNestedIdealPrimitive (J := J)
      (fun u => time / Real.sqrt ((2 : ℝ) ^ n) * stateSketchSignedHadamard n b x u)
      out inn second q)
    let T := stateSketchInertChannel W
      (stateSketchReferenceControlledChannel b x (sampledSineNestedTime out second time))
    conjBranch (U.submatrix e.symm e.symm) =
      ((stateSketchBasisPermutation σ).comp (T.comp (stateSketchBasisPermutation σ.symm))).map :=
  stateSketch_phase_number_change _ _ _ _ (sampledSineNested_reference_phase_inert_map
    inert b x time out inn second q)

end
end
end QuantumMachineLearning.Papers.MassiveData26
