module

public import Qatlib.Concepts.SchattenDiamond.DiamondNorm.FiniteDiamondNorm
public import Qatlib.Concepts.ReferenceError.RefTraceError.TensorLeft
public import QuantumMachineLearning.Papers.MassiveData26.StreamQueryComposition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!

# Inert registers preserve the phase-query error bound

A data map extended by an identity register can be tested against any
additional reference. Reassociating the two reference registers reduces that
test to one application of the original map with a larger reference.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ReferenceError.RefTraceError (tensorLeft_smul tensorLeft_sum tensorLeft_trace_map)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm
open Qatlib.Foundations.PureStateMath (Operator)
open scoped ComplexOrder

noncomputable section
@[expose] public section

/-- Extend the map by an inert register and number the pair of data and inert
coordinates using the standard finite product equivalence. -/
def stateSketchInertRegister {D E : ℕ} (S : ℕ) (T : Operator D →ₗ[ℂ] Operator E) :
    Operator (D * S) →ₗ[ℂ] Operator (E * S) where
  toFun A :=
    let d : Fin D × Fin S ≃ Fin (D * S) := finProdFinEquiv
    let e : Fin E × Fin S ≃ Fin (E * S) := finProdFinEquiv
    (tensorLeft T (A.submatrix d d)).submatrix e.symm e.symm
  map_add' A B := by
    ext i j
    let d : Fin D × Fin S ≃ Fin (D * S) := finProdFinEquiv
    let e : Fin E × Fin S ≃ Fin (E * S) := finProdFinEquiv
    let x := e.symm i
    let y := e.symm j
    let block (V : Operator (D * S)) : Operator D :=
      fun a b => V (d (a, x.2)) (d (b, y.2))
    change T (block (A + B)) x.1 y.1 = (T (block A) + T (block B)) x.1 y.1
    rw [show block (A + B) = block A + block B from rfl, map_add]
  map_smul' c A := by
    ext i j
    let d : Fin D × Fin S ≃ Fin (D * S) := finProdFinEquiv
    let e : Fin E × Fin S ≃ Fin (E * S) := finProdFinEquiv
    let x := e.symm i
    let y := e.symm j
    let block (V : Operator (D * S)) : Operator D :=
      fun a b => V (d (a, x.2)) (d (b, y.2))
    change T (block (c • A)) x.1 y.1 = (c • T (block A)) x.1 y.1
    rw [show block (c • A) = c • block A from rfl, map_smul]

/-- Regroup the reference coordinates as one product register. -/
def stateSketchRegisterAssoc (D S R : ℕ) :
    (Fin D × Fin (S * R)) ≃ (Fin (D * S) × Fin R) :=
  ((Equiv.prodCongr (Equiv.refl (Fin D)) (finProdFinEquiv (m := S) (n := R)).symm).trans
    (Equiv.prodAssoc (Fin D) (Fin S) (Fin R)).symm).trans
    (Equiv.prodCongr (finProdFinEquiv (m := D) (n := S)) (Equiv.refl (Fin R)))

/-- On an arbitrary complex test input, two applications of the reference
extension agree with one extension after regrouping the references. -/
theorem stateSketchInertRegister_tensorLeft {D E S R : ℕ} (T : Operator D →ₗ[ℂ] Operator E)
    (X : Matrix (Fin (D * S) × Fin R) (Fin (D * S) × Fin R) ℂ) :
    (tensorLeft (stateSketchInertRegister S T) X).submatrix
        (stateSketchRegisterAssoc E S R) (stateSketchRegisterAssoc E S R) =
      tensorLeft T (X.submatrix (stateSketchRegisterAssoc D S R)
        (stateSketchRegisterAssoc D S R)) := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp [stateSketchRegisterAssoc, stateSketchInertRegister, tensorLeft]
  rfl

/-- The same finite diamond error budget holds after adjoining an inert
register. This applies to the enlarged workspaces of the CPP phase queries. -/
theorem stateSketchInertRegister_diamond_norm_le {D E : ℕ} (S : ℕ)
    (T : Operator D →ₗ[ℂ] Operator E) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : finiteDiamondNorm T ≤ ENNReal.ofReal δ) :
    finiteDiamondNorm (stateSketchInertRegister S T) ≤ ENNReal.ofReal δ := by
  apply (finiteDiamondNorm_le_iff_uniform _ _ _ δ hδ).2
  intro R X
  let ed := stateSketchRegisterAssoc D S R
  let ee := stateSketchRegisterAssoc E S R
  have hd := diamond_traceNorm_reindex ed.symm X
  have he := diamond_traceNorm_reindex ee.symm
    (tensorLeft (stateSketchInertRegister S T) X)
  change (X.submatrix ed ed).traceNorm = X.traceNorm at hd
  change ((tensorLeft (stateSketchInertRegister S T) X).submatrix ee ee).traceNorm =
    (tensorLeft (stateSketchInertRegister S T) X).traceNorm at he
  rw [← he, stateSketchInertRegister_tensorLeft, ← hd]
  exact (finiteDiamondNorm_le_iff_uniform D E T δ hδ).1 h (S * R) (X.submatrix ed ed)

/-- Regroup the additional workspace and the reference in the
reference-first convention used by complete positivity. -/
def stateSketchRegisterAmplificationEquiv (D S R : ℕ) :
    (Fin R × Fin (D * S)) ≃ (Fin (S * R) × Fin D) :=
  ((Equiv.prodComm (Fin R) (Fin (D * S))).trans
    (stateSketchRegisterAssoc D S R).symm).trans (Equiv.prodComm (Fin D) (Fin (S * R)))

/-- The extended map acts on the data block of every matrix, including
blocks correlated across the workspace and reference. -/
theorem stateSketchInertRegister_amplification {D E S R : ℕ} (T : Operator D →ₗ[ℂ] Operator E)
    (A : Matrix (Fin R × Fin (D * S)) (Fin R × Fin (D * S)) ℂ) :
    let d := stateSketchRegisterAmplificationEquiv D S R
    let e := stateSketchRegisterAmplificationEquiv E S R
    ChannelAmplification (stateSketchInertRegister S T) R A =
      (ChannelAmplification T (S * R) (A.submatrix d.symm d.symm)).submatrix e e := by
  dsimp only
  ext x y
  simp [ChannelAmplification, stateSketchInertRegister, tensorLeft,
    stateSketchRegisterAmplificationEquiv, stateSketchRegisterAssoc]
  rfl

/-- Physically adjoining the identity workspace preserves complete
positivity and trace preservation. -/
def stateSketchInertChannel {D E : ℕ} (S : ℕ) (T : QuantumChannel D E) :
    QuantumChannel (D * S) (E * S) where
  map := stateSketchInertRegister S T.map
  completelyPositive := by
    intro R A hA
    rw [stateSketchInertRegister_amplification]
    exact (T.completelyPositive (S * R) _ (hA.submatrix
      (stateSketchRegisterAmplificationEquiv D S R).symm)).submatrix
      (stateSketchRegisterAmplificationEquiv E S R)
  tracePreserving := by
    intro A
    let d : Fin D × Fin S ≃ Fin (D * S) := finProdFinEquiv
    let e : Fin E × Fin S ≃ Fin (E * S) := finProdFinEquiv
    change ((tensorLeft T.map (A.submatrix d d)).submatrix e.symm e.symm).trace = A.trace
    calc
      _ = (tensorLeft T.map (A.submatrix d d)).trace := by
        exact e.symm.sum_comp (fun i => tensorLeft T.map (A.submatrix d d) i i)
      _ = (A.submatrix d d).trace := tensorLeft_trace_map T.map T.tracePreserving _
      _ = _ := d.sum_comp (fun i => A i i)

/-- Finite weighted channel maps commute with adding an identity workspace. -/
theorem stateSketchInertRegister_weighted_sum {D E S : ℕ} {I : Type} [Fintype I]
    (c : I → ℂ) (T : I → Operator D →ₗ[ℂ] Operator E) :
    stateSketchInertRegister S (∑ i, c i • T i) = ∑ i, c i • stateSketchInertRegister S (T i) := by
  ext A a b
  simp only [stateSketchInertRegister, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    LinearMap.smul_apply, tensorLeft_sum, tensorLeft_smul, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.submatrix_apply]

/-- Averaging the physical expanded channels and appending the workspace to
their averaged channel give the same map. -/
theorem stateSketchInertChannel_mean_map {D S : ℕ} {I : Type} [Fintype I]
    (p : FinDist I) (T : I → QuantumChannel D D) :
    (oracleChannelMean p (fun i => stateSketchInertChannel S (T i))).map =
      stateSketchInertRegister S (oracleChannelMean p T).map := by
  rw [oracleChannelMean_map, oracleChannelMean_map, stateSketchInertRegister_weighted_sum]
  rfl

/-- The conditional mean of an expanded real phase query has the same
error budget as the small-register channel on that conditional law. -/
theorem stateSketchInertChannel_mean_diamond_le {D S : ℕ} {I : Type} [Fintype I]
    (p : FinDist I) (T V : I → QuantumChannel D D) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : finiteDiamondNorm ((oracleChannelMean p T).map - (oracleChannelMean p V).map) ≤
      ENNReal.ofReal δ) :
    finiteDiamondNorm ((oracleChannelMean p (fun i => stateSketchInertChannel S (T i))).map -
      (oracleChannelMean p (fun i => stateSketchInertChannel S (V i))).map) ≤ ENNReal.ofReal δ := by
  rw [stateSketchInertChannel_mean_map, stateSketchInertChannel_mean_map]
  have hsub (A B : Operator D →ₗ[ℂ] Operator D) :
      stateSketchInertRegister S (A - B) = stateSketchInertRegister S A - stateSketchInertRegister S B := by
    ext X i j
    simp only [stateSketchInertRegister, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      diamond_tensorLeft_map_sub, Matrix.submatrix_apply, Matrix.sub_apply]
  rw [← hsub]
  exact stateSketchInertRegister_diamond_norm_le S _ hδ h

end
end
end QuantumMachineLearning.Papers.MassiveData26
