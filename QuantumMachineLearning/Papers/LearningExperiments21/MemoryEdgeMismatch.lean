module

public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryEdgeChoi
public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree
import Qatlib.Concepts.CopyEvolution.Discriminate.ControlledCopyEvolution

/-!
# Completely positive fresh-copy maps on memory-tree edges

Fix the retained memory at the parent of an edge. The instrument branch then
acts linearly and completely positively on the fresh-copy operator.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree

open Qatlib.Foundations.PureStateMath (Operator Reg TensorGate)
open Qatlib.Concepts.AdaptiveCP.BranchTrace (CompletelyPositive Instrument)
open Qatlib.Concepts.ChannelTheory.Stinespring (completelyPositive_iff_physlib)
open Qatlib.Concepts.CopyEvolution.Discriminate
  (tensorWithCopyRegister tensorWithCopyRegister_apply completelyPositive_tensorWithCopyRegister)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped BigOperators ComplexOrder

noncomputable section
public section

/-- Hold the retained memory fixed, and pass the fresh operator through the actual branch. -/
def freshEdgeMap {O : Type*} [Fintype O] {d m : ℕ} (I : Instrument O (d * m) m)
    (o : O) (sigma : Operator m) : Operator d →ₗ[ℂ] Operator m :=
  (I.branch o).comp ((MatrixMap.submatrix ℂ (finProdFinEquiv (m := d) (n := m)).symm).comp
    (tensorWithCopyRegister sigma d))

/-- The fresh-copy linearization uses the same tensor order and flattening as the tree. -/
theorem freshEdgeMap_apply {O : Type*} [Fintype O] {d m : ℕ}
    (I : Instrument O (d * m) m) (o : O) (sigma : Operator m) (rho : Operator d) :
    freshEdgeMap I o sigma rho = I.branch o (freshInput rho sigma) := by
  simp only [freshEdgeMap, freshInput, LinearMap.comp_apply, MatrixMap.submatrix_apply,
    tensorWithCopyRegister_apply, TensorGate, Matrix.reindex_apply]

/-- Positive retained memory makes the fresh-copy map completely positive at every edge. -/
theorem freshEdgeMap_cp {O : Type*} [Fintype O] {d m : ℕ}
    (I : Instrument O (d * m) m) (o : O) {sigma : Operator m} (hsigma : sigma.PosSemidef) :
    CompletelyPositive (freshEdgeMap I o sigma) :=
  (completelyPositive_iff_physlib _).mpr
    (((completelyPositive_tensorWithCopyRegister sigma hsigma d).comp
      (MatrixMap.IsCompletelyPositive.submatrix
        (finProdFinEquiv (m := d) (n := m)).symm)).comp
      ((completelyPositive_iff_physlib _).mp (I.cp o)))

/-- The weighted Pauli second moment on an actual chronological memory-tree edge. -/
theorem pauli_trace_norm_moment_at_edge {O : Type*} [Fintype O] {n m : ℕ}
    (e : Reg n ≃ Fin (2 ^ n)) (T : MemoryLearningTree O (2 ^ n) m)
    (history : List O) (outcome : O) :
    let P (a : Fin n → Fin 4) := Matrix.reindex e e (pauliWord a)
    (∑ a : Fin n → Fin 4, (1 / 2 : ℝ) ^ n *
      ((T.instrument history).branch outcome (freshInput (P a) (T.state history))).traceNorm ^ 2) ≤
      (m : ℝ) *
        (Matrix.trace ((T.instrument history).branch outcome (freshInput 1 (T.state history)))).re ^ 2 := by
  let I := T.instrument history
  simpa only [freshEdgeMap_apply, I] using
    memory_edge_pauli_trace_norm_moment e (freshEdgeMap I outcome (T.state history))
      (freshEdgeMap_cp I outcome (T.state_posSemidef history))

end
end
end QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree
