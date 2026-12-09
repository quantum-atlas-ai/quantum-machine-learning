module

public import Qatlib.Concepts.ReferenceError.DensityToRaw.ChannelTraceContraction
public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryLearningTree
import Qatlib.Concepts.ReferenceError.RefTraceError.TensorOperatorNorm
import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
import Mathlib.Tactic.Linarith

/-!
# Hermitian trace-norm contraction through a memory-tree fresh input

This module proves that a rectangular instrument contracts the trace norm of a Hermitian
retained memory after tensoring it with a normalized fresh input. The bound is the single-step
norm estimate behind the memory-edge analysis in the learning-experiments paper.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument instrumentProb sum_instrumentProb)
open Qatlib.Concepts.ReferenceError.DensityToRaw
open Qatlib.Concepts.ReferenceError.RefTraceError (kronecker_sub_right)
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped BigOperators ComplexOrder Kronecker

noncomputable section
public section

/-- The positive spectral part of a Hermitian operator is positive semidefinite. -/
private theorem posPart_posSemidef' {m : ℕ} {X : Operator m} (hX : X.IsHermitian) :
    (HermitianSplit.posPart hX).PosSemidef := by
  unfold HermitianSplit.posPart
  refine (Matrix.posSemidef_diagonal_iff.mpr ?_).mul_mul_conjTranspose_same _
  intro i
  exact RCLike.ofReal_nonneg.mpr (le_max_right (hX.eigenvalues i) 0)

/-- The negative spectral part of a Hermitian operator is positive semidefinite. -/
private theorem negPart_posSemidef' {m : ℕ} {X : Operator m} (hX : X.IsHermitian) :
    (HermitianSplit.negPart hX).PosSemidef := by
  unfold HermitianSplit.negPart
  refine (Matrix.posSemidef_diagonal_iff.mpr ?_).mul_mul_conjTranspose_same _
  intro i
  exact RCLike.ofReal_nonneg.mpr (le_max_right (-hX.eigenvalues i) 0)

/-- An effect and its complement split the real trace of a positive input
into two nonnegative weights. -/
theorem retainedMemoryEffect_trace_re_bounds {m : ℕ} {E X : Operator m}
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) (hX : X.PosSemidef) :
    0 ≤ (Matrix.trace (E * X)).re ∧
      (Matrix.trace (E * X)).re ≤ (Matrix.trace X).re := by
  refine ⟨trace_mul_nonneg hE hX, ?_⟩
  have h := trace_mul_nonneg hEc hX
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

/-- The score of a binary effect on a Hermitian input is bounded in absolute
value by the input's trace norm. -/
theorem retainedMemoryEffect_traceNorm_bound {m : ℕ} {E X : Operator m}
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) (hX : X.IsHermitian) :
    |(Matrix.trace (E * X)).re| ≤ X.traceNorm := by
  let P := HermitianSplit.posPart hX
  let N := HermitianSplit.negPart hX
  have hp : P.PosSemidef := posPart_posSemidef' hX
  have hn : N.PosSemidef := negPart_posSemidef' hX
  have hp' := retainedMemoryEffect_trace_re_bounds hE hEc hp
  have hn' := retainedMemoryEffect_trace_re_bounds hE hEc hn
  have hsplit : (Matrix.trace (E * X)).re =
      (Matrix.trace (E * P)).re - (Matrix.trace (E * N)).re := by
    calc
      _ = (Matrix.trace (E * (P - N))).re :=
        congrArg (fun A => (Matrix.trace (E * A)).re)
          (HermitianSplit.sub_posPart_negPart hX).symm
      _ = _ := by rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hpTrace : P.traceNorm = (Matrix.trace P).re := by
    simpa using congrArg Complex.re hp.traceNorm_eq_trace
  have hnTrace : N.traceNorm = (Matrix.trace N).re := by
    simpa using congrArg Complex.re hn.traceNorm_eq_trace
  calc
    _ = |(Matrix.trace (E * P)).re - (Matrix.trace (E * N)).re| := by rw [hsplit]
    _ ≤ (Matrix.trace P).re + (Matrix.trace N).re := by
      apply abs_le.mpr
      constructor
      · linarith [hp'.1, hp'.2, hn'.1, hn'.2]
      · linarith [hp'.1, hp'.2, hn'.1, hn'.2]
    _ = P.traceNorm + N.traceNorm := by rw [hpTrace, hnTrace]
    _ = X.traceNorm := (HermitianSplit.traceNorm_sub_posPart_negPart hX).symm

/-- A fresh input is linear in its retained-memory argument. -/
private theorem freshInput_sub_right {d m : ℕ} (rho : Operator d) (A B : Operator m) :
    MemoryLearningTree.freshInput rho (A - B) =
      MemoryLearningTree.freshInput rho A - MemoryLearningTree.freshInput rho B := by
  let R := Matrix.reindexLinearEquiv ℂ ℂ
    (finProdFinEquiv (m := d) (n := m)) (finProdFinEquiv (m := d) (n := m))
  change R (rho ⊗ₖ (A - B)) = R (rho ⊗ₖ A) - R (rho ⊗ₖ B)
  rw [← kronecker_sub_right, map_sub]

/-- The sum of output trace norms contracts a Hermitian retained memory when
the same normalized fresh input is used for every outcome. -/
theorem freshInput_instrument_hermitian_traceNorm_sum_le
    {O : Type*} [Fintype O] {d m : ℕ} (I : Instrument O (d * m) m)
    {rho : Operator d} (hrho : IsDensityOperator rho) {X : Operator m}
    (hX : X.IsHermitian) :
    (∑ o, (I.branch o (MemoryLearningTree.freshInput rho X)).traceNorm) ≤
      X.traceNorm := by
  set P : Operator m := HermitianSplit.posPart hX with hPdef
  set N : Operator m := HermitianSplit.negPart hX with hNdef
  have hPPsd : P.PosSemidef := by
    rw [hPdef]
    exact posPart_posSemidef' hX
  have hNPsd : N.PosSemidef := by
    rw [hNdef]
    exact negPart_posSemidef' hX
  have hPF : (MemoryLearningTree.freshInput rho P).PosSemidef :=
    MemoryLearningTree.freshInput_posSemidef hrho.1 hPPsd
  have hNF : (MemoryLearningTree.freshInput rho N).PosSemidef :=
    MemoryLearningTree.freshInput_posSemidef hrho.1 hNPsd
  have hXsplit : P - N = X := by
    rw [hPdef, hNdef]
    exact HermitianSplit.sub_posPart_negPart hX
  have hsplit : MemoryLearningTree.freshInput rho X =
      MemoryLearningTree.freshInput rho P - MemoryLearningTree.freshInput rho N := by
    rw [← hXsplit]
    exact freshInput_sub_right rho P N
  have hbranch (o : O) :
      (I.branch o (MemoryLearningTree.freshInput rho X)).traceNorm ≤
        (I.branch o (MemoryLearningTree.freshInput rho P)).traceNorm +
          (I.branch o (MemoryLearningTree.freshInput rho N)).traceNorm := by
    rw [hsplit, map_sub]
    have htri := Matrix.traceNorm_add_le
      (I.branch o (MemoryLearningTree.freshInput rho P))
      (-(I.branch o (MemoryLearningTree.freshInput rho N)))
    rw [Matrix.traceNorm_neg, ← sub_eq_add_neg] at htri
    exact htri
  have htraceP (o : O) :
      (I.branch o (MemoryLearningTree.freshInput rho P)).traceNorm =
        instrumentProb I (MemoryLearningTree.freshInput rho P) o := by
    have hpos : (I.branch o (MemoryLearningTree.freshInput rho P)).PosSemidef :=
      (I.cp o).positive hPF
    unfold instrumentProb
    simpa using congrArg Complex.re hpos.traceNorm_eq_trace
  have htraceN (o : O) :
      (I.branch o (MemoryLearningTree.freshInput rho N)).traceNorm =
        instrumentProb I (MemoryLearningTree.freshInput rho N) o := by
    have hpos : (I.branch o (MemoryLearningTree.freshInput rho N)).PosSemidef :=
      (I.cp o).positive hNF
    unfold instrumentProb
    simpa using congrArg Complex.re hpos.traceNorm_eq_trace
  have hsumP : ∑ o, instrumentProb I (MemoryLearningTree.freshInput rho P) o =
      (Matrix.trace P).re := by
    rw [sum_instrumentProb, MemoryLearningTree.freshInput_realTrace hrho.2]
  have hsumN : ∑ o, instrumentProb I (MemoryLearningTree.freshInput rho N) o =
      (Matrix.trace N).re := by
    rw [sum_instrumentProb, MemoryLearningTree.freshInput_realTrace hrho.2]
  have hnormP : P.traceNorm = (Matrix.trace P).re := by
    simpa using congrArg Complex.re hPPsd.traceNorm_eq_trace
  have hnormN : N.traceNorm = (Matrix.trace N).re := by
    simpa using congrArg Complex.re hNPsd.traceNorm_eq_trace
  calc
    (∑ o, (I.branch o (MemoryLearningTree.freshInput rho X)).traceNorm)
      ≤ ∑ o, ((I.branch o (MemoryLearningTree.freshInput rho P)).traceNorm +
          (I.branch o (MemoryLearningTree.freshInput rho N)).traceNorm) :=
        Finset.sum_le_sum (fun o _ => hbranch o)
    _ = (∑ o, instrumentProb I (MemoryLearningTree.freshInput rho P) o) +
        (∑ o, instrumentProb I (MemoryLearningTree.freshInput rho N) o) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun o _ => by rw [htraceP o, htraceN o])
    _ = (Matrix.trace P).re + (Matrix.trace N).re := by
          rw [hsumP, hsumN]
    _ = P.traceNorm + N.traceNorm := by
          rw [hnormP, hnormN]
    _ = X.traceNorm := (HermitianSplit.traceNorm_sub_posPart_negPart hX).symm

set_option maxHeartbeats 800000 in
/-- Across any selected outcomes of a common instrument, changing the fresh
input adds at most the corresponding edge gaps to the previous memory error. -/
theorem MemoryLearningTree.sum_selected_child_state_gap_le
    {O : Type*} [Fintype O] {d m : ℕ} (T U : MemoryLearningTree O d m)
    (hpolicy : T.instrument = U.instrument) (history : List O) (selected : Finset O) :
    (∑ o ∈ selected, (T.state (history ++ [o]) - U.state (history ++ [o])).traceNorm) ≤
      (∑ o ∈ selected, ((T.instrument history).branch o (freshInput T.rho (T.state history)) -
        (T.instrument history).branch o (freshInput U.rho (T.state history))).traceNorm) +
      (T.state history - U.state history).traceNorm := by
  let I := T.instrument history
  let A (o : O) :=
    I.branch o (freshInput T.rho (T.state history)) -
      I.branch o (freshInput U.rho (T.state history))
  let B (o : O) := I.branch o (freshInput U.rho (T.state history - U.state history))
  have hstep (o : O) : T.state (history ++ [o]) - U.state (history ++ [o]) = A o + B o := by
    rw [T.state_append_singleton, U.state_append_singleton, ← hpolicy]
    simp only [A, B, I, freshInput_sub_right, map_sub, sub_add_sub_cancel]
  have htail : (∑ o ∈ selected, (B o).traceNorm) ≤ (T.state history - U.state history).traceNorm := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ selected)
      (fun o _ _ => Matrix.traceNorm_nonneg (B o))).trans ?_
    exact freshInput_instrument_hermitian_traceNorm_sum_le I U.rho_density
      ((T.state_posSemidef history).isHermitian.sub (U.state_posSemidef history).isHermitian)
  calc
    _ ≤ ∑ o ∈ selected, ((A o).traceNorm + (B o).traceNorm) := by
      apply Finset.sum_le_sum
      intro o _
      rw [hstep]
      exact Matrix.traceNorm_add_le (A o) (B o)
    _ = (∑ o ∈ selected, (A o).traceNorm) + ∑ o ∈ selected, (B o).traceNorm := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl htail

/-- The same memory recursion holds for the sum over all outcomes. -/
theorem MemoryLearningTree.sum_child_state_gap_le
    {O : Type*} [Fintype O] {d m : ℕ} (T U : MemoryLearningTree O d m)
    (hpolicy : T.instrument = U.instrument) (history : List O) :
    (∑ o, (T.state (history ++ [o]) - U.state (history ++ [o])).traceNorm) ≤
      (∑ o, ((T.instrument history).branch o (freshInput T.rho (T.state history)) -
        (T.instrument history).branch o (freshInput U.rho (T.state history))).traceNorm) +
      (T.state history - U.state history).traceNorm :=
  T.sum_selected_child_state_gap_le U hpolicy history Finset.univ

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
