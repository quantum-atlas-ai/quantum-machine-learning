module

public import QuantumMachineLearning.Papers.InformationBounds21.PauliDepolarization

/-!
# The memory marginal is preserved by a trace-preserving local query

Lemma 1 of arXiv:2101.02464v2 is a statement about a map from a possibly
different input dimension to the query output. Viewing a joint matrix as
memory-indexed blocks gives the result on arbitrary inputs, including
entangled states.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open scoped BigOperators

noncomputable section
@[expose] public section

/-- Applying an input-to-output linear process on the query register alone.
The memory indices form blocks and are unaffected by the process. -/
def liftLocalQuery {I O R : Type*} (T : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ) :
    Matrix (I × R) (I × R) ℂ →ₗ[ℂ] Matrix (O × R) (O × R) ℂ where
  toFun A p q := T (fun i j => A (i, p.2) (j, q.2)) p.1 q.1
  map_add' A B := by
    ext p q
    let a : Matrix I I ℂ := fun i j => A (i, p.2) (j, q.2)
    let b : Matrix I I ℂ := fun i j => B (i, p.2) (j, q.2)
    change T (a + b) p.1 q.1 = _
    exact congrArg (fun M : Matrix O O ℂ => M p.1 q.1) (T.map_add a b)
  map_smul' c A := by
    ext p q
    let a : Matrix I I ℂ := fun i j => A (i, p.2) (j, q.2)
    change T (c • a) p.1 q.1 = _
    exact congrArg (fun M : Matrix O O ℂ => M p.1 q.1) (T.map_smul c a)

/-- Lemma 1. Tracing out the output of the query leaves the same memory
marginal as tracing out the input before the query. -/
theorem liftLocalQuery_retained_marginal {I O R : Type*} [Fintype I] [Fintype O]
    (T : Matrix I I ℂ →ₗ[ℂ] Matrix O O ℂ) (hT : ∀ B, (T B).trace = B.trace)
    (A : Matrix (I × R) (I × R) ℂ) (r s : R) :
    (∑ o : O, liftLocalQuery T A (o, r) (o, s)) = ∑ i : I, A (i, r) (i, s) :=
  hT (fun i j => A (i, r) (j, s))

/-- A pair of competing trace-preserving processes produce identical
memory marginals, as required by the successive-query bound. -/
theorem localQuery_agrees_on_retained_memory {I R : Type*} [Fintype I] {n : ℕ}
    (T U : Matrix I I ℂ →ₗ[ℂ] Matrix (Reg n) (Reg n) ℂ)
    (hT : ∀ B, (T B).trace = B.trace) (hU : ∀ B, (U B).trace = B.trace)
    (A : Matrix (I × R) (I × R) ℂ) (r s : R) :
    (returnedRegisterBlock (liftLocalQuery T A) r s).trace =
      (returnedRegisterBlock (liftLocalQuery U A) r s).trace :=
  (liftLocalQuery_retained_marginal T hT A r s).trans
    (liftLocalQuery_retained_marginal U hU A r s).symm

end
end
end QuantumMachineLearning.Papers.InformationBounds21
