module

public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn

/-!
# Finite adaptive learning trees with unnormalized quantum memory

This module formalizes the physical state update in (G3) and (G4) of
`Quantum advantage in learning from experiments` and Definition 6.1 of
`Exponential separations between learning with and without quantum memory`. A fresh density
operator is placed before the retained, generally unnormalized memory in source order. The product
index is flattened by `finProdFinEquiv`, and a rectangular quantum instrument returns only the
memory register.

Every fixed depth gives a finite outcome tree. Prefix masses are the real traces of the actual
unnormalized memory operators; they are conserved by `Instrument.total` and therefore define a
finite probability law on complete outcome paths. Zero-mass branches need no conditional-state
division, and depth zero consists of the empty transcript with mass one.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators ComplexOrder Kronecker

noncomputable section
public section

/-- A finite-outcome adaptive memory protocol with normalized fresh and initial states. The
instrument at history `h` accepts the flattened fresh-copy/memory input of dimension `d * m` and
returns the retained memory of dimension `m`. -/
structure MemoryLearningTree (O : Type*) [Fintype O] (d m : ℕ) where
  rho : Operator d
  rho_density : IsDensityOperator rho
  initial : Operator m
  initial_density : IsDensityOperator initial
  instrument : List O → Instrument O (d * m) m

namespace MemoryLearningTree

variable {O : Type*} [Fintype O] {d m : ℕ}

/-- The actual fresh-copy input `ρ ⊗ₖ Σ`, flattened from `Fin d × Fin m` to `Fin (d * m)` without
padding or changing the source factor order. -/
@[expose] def freshInput (rho : Operator d) (sigma : Operator m) : Operator (d * m) :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (rho ⊗ₖ sigma)

/-- Positive semidefiniteness of the fresh-copy input follows from Kronecker positivity and
transport through the finite product reindexing. -/
theorem freshInput_posSemidef {rho : Operator d} {sigma : Operator m}
    (hrho : rho.PosSemidef) (hsigma : sigma.PosSemidef) :
    (freshInput rho sigma).PosSemidef := by
  rw [freshInput, Matrix.reindex_apply]
  exact (hrho.kronecker hsigma).submatrix finProdFinEquiv.symm

/-- Flattening preserves the trace, which is the product of the fresh and retained traces. -/
theorem trace_freshInput (rho : Operator d) (sigma : Operator m) :
    Matrix.trace (freshInput rho sigma) = Matrix.trace rho * Matrix.trace sigma := by
  have hreindex :
      Matrix.trace (Matrix.reindex finProdFinEquiv finProdFinEquiv (rho ⊗ₖ sigma)) =
        Matrix.trace (rho ⊗ₖ sigma) := by
    simp only [Matrix.trace, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diag_apply]
    exact Equiv.sum_comp (finProdFinEquiv (m := d) (n := m)).symm
      (fun i : Fin d × Fin m => (rho ⊗ₖ sigma) i i)
  rw [freshInput, hreindex, Matrix.trace_kronecker]

/-- A normalized fresh state leaves the real trace of an arbitrary retained memory unchanged. -/
theorem freshInput_realTrace {rho : Operator d} {sigma : Operator m}
    (hrho : Matrix.trace rho = 1) :
    (Matrix.trace (freshInput rho sigma)).re = (Matrix.trace sigma).re := by
  rw [trace_freshInput, hrho, one_mul]

/-- Auxiliary recursion on a reversed transcript. At `outcome :: reversedPrefix`, the instrument
is selected by the actual chronological prefix `reversedPrefix.reverse`. -/
private def stateReverse (T : MemoryLearningTree O d m) : List O → Operator m
  | [] => T.initial
  | outcome :: reversedPrefix =>
      (T.instrument reversedPrefix.reverse).branch outcome
        (freshInput T.rho (stateReverse T reversedPrefix))

/-- The unnormalized memory at a chronological outcome history. -/
def state (T : MemoryLearningTree O d m) (history : List O) : Operator m :=
  stateReverse T history.reverse

/-- The root memory is the normalized initial state supplied by the protocol. -/
theorem state_nil (T : MemoryLearningTree O d m) : T.state [] = T.initial := by
  simp [state, stateReverse]

/-- The G4 update: extending a transcript applies the branch selected at the actual previous
prefix to a fresh copy tensored with the current unnormalized memory. -/
theorem state_append_singleton (T : MemoryLearningTree O d m) (history : List O) (outcome : O) :
    T.state (history ++ [outcome]) =
      (T.instrument history).branch outcome (freshInput T.rho (T.state history)) := by
  simp [state, stateReverse]

/-- Every reversed-prefix memory is positive semidefinite, without normalizing any branch. -/
private theorem stateReverse_posSemidef (T : MemoryLearningTree O d m)
    (reversedPrefix : List O) : (stateReverse T reversedPrefix).PosSemidef := by
  induction reversedPrefix with
  | nil => exact T.initial_density.1
  | cons outcome reversedPrefix ih =>
      exact ((T.instrument reversedPrefix.reverse).cp outcome).positive
        (freshInput_posSemidef T.rho_density.1 ih)

/-- Every chronological-prefix memory is positive semidefinite. -/
theorem state_posSemidef (T : MemoryLearningTree O d m) (history : List O) :
    (T.state history).PosSemidef := by
  exact stateReverse_posSemidef T history.reverse

/-- The probability mass of a transcript is the real trace of its actual unnormalized memory. -/
@[expose] def prefixMass (T : MemoryLearningTree O d m) (history : List O) : ℝ :=
  (Matrix.trace (T.state history)).re

/-- Prefix masses are nonnegative, including branches whose mass is exactly zero. -/
theorem prefixMass_nonneg (T : MemoryLearningTree O d m) (history : List O) :
    0 ≤ T.prefixMass history := by
  exact (RCLike.nonneg_iff.mp (T.state_posSemidef history).trace_nonneg).1

/-- The empty transcript has unit mass because the initial memory is normalized. -/
theorem prefixMass_nil (T : MemoryLearningTree O d m) : T.prefixMass [] = 1 := by
  rw [prefixMass, state_nil, T.initial_density.2]
  rfl

/-- Instrument totality conserves the sum of all child real traces at every actual prefix. -/
theorem sum_prefixMass_append_singleton (T : MemoryLearningTree O d m) (history : List O) :
    ∑ outcome, T.prefixMass (history ++ [outcome]) = T.prefixMass history := by
  simp only [prefixMass, state_append_singleton]
  change (∑ outcome, instrumentProb (T.instrument history)
    (freshInput T.rho (T.state history)) outcome) = (Matrix.trace (T.state history)).re
  rw [sum_instrumentProb, freshInput_realTrace T.rho_density.2]

/-- Split a nonempty finite path into its chronological prefix and final outcome. -/
private def pathSplitEquiv (O : Type*) (t : ℕ) :
    (Fin (t + 1) → O) ≃ (Fin t → O) × O where
  toFun path := (Fin.init path, path (Fin.last t))
  invFun pair := Fin.snoc pair.1 pair.2
  left_inv path := Fin.snoc_init_self path
  right_inv pair := by
    cases pair
    simp

omit [Fintype O] in
/-- Converting a finite path to a list preserves its initial segment and final outcome. -/
private theorem list_ofFn_eq_init_append_last {t : ℕ} (path : Fin (t + 1) → O) :
    List.ofFn path = List.ofFn (Fin.init path) ++ [path (Fin.last t)] := by
  change List.ofFn path = List.ofFn (fun i : Fin t => path i.castSucc) ++ [path (Fin.last t)]
  simpa only [List.concat_eq_append] using List.ofFn_succ' path

/-- Summing a transcript function at depth `t+1` amounts to summing first
over the length-`t` transcript and then over the last outcome. -/
theorem sum_paths_succ {V : Type*} [AddCommMonoid V] (f : List O → V) (t : ℕ) :
    (∑ path : Fin (t + 1) → O, f (List.ofFn path)) =
      ∑ path : Fin t → O, ∑ o : O, f (List.ofFn path ++ [o]) := by
  simp_rw [list_ofFn_eq_init_append_last]
  calc
    _ = ∑ pair : (Fin t → O) × O, f (List.ofFn pair.1 ++ [pair.2]) :=
      Equiv.sum_comp (pathSplitEquiv O t) (fun pair => f (List.ofFn pair.1 ++ [pair.2]))
    _ = _ := Fintype.sum_prod_type _

/-- The full-branch mass of a finite path is the mass of its chronological transcript. -/
def pathMass (T : MemoryLearningTree O d m) {t : ℕ} (path : Fin t → O) : ℝ :=
  T.prefixMass (List.ofFn path)

/-- Full-branch masses at every fixed depth sum to one; the depth-zero case is the empty path. -/
theorem sum_pathMass (T : MemoryLearningTree O d m) (t : ℕ) :
    ∑ path : Fin t → O, T.pathMass path = 1 := by
  induction t with
  | zero =>
      rw [Fintype.sum_unique]
      change T.prefixMass (List.ofFn (default : Fin 0 → O)) = 1
      rw [List.ofFn_zero, prefixMass_nil]
  | succ t ih =>
      calc
        (∑ path : Fin (t + 1) → O, T.pathMass path) =
            ∑ hist : Fin t → O, ∑ outcome : O,
              T.prefixMass (List.ofFn hist ++ [outcome]) :=
          sum_paths_succ T.prefixMass t
        _ = ∑ hist : Fin t → O, T.pathMass hist := by
          apply Finset.sum_congr rfl
          intro hist _
          exact T.sum_prefixMass_append_singleton (List.ofFn hist)
        _ = 1 := ih

/-- The sum of reference prefix masses over all transcripts at a fixed depth. -/
theorem sum_prefixMass_at_depth (T : MemoryLearningTree O d m) (t : ℕ) :
    (∑ path : Fin t → O, T.prefixMass (List.ofFn path)) = 1 := by
  simpa only [pathMass] using T.sum_pathMass t

/-- The normalized finite distribution on length-`t` paths induced by the conserved physical
prefix masses. Zero-mass paths remain zero and are never independently renormalized. -/
def pathLaw (T : MemoryLearningTree O d m) (t : ℕ) : FinDist (Fin t → O) where
  prob := T.pathMass
  nonneg path := T.prefixMass_nonneg (List.ofFn path)
  sum_one := T.sum_pathMass t

/-- The path-law probability is definitionally the trace mass of the corresponding memory. -/
theorem pathLaw_prob (T : MemoryLearningTree O d m) {t : ℕ} (path : Fin t → O) :
    (T.pathLaw t).prob path = (Matrix.trace (T.state (List.ofFn path))).re := by
  simp only [pathLaw, pathMass, prefixMass]

/-- At depth zero the unique empty path has probability one. -/
theorem pathLaw_zero_prob (T : MemoryLearningTree O d m) (path : Fin 0 → O) :
    (T.pathLaw 0).prob path = 1 := by
  rw [pathLaw_prob, List.ofFn_zero]
  simpa only [prefixMass] using T.prefixMass_nil

end MemoryLearningTree
end
end
end QuantumMachineLearning.Papers.LearningExperiments21
