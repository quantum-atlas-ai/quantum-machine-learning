module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationLocalAnswers

/-!

# Finite trees with a fixed query budget

A tree is finite and typed by its query depth. Reading a fixed ordered
batch of oracle addresses consumes exactly the batch length. Early
output is represented by a constant padded tree, and tree evaluation
can be expressed by the published adaptive decision-tree interface.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (independent)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (independent_expect_coord)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- Complete binary oracle trees of a prescribed depth. -/
def BoundedOracleTree (σ Z : Type) : ℕ → Type
  | 0 => Z
  | n + 1 => σ × (BoundedOracleTree σ Z n × BoundedOracleTree σ Z n)

instance {σ Z : Type} [Fintype σ] [Fintype Z] (d : ℕ) : Fintype (BoundedOracleTree σ Z d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Z)
  | succ n ih =>
    let _ : Fintype (BoundedOracleTree σ Z n) := ih
    exact inferInstanceAs (Fintype (σ × (BoundedOracleTree σ Z n × BoundedOracleTree σ Z n)))

namespace BoundedOracleTree

variable {σ Z : Type}

/-- Run a fixed-depth tree on the indicated oracle. -/
def eval (o : σ → Bool) : (d : ℕ) → BoundedOracleTree σ Z d → Z
  | 0, z => z
  | d + 1, node => eval o d (if o node.1 then node.2.2 else node.2.1)

/-- Change the budget index by equality. -/
def cast {d e : ℕ} (h : d = e) (tree : BoundedOracleTree σ Z d) : BoundedOracleTree σ Z e :=
  h ▸ tree

/-- Changing the index of a tree does not affect its evaluation. -/
theorem eval_cast (o : σ → Bool) {d e : ℕ} (h : d = e) (t : BoundedOracleTree σ Z d) :
    eval o e (cast h t) = eval o d t := by
  subst e
  rfl

/-- A halted tree returns a constant and pads unused queries. -/
def constant (dummy : σ) (z : Z) : (d : ℕ) → BoundedOracleTree σ Z d
  | 0 => z
  | d + 1 => (dummy, constant dummy z d, constant dummy z d)

/-- Unused queries do not change a constant result. -/
theorem eval_constant (o : σ → Bool) (dummy : σ) (z : Z) (d : ℕ) :
    eval o d (constant dummy z d) = z := by
  induction d with
  | zero => rfl
  | succ d ih => cases h : o dummy <;> simpa only [eval, constant, h, Bool.false_eq_true, ite_false, ite_true] using ih

/-- Increase a bound by prepending dummy queries whose answers are ignored. -/
def pad (dummy : σ) {d : ℕ} (t : BoundedOracleTree σ Z d) : (extra : ℕ) → BoundedOracleTree σ Z (d + extra)
  | 0 => t
  | extra + 1 => (dummy, pad dummy t extra, pad dummy t extra)

/-- Padding preserves the evaluated result of a tree. -/
theorem eval_pad (o : σ → Bool) (dummy : σ) {d : ℕ} (t : BoundedOracleTree σ Z d) (extra : ℕ) :
    eval o (d + extra) (pad dummy t extra) = eval o d t := by
  induction extra with
  | zero => rfl
  | succ e ih =>
    change eval o (d + e) (if o dummy then pad dummy t e else pad dummy t e) = _
    rw [ite_self]
    exact ih

/-- Prepend a fixed batch of queries, with subtrees indexed by their
complete ordered vector of answers. -/
def prependQueries {q : ℕ} : (n : ℕ) → (Fin n → σ) →
      ((Fin n → Bool) → BoundedOracleTree σ Z q) → BoundedOracleTree σ Z (q + n)
  | 0, _, tail => tail Fin.elim0
  | n + 1, addresses, tail =>
    (addresses 0, prependQueries n (fun i => addresses i.succ) (fun w => tail (Fin.cons false w)),
      prependQueries n (fun i => addresses i.succ) (fun w => tail (Fin.cons true w)))

/-- Batch queries select the subtree at the actual oracle answer word. -/
theorem eval_prependQueries (o : σ → Bool) {q : ℕ} (n : ℕ) (addresses : Fin n → σ)
    (tail : (Fin n → Bool) → BoundedOracleTree σ Z q) :
    eval o (q + n) (prependQueries n addresses tail) =
      eval o q (tail (fun i => o (addresses i))) := by
  induction n with
  | zero =>
    have he : (fun i : Fin 0 => o (addresses i)) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [he]
    rfl
  | succ n ih =>
    change eval o (q + n) (if o (addresses 0) then
      prependQueries n (fun i => addresses i.succ) (fun w => tail (Fin.cons true w))
      else prependQueries n (fun i => addresses i.succ) (fun w => tail (Fin.cons false w))) = _
    by_cases h : o (addresses 0)
    · rw [ite_eq_left h, ih]
      have he : Fin.cons true (fun i : Fin n => o (addresses i.succ)) = fun i => o (addresses i) := by
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simpa only [Fin.cons_zero] using h.symm
      rw [he]
    · rw [ite_eq_right h, ih]
      have he : Fin.cons false (fun i : Fin n => o (addresses i.succ)) = fun i => o (addresses i) := by
        funext i
        refine Fin.cases ?_ (fun _ => rfl) i
        simpa only [Fin.cons_zero] using (Bool.eq_false_of_not_eq_true h).symm
      rw [he]

/-- Next query given an explicit answer history. The fallback is used
only when the history is already at a leaf. -/
def queryAt (dummy : σ) : (d : ℕ) → BoundedOracleTree σ Z d → List Bool → σ
  | 0, _, _ => dummy
  | _ + 1, t, [] => t.1
  | d + 1, t, b :: rest => queryAt dummy d (if b then t.2.2 else t.2.1) rest

/-- Read the result at the supplied answer history. -/
def outputAt (fallback : Z) : (d : ℕ) → BoundedOracleTree σ Z d → List Bool → Z
  | 0, z, _ => z
  | _ + 1, _, [] => fallback
  | d + 1, t, b :: rest => outputAt fallback d (if b then t.2.2 else t.2.1) rest

/-- Produce the ordered answer history of a query function. -/
def answerHistory (query : List Bool → σ) (o : σ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => answerHistory query o n ++ [o (query (answerHistory query o n))]

/-- The history of a nonleaf tree begins with the root answer and
continues in the selected subtree. -/
theorem answerHistory_succ (dummy : σ) (o : σ → Bool) {d : ℕ}
    (t : BoundedOracleTree σ Z (d + 1)) (n : ℕ) :
    answerHistory (queryAt dummy (d + 1) t) o (n + 1) =
      o t.1 :: answerHistory (queryAt dummy d (if o t.1 then t.2.2 else t.2.1)) o n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let q := queryAt dummy (d + 1) t
    let r := queryAt dummy d (if o t.1 then t.2.2 else t.2.1)
    change answerHistory q o (n + 1) ++ [o (q (answerHistory q o (n + 1)))] =
      o t.1 :: (answerHistory r o n ++ [o (r (answerHistory r o n))])
    have h : answerHistory q o (n + 1) = o t.1 :: answerHistory r o n := ih
    rw [h]
    rfl

/-- At full depth the transcript interface reads the structural
evaluation of the tree. -/
theorem eval_eq_outputAt (dummy : σ) (fallback : Z) (o : σ → Bool) (d : ℕ)
    (t : BoundedOracleTree σ Z d) :
    outputAt fallback d t (answerHistory (queryAt dummy d t) o d) = eval o d t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [answerHistory_succ]
    exact ih (if o t.1 then t.2.2 else t.2.1)

end BoundedOracleTree

/-- Equality of all finite expectations implies equality of the laws. -/
theorem finiteLaw_ext_of_expect {X : Type} [Fintype X] [DecidableEq X] (p q : FinDist X)
    (h : ∀ f : X → ℝ, p.expect f = q.expect f) : p = q := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro x
  simpa only [FinDist.expect, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using h (fun y => if y = x then 1 else 0)

/-- Only the selected continuation of an independently sampled family
of subtrees affects the evaluated law. -/
theorem observe_independent_at {I X : Type} [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] (p : I → FinDist X) (i : I) :
    observe (independent p) (fun family => family i) = p i :=
  finiteLaw_ext_of_expect _ _ (fun f => (observe_expect _ _ _).trans (independent_expect_coord p i f))

/-- Expectation of a mixture averages the conditional expectations. -/
theorem finiteMixtureLaw_expect {A X : Type} [Fintype A] [Fintype X]
    (p : FinDist A) (q : A → FinDist X) (f : X → ℝ) :
    (finiteMixtureLaw p q).expect f = p.expect (fun a => (q a).expect f) := by
  simp only [finiteMixtureLaw, observe_expect, conditionalPairLaw_expect]

/-- A readout of a mixed law can be applied to each conditional law
before mixing. -/
theorem observe_finiteMixtureLaw {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : FinDist A) (q : A → FinDist X) (f : X → Y) :
    observe (finiteMixtureLaw p q) f = finiteMixtureLaw p (fun a => observe (q a) f) := by
  apply finiteLaw_ext_of_expect
  intro g
  simp only [finiteMixtureLaw, observe_expect, conditionalPairLaw_expect]

end
end
end QuantumMachineLearning.Papers.MassiveData26
