module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTask
public import QuantumMachineLearning.Papers.MassiveData26.FiniteYao
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Hard promise-class distributions for budgeted NOPE query trees

Equations (550)–(559) of arXiv:2604.07639v2 use a worst-case error bound
on adaptive query trees to obtain two promise-supported distributions.
Here the finite Yao argument uses exactly the trees and success probability
in the NOPE model. The distributions are independent of the number of
random seeds in the tested tree.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
local notation "answerTrace" => Qatlib.Papers.Forrelation14.MainResults.Model.transcript
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private def queryPrediction {σ : Type} [DecidableEq σ] {r q : ℕ}
    (A : RandDecisionTree σ r q) (s : Fin r) (o : σ → Bool) : Bool :=
  A.output s (answerTrace A s o q)

private theorem transcript_eq_of_query_eq {σ : Type} [DecidableEq σ] {r r' q : ℕ}
    (A : RandDecisionTree σ r q) (B : RandDecisionTree σ r' q) (s : Fin r) (t : Fin r')
    (h : A.query s = B.query t) (o : σ → Bool) (j : ℕ) :
    answerTrace A s o j = answerTrace B t o j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Qatlib.Papers.Forrelation14.MainResults.Model.transcript, ih, h]

private def oneSeedTree {σ : Type} [DecidableEq σ] (q : ℕ)
    (query : List Bool → σ) (output : List Bool → Bool) : RandDecisionTree σ 1 q where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  query _ := query
  output _ := output

private def mixTrees {σ : Type} [DecidableEq σ] {r q : ℕ}
    (weights : FinDist (Fin r)) (trees : Fin r → RandDecisionTree σ 1 q) :
    RandDecisionTree σ r q where
  weight := weights.prob
  weight_nonneg := weights.nonneg
  weight_sum := weights.sum_one
  query s := (trees s).query 0
  output s := (trees s).output 0

private theorem mixTrees_prediction {σ : Type} [DecidableEq σ] {r q : ℕ}
    (weights : FinDist (Fin r)) (trees : Fin r → RandDecisionTree σ 1 q)
    (s : Fin r) (o : σ → Bool) :
    queryPrediction (mixTrees weights trees) s o = queryPrediction (trees s) 0 o := by
  unfold queryPrediction
  rw [transcript_eq_of_query_eq _ (trees s) s 0 rfl o q]
  rfl

private theorem query_error_probability {σ : Type} [DecidableEq σ] {r q : ℕ}
    (A : RandDecisionTree σ r q) (label : (σ → Bool) → Bool) (o : σ → Bool) :
    1 - A.correctProb label o =
      ∑ s, A.weight s * (if queryPrediction A s o ≠ label o then (1 : ℝ) else 0) := by
  cases hlabel : label o
  · simp only [RandDecisionTree.correctProb, hlabel, Bool.false_eq_true, ite_false,
      sub_sub_cancel, RandDecisionTree.acceptProb, queryPrediction]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hout : A.output s (answerTrace A s o q) = true
    · simp [hout]
    · have hfalse : A.output s (answerTrace A s o q) = false := Bool.eq_false_iff.mpr hout
      simp [hfalse]
  · simp only [RandDecisionTree.correctProb, hlabel, ite_true, RandDecisionTree.acceptProb,
      queryPrediction]
    conv_lhs =>
      arg 1
      rw [← A.weight_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hout : A.output s (answerTrace A s o q) = true
    · simp [hout]
    · have hfalse : A.output s (answerTrace A s o q) = false := Bool.eq_false_iff.mpr hout
      simp [hfalse]

namespace NOPE

variable {N T b : ℕ} (task : NOPE N T b)

private def deterministicQueryOutputs (q : ℕ) : Set (task.Oracle → Bool) :=
  Set.range fun A : RandDecisionTree (Fin N) 1 q => fun o => queryPrediction A 0 o.val

private theorem deterministicQueryOutputs_const (q : ℕ) (γ : Bool) :
    (fun _ => γ) ∈ task.deterministicQueryOutputs q :=
  ⟨oneSeedTree q (fun _ => ⟨0, task.Npos⟩) (fun _ => γ), rfl⟩

private theorem deterministicQueryOutputs_seed {r q : ℕ} (A : RandDecisionTree (Fin N) r q)
    (s : Fin r) : (fun o => queryPrediction A s o.val) ∈ task.deterministicQueryOutputs q := by
  let B := oneSeedTree q (A.query s) (A.output s)
  refine ⟨B, funext fun o => ?_⟩
  change B.output 0 (answerTrace B 0 o.val q) = A.output s (answerTrace A s o.val q)
  rw [transcript_eq_of_query_eq B A 0 s rfl o.val q]
  rfl

set_option maxHeartbeats 1000000 in
private theorem deterministicQueryOutputs_worst_case {Q q : ℕ}
    [Fintype (↥(task.deterministicQueryOutputs q))] (hq : q < Q)
    (hlower : task.RandomizedQueryLowerBound Q (5 / 12))
    (weights : FinDist (↥(task.deterministicQueryOutputs q))) :
    ∃ o, (5 : ℝ) / 12 < ∑ d, weights.prob d * (if d.val o ≠ task.property o.val then 1 else 0) := by
  classical
  let D := ↥(task.deterministicQueryOutputs q)
  choose tree htree using fun d : D => d.property
  let e := Fintype.equivFin D
  let p : FinDist (Fin (Fintype.card D)) := {
    prob s := weights.prob (e.symm s)
    nonneg s := weights.nonneg (e.symm s)
    sum_one := (Equiv.sum_comp e.symm weights.prob).trans weights.sum_one }
  let A := mixTrees p (fun s => tree (e.symm s))
  have hfail : ¬ task.QuerySolvesWithError A (5 / 12) :=
    fun hsolve => (not_le_of_gt hq) (hlower A hsolve)
  unfold QuerySolvesWithError at hfail
  push Not at hfail
  obtain ⟨o, ho⟩ := hfail
  refine ⟨o, ?_⟩
  have he : 1 - A.correctProb task.property o.val =
      ∑ d, weights.prob d * (if d.val o ≠ task.property o.val then (1 : ℝ) else 0) := by
    rw [query_error_probability]
    calc
      _ = ∑ s, weights.prob (e.symm s) *
          (if (e.symm s).val o ≠ task.property o.val then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro s _
        have hpredict : queryPrediction A s o.val = (e.symm s).val o := by
          rw [show A = mixTrees p (fun s => tree (e.symm s)) from rfl, mixTrees_prediction]
          exact congrFun (htree (e.symm s)) o
        rw [hpredict]
        rfl
      _ = _ := Equiv.sum_comp e.symm
        (fun d : D => weights.prob d * (if d.val o ≠ task.property o.val then (1 : ℝ) else 0))
  rw [← he]
  linarith

private theorem query_expected_error {r q : ℕ} (A : RandDecisionTree (Fin N) r q)
    (μ : FinDist task.Oracle) :
    1 - μ.expect (fun o => A.correctProb task.property o.val) =
      ∑ s, A.weight s * decisionError μ (fun o => task.property o.val)
        (fun o => queryPrediction A s o.val) := by
  calc
    _ = ∑ o, μ.prob o * (1 - A.correctProb task.property o.val) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, μ.sum_one, FinDist.expect]
    _ = _ := by
      simp_rw [query_error_probability, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp only [decisionError, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      ring

set_option maxHeartbeats 1000000 in
/-- A worst-case query lower bound at error (5/12) gives one pair of
class-supported priors under which every smaller-budget randomized tree
has success below (2/3) with equal prior class weights. -/
theorem balanced_query_prior {Q q : ℕ} (hq : q < Q)
    (hlower : task.RandomizedQueryLowerBound Q (5 / 12)) :
    ∃ p : Bool → FinDist task.Oracle,
      (∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ) ∧
      ∀ {r : ℕ} (A : RandDecisionTree (Fin N) r q),
        ((p false).expect (fun o => A.correctProb task.property o.val) +
          (p true).expect (fun o => A.correctProb task.property o.val)) / 2 < 2 / 3 := by
  classical
  let label (o : task.Oracle) := task.property o.val
  let D := ↥(task.deterministicQueryOutputs q)
  let _ : Fintype D := Fintype.ofFinite D
  let _ : Nonempty D := ⟨⟨_, task.deterministicQueryOutputs_const q false⟩⟩
  let loss (d : D) (o : task.Oracle) : ℝ := if d.val o ≠ label o then 1 else 0
  have hworst (weights : FinDist D) :
      ∃ o, (5 : ℝ) / 12 < ∑ d, weights.prob d * loss d o :=
    task.deterministicQueryOutputs_worst_case hq hlower weights
  obtain ⟨μ, hμ⟩ := finite_yao_hard_prior loss (5 / 12) hworst
  have hdet (d : task.Oracle → Bool) (hd : d ∈ task.deterministicQueryOutputs q) :
      (5 : ℝ) / 12 ≤ decisionError μ label d := (hμ ⟨d, hd⟩).le
  obtain ⟨p, hsupport, herror⟩ := balanced_hard_prior (R := Fin 1) μ label
    (task.deterministicQueryOutputs q) (task.deterministicQueryOutputs_const q) hdet
  refine ⟨p, fun γ o ho => (hsupport γ o ho).2, ?_⟩
  intro r A
  let e (s : Fin r) (γ : Bool) := decisionError (p γ) (fun o => task.property o.val)
    (fun o => queryPrediction A s o.val)
  let unitSeed : FinDist (Fin 1) := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  have he (s : Fin r) : (1 : ℝ) / 3 < (e s false + e s true) / 2 := by
    have hmem : (fun o : task.Oracle => queryPrediction A s o.val) ∈
        task.deterministicQueryOutputs q := task.deterministicQueryOutputs_seed A s
    have h := herror unitSeed (fun _ o => queryPrediction A s o.val) (fun _ => hmem)
    simpa [randomDecisionError, unitSeed, e] using h
  have hsum : (1 : ℝ) / 3 < ∑ s, A.weight s * ((e s false + e s true) / 2) := by
    have htotal : (∑ s, A.weight s) ≠ 0 := by rw [A.weight_sum]; norm_num
    obtain ⟨s, hs, hspos⟩ := Finset.exists_ne_zero_of_sum_ne_zero htotal
    calc
      _ = ∑ s, A.weight s * (1 / 3 : ℝ) := by
        rw [← Finset.sum_mul, A.weight_sum, one_mul]
      _ < _ := Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (he t).le (A.weight_nonneg t))
        ⟨s, hs, mul_lt_mul_of_pos_left (he s) (lt_of_le_of_ne (A.weight_nonneg s) hspos.symm)⟩
  have hs₀ := task.query_expected_error A (p false)
  have hs₁ := task.query_expected_error A (p true)
  have hsum_eq : (∑ s, A.weight s * ((e s false + e s true) / 2)) =
      ((1 - (p false).expect (fun o => A.correctProb task.property o.val)) +
       (1 - (p true).expect (fun o => A.correctProb task.property o.val))) / 2 := by
    rw [hs₀, hs₁, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by change _ = (A.weight s * e s false + A.weight s * e s true) / 2; ring
  rw [hsum_eq] at hsum
  linarith

end NOPE

/-- Apply the distributional lower bound to the exact Forrelation promise
with source gap (2^{-5k}). The Bansal–Sinha worst-case query bound at
error (5/12) is the input to the reduction. -/
theorem forrelation_classical_balanced_query_prior (n k T b : ℕ)
    (hk : 0 < k) (hT : 0 < T) (hb : 0 < b) {Q q : ℕ} (hq : q < Q)
    (hlower : (forrelationNOPE n k T b hk hT hb ((2 : ℝ) ^ (5 * k))⁻¹).RandomizedQueryLowerBound
      Q (5 / 12)) :
    let task := forrelationNOPE n k T b hk hT hb ((2 : ℝ) ^ (5 * k))⁻¹
    ∃ p : Bool → FinDist task.Oracle,
      (∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ) ∧
      ∀ {r : ℕ} (A : RandDecisionTree (Fin (k * 2 ^ n)) r q),
        ((p false).expect (fun o => A.correctProb task.property o.val) +
          (p true).expect (fun o => A.correctProb task.property o.val)) / 2 < 2 / 3 :=
  NOPE.balanced_query_prior _ hq hlower

end
end
end QuantumMachineLearning.Papers.MassiveData26
