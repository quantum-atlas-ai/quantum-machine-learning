module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationSampleSpace
public import QuantumMachineLearning.Papers.MassiveData26.SourceStatements
import Mathlib.Data.List.OfFn

/-!

# The general NOPE sample–space lower bound

A source-dependent size threshold gives the remaining numerical
width inequality. Querying all addresses gives the trivial upper
bound on randomized query complexity, while a zero-space learner
can already be simulated by a zero-query algorithm. This turns the
explicit positive-space bound into the quantified statement of E.2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b : ℕ} {task : NOPE N T b}

/-- The source width factor is positive throughout the allowed density range. -/
theorem sourceSimulationScale_pos (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2) :
    0 < sourceSimulationScale η := by
  have hηsq : η ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hη₂) (show 0 ≤ η + 2 by positivity)]
  have ha : 1 < (865 : ℝ) / η ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hη)).2 (by linarith)
  exact mul_pos (zero_lt_one.trans ha) (Real.logb_pos (by norm_num) ha)

/-- The auxiliary inequality `c log₂ b ≤ 2b` holds above an explicit
size threshold, uniformly for all widths allowed by the source. -/
theorem sourceLogWidth_of_threshold {c : ℝ} (hc : 0 < c)
    (hN : 2 ^ (⌈4 * c⌉₊ + 1) ≤ N)
    (hwidth : c * Real.logb 2 (N : ℝ) ≤ b) :
    c * Real.logb 2 (b : ℝ) ≤ 2 * b := by
  let n := ⌈4 * c⌉₊ + 1
  have hb₄ : 4 * c ^ 2 ≤ (b : ℝ) := by
    have hc' : 4 * c ≤ (n : ℝ) := by
      exact (Nat.le_ceil _).trans (by dsimp only [n]; push_cast; linarith)
    have hnN : (2 : ℝ) ^ n ≤ N := by exact_mod_cast hN
    have hlog : (n : ℝ) ≤ Real.logb 2 (N : ℝ) := by
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hnN
      simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] using h
    calc
      _ = c * (4 * c) := by ring
      _ ≤ c * Real.logb 2 (N : ℝ) := mul_le_mul_of_nonneg_left (hc'.trans hlog) hc.le
      _ ≤ _ := hwidth
  have hb₀ : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlogb : Real.logb 2 (b : ℝ) ≤ 4 * Real.sqrt b := by
    rw [Real.logb]
    apply (div_le_iff₀ (by linarith only [hlog2] : 0 < Real.log 2)).2
    have hl := Real.log_le_rpow_div hb₀ (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at hl
    nlinarith only [hl, mul_le_mul_of_nonneg_right hlog2 (Real.sqrt_nonneg (b : ℝ))]
  have hbroot : 2 * c ≤ Real.sqrt b := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hb₀]
    nlinarith only [hb₄]
  calc
    _ ≤ c * (4 * Real.sqrt b) := mul_le_mul_of_nonneg_left hlogb hc.le
    _ = (2 * c) * (2 * Real.sqrt b) := by ring
    _ ≤ Real.sqrt b * (2 * Real.sqrt b) := mul_le_mul_of_nonneg_right hbroot (by positivity)
    _ = _ := by rw [mul_left_comm, ← pow_two, Real.sq_sqrt hb₀]

/-- The success probability sums the actual seed weights of correct outputs. -/
theorem randomizedTree_correctProb_eq_sum {σ : Type} [DecidableEq σ] {q r : ℕ}
    (A : RandDecisionTree σ r q) (property : (σ → Bool) → Bool) (o : σ → Bool) :
    A.correctProb property o = ∑ s, A.weight s *
      (if A.output s (Qatlib.Papers.Forrelation14.MainResults.Model.transcript A s o q) =
        property o then 1 else 0) := by
  rw [RandDecisionTree.correctProb, RandDecisionTree.acceptProb]
  cases property o
  · simp only [Bool.false_eq_true, ite_false]
    conv_lhs =>
      congr
      · rw [← A.weight_sum]
      · skip
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s _
    cases A.output s (Qatlib.Papers.Forrelation14.MainResults.Model.transcript A s o q) <;> simp
  · simp only [ite_true]

/-- The query tree that reads the complete numbered oracle. -/
def exhaustiveTree (task : NOPE N T b) : RandDecisionTree (Fin N) 1 N where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  query _ w := if h : w.length < N then ⟨w.length, h⟩ else ⟨0, task.Npos⟩
  output _ w := task.property (fun i : Fin N => w[i.val]?.getD false)

private theorem exhaustiveTree_transcript (task : NOPE N T b) (o : Fin N → Bool)
    (s : Fin 1) (n : ℕ) (hn : n ≤ N) :
    Qatlib.Papers.Forrelation14.MainResults.Model.transcript (exhaustiveTree task) s o n =
      List.ofFn (fun i : Fin n => o (i.castLE hn)) := by
  induction n with
  | zero => simp [Qatlib.Papers.Forrelation14.MainResults.Model.transcript]
  | succ n ih =>
    rw [Qatlib.Papers.Forrelation14.MainResults.Model.transcript, ih (Nat.le_of_succ_le hn),
      List.ofFn_succ', List.concat_eq_append]
    have hq : (exhaustiveTree task).query s
        (List.ofFn (fun i : Fin n => o (i.castLE (Nat.le_of_succ_le hn)))) = ⟨n, hn⟩ := by
      simp only [exhaustiveTree, List.length_ofFn, dite_eq_left (show n < N from hn)]
    rw [hq]
    rfl

/-- Reading all addresses recovers the oracle property exactly. -/
theorem exhaustiveTree_correctProb (task : NOPE N T b) (o : Fin N → Bool) :
    (exhaustiveTree task).correctProb task.property o = 1 := by
  rw [randomizedTree_correctProb_eq_sum, Fin.sum_univ_one,
    exhaustiveTree_transcript task o 0 N le_rfl]
  have h : (fun i : Fin N => (List.ofFn (fun j : Fin N => o (j.castLE le_rfl)))[i.val]?.getD false) = o := by
    funext i
    simp [i.isLt]
  change (1 : ℝ) * (if task.property _ = task.property o then 1 else 0) = 1
  simp only [h, ite_true, mul_one]

/-- The success probability of an actual randomized learner is at most one. -/
theorem successProbability_le_one {M S r : ℕ} (learner : task.RandomizedMachine M S r)
    (o : task.Oracle) : task.successProbability learner o ≤ 1 := by
  let law := task.dataLaw o M
  calc
    _ ≤ law.expect (fun _ => 1) := by
      unfold successProbability FinDist.expect
      apply Finset.sum_le_sum
      intro draw _
      apply mul_le_mul_of_nonneg_left _ (law.nonneg draw)
      unfold RandomizedMachine.success
      calc
        _ ≤ ∑ s, learner.weight s := Finset.sum_le_sum fun s _ =>
          mul_le_of_le_one_right (learner.weight_nonneg s) (by split <;> norm_num)
        _ = _ := learner.weight_sum
    _ = _ := FinDist.expect_const law 1

/-- A zero-space learner defines a zero-query tree with the same random seed. -/
def zeroSpaceTree {M r : ℕ} (learner : task.RandomizedMachine M 0 r) :
    RandDecisionTree (Fin N) r 0 where
  weight := learner.weight
  weight_nonneg := learner.weight_nonneg
  weight_sum := learner.weight_sum
  query _ _ := ⟨0, task.Npos⟩
  output s _ := (learner.machine s).answer (learner.machine s).initial

/-- The zero-query simulation of a zero-space learner preserves success. -/
theorem zeroSpaceTree_correctProb {M r : ℕ} (learner : task.RandomizedMachine M 0 r)
    (o : task.Oracle) :
    (zeroSpaceTree learner).correctProb task.property o.val = task.successProbability learner o := by
  rw [randomizedTree_correctProb_eq_sum]
  let f := ∑ s, learner.weight s *
    (if (learner.machine s).answer (learner.machine s).initial = task.property o.val then (1 : ℝ) else 0)
  change f = _
  rw [successProbability]
  have hp (draw : task.SampledData o M) :
      RandomizedMachine.success task learner (task.property o.val) (task.transcript draw) = f := by
    have h (s : Fin r) : Machine.finalState task (learner.machine s) (task.transcript draw) =
        (learner.machine s).initial := by
      let : Subsingleton (Fin (2 ^ (0 : ℕ))) := inferInstanceAs (Subsingleton (Fin 1))
      exact Subsingleton.elim _ _
    simp only [RandomizedMachine.success, Machine.predict, h, f]
  simp only [hp, FinDist.expect_const]

/-- A learner with the required advantage on a query-hard task uses
positive space. The all-address tree also bounds the hardness by (N). -/
private theorem resourceThresholds_of_success {Q M S r : ℕ} {δ ε : ℝ} (hε : 0 ≤ ε)
    (learner : task.RandomizedMachine M S r) (hQ : 0 < Q)
    (hhard : task.RandomizedQueryLowerBound Q δ)
    (hsolves : task.SolvesWithSuccess learner (1 - δ + ε)) :
    1 ≤ S ∧ Q ≤ N := by
  have hQN := hhard (exhaustiveTree task) (by
    intro o
    rw [exhaustiveTree_correctProb]
    linarith only [hsolves o, successProbability_le_one learner o, hε])
  refine ⟨?_, hQN⟩
  by_contra! h
  have hS : S = 0 := by omega
  subst S
  have hz := hhard (zeroSpaceTree learner) (by
    intro o
    rw [zeroSpaceTree_correctProb]
    linarith only [hsolves o, hε])
  omega

/-- Theorem E.2 in the source statement, for all encodings satisfying
its discrepancy condition. The explicit thresholds depend only on η. -/
theorem theoremE2 (η δ : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2) :
    ∃ N₀ Q₀ : ℕ, ∀ {N T b Q : ℕ} (task : NOPE N T b),
      classicalSampleSpaceLowerBound_statement task Q N₀ Q₀ δ η := by
  let N₀ : ℕ := 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1)
  let Q₀ : ℕ := ⌈2 * (34600 / η + 1)⌉₊
  refine ⟨N₀, Q₀, ?_⟩
  intro N T b Q task hN hQ _ _ _ hwidth hg hhard
  let C : ℝ := 34600 / η + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hthreshold : (2 : ℕ) ^ 1 ≤ N₀ := by
    dsimp only [N₀]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hN₂ : 2 ≤ N := by simpa only [pow_one] using hthreshold.trans hN
  have hceil : 2 * C ≤ (Q₀ : ℝ) := Nat.le_ceil _
  have hQ' : 2 * C ≤ (Q : ℝ) := hceil.trans (by exact_mod_cast hQ)
  have hQ₀ : 0 < Q := by
    have htwoC : 0 < 2 * C := mul_pos (by norm_num) hC
    exact_mod_cast htwoC.trans_le hQ'
  have hlogWidth := sourceLogWidth_of_threshold (sourceSimulationScale_pos η hη hη₂) hN hwidth
  refine ⟨min 2 (1 / (2 * C)), lt_min (by norm_num) (by positivity), ?_⟩
  intro M S r learner hsolves
  obtain ⟨hS, hQN⟩ := resourceThresholds_of_success (by positivity) learner hQ₀ hhard hsolves
  exact sourceLowDiscrepancy_sampleSpace_lower learner η δ hη hη₂ hN₂ hg hwidth hlogWidth
    hS hQN hQ' hhard hsolves

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
