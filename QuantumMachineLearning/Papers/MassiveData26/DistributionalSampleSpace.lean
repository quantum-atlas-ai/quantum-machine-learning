module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationSourceLower

/-!

# The distributional NOPE sample–space lower bound

Average the E.24 readout over the oracle prior. A successful
randomized query tree yields a deterministic seed with the same
success threshold, so the distributional hardness premise of E.28
suffices. The balanced-prior form uses a uniform hidden class and
its class-supported oracle law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)
open Qatlib.Papers.Forrelation14.MainResults.Model renaming transcript → queryTranscript
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b : ℕ} {task : NOPE N T b}

/-- A deterministic distributional query lower bound on a fixed oracle
prior whose labels are the task property. -/
def DistributionalQueryLowerBound (task : NOPE N T b) (μ : FinDist task.Oracle) (Q : ℕ) (δ : ℝ) : Prop :=
  ∀ {q : ℕ} (tree : RandDecisionTree (Fin N) 1 q),
    1 - δ ≤ μ.expect (fun o => tree.correctProb task.property o.val) → Q ≤ q

/-- The genuine learner's success probability averaged over the oracle prior. -/
def distributionalSuccess {M S r : ℕ} (μ : FinDist task.Oracle)
    (learner : task.RandomizedMachine M S r) : ℝ :=
  μ.expect (task.successProbability learner)

/-- Fix one random choice of the original tree, keeping all of that
seed's adaptive queries and its output rule. -/
def deterministicSeedTree {σ : Type} [DecidableEq σ] {r q : ℕ}
    (A : RandDecisionTree σ r q) (s : Fin r) : RandDecisionTree σ 1 q where
  weight _ := 1
  weight_nonneg _ := zero_le_one
  weight_sum := by simp
  query _ := A.query s
  output _ := A.output s

private theorem deterministicSeedTree_transcript {σ : Type} [DecidableEq σ] {r q : ℕ}
    (A : RandDecisionTree σ r q) (s : Fin r) (o : σ → Bool) (n : ℕ) :
    queryTranscript (deterministicSeedTree A s) 0 o n = queryTranscript A s o n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [queryTranscript, queryTranscript, ih]
    rfl

private theorem deterministicSeedTree_correctProb {σ : Type} [DecidableEq σ] {r q : ℕ}
    (A : RandDecisionTree σ r q) (s : Fin r) (property : (σ → Bool) → Bool) (o : σ → Bool) :
    (deterministicSeedTree A s).correctProb property o =
      if A.output s (queryTranscript A s o q) = property o then 1 else 0 := by
  rw [randomizedTree_correctProb_eq_sum, Fin.sum_univ_one, deterministicSeedTree_transcript]
  change 1 * _ = _
  rw [one_mul]
  rfl

/-- Averaging first over the random seed gives the same success
probability as fixing the seed first and then drawing the oracle. -/
theorem distributionalCorrectProb_eq_seed_average {r q : ℕ} (μ : FinDist task.Oracle)
    (A : RandDecisionTree (Fin N) r q) :
    μ.expect (fun o => A.correctProb task.property o.val) =
      ∑ s, A.weight s * μ.expect (fun o => (deterministicSeedTree A s).correctProb task.property o.val) := by
  simp only [FinDist.expect, randomizedTree_correctProb_eq_sum A, deterministicSeedTree_correctProb, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro o _
  ac_rfl

/-- Deterministic distributional hardness bounds randomized query
trees as well, since every seed below the budget has too little success. -/
theorem DistributionalQueryLowerBound.randomized {μ : FinDist task.Oracle} {Q : ℕ} {δ : ℝ}
    (hhard : task.DistributionalQueryLowerBound μ Q δ) {r q : ℕ}
    (A : RandDecisionTree (Fin N) r q)
    (hsolves : 1 - δ ≤ μ.expect (fun o => A.correctProb task.property o.val)) : Q ≤ q := by
  by_contra! hq
  have hseed (s : Fin r) :
      μ.expect (fun o => (deterministicSeedTree A s).correctProb task.property o.val) < 1 - δ :=
    lt_of_not_ge (fun hs => (not_le_of_gt hq) (hhard (deterministicSeedTree A s) hs))
  have hnz : (∑ s, A.weight s) ≠ 0 := by rw [A.weight_sum]; norm_num
  obtain ⟨s, hs, hs₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  rw [distributionalCorrectProb_eq_seed_average μ A] at hsolves
  have hlt : (∑ s, A.weight s * μ.expect (fun o =>
      (deterministicSeedTree A s).correctProb task.property o.val)) < ∑ s, A.weight s * (1 - δ) :=
    Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (hseed t).le (A.weight_nonneg t))
      ⟨s, hs, mul_lt_mul_of_pos_left (hseed s) (lt_of_le_of_ne (A.weight_nonneg s) hs₁.symm)⟩
  rw [← Finset.sum_mul, A.weight_sum, one_mul] at hlt
  exact (not_lt_of_ge hsolves) hlt

private theorem expectation_mono {X : Type} [Fintype X] (p : FinDist X) {f g : X → ℝ}
    (h : ∀ x, f x ≤ g x) : p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

/-- A pointwise E.24 simulation loses at most its error after the
oracle is averaged under an arbitrary fixed prior. -/
theorem distributionalQueryLowerBound_of_simulation {μ : FinDist task.Oracle}
    {Q M S r : ℕ} {δ ε C : ℝ} (hC : 0 < C) (hε : 0 ≤ ε) (hQ : 2 * C ≤ (Q : ℝ))
    (hhard : task.DistributionalQueryLowerBound μ Q δ)
    (hsim : task.HasFinalAnswerSimulation C ε) (learner : task.RandomizedMachine M S r)
    (hsolves : 1 - δ + ε ≤ distributionalSuccess μ learner) :
    min 2 (1 / (2 * C)) * (Q : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) * (S : ℝ) := by
  have hbound : distributionalSuccess μ learner ≤ 1 := by
    rw [distributionalSuccess, ← FinDist.expect_const μ 1]
    exact expectation_mono μ (successProbability_le_one learner)
  have hQN := hhard (exhaustiveTree task) (by
    simp only [exhaustiveTree_correctProb, FinDist.expect_const]
    linarith only [hsolves, hbound, hε])
  have hS : 1 ≤ S := by
    by_contra! hs
    have hz : S = 0 := by omega
    subst S
    have hzero := hhard.randomized (zeroSpaceTree learner) (by
      simp only [zeroSpaceTree_correctProb]
      change 1 - δ ≤ distributionalSuccess μ learner
      linarith only [hsolves, hε])
    have hposC : 0 < 2 * C := mul_pos (by norm_num) hC
    have hpos : 0 < (Q : ℝ) := hposC.trans_le hQ
    have hq₀ : (Q : ℝ) ≤ 0 := by exact_mod_cast hzero
    exact (not_lt_of_ge hq₀) hpos
  apply sample_space_lower_of_query_cap task hC hQN hQ hS
  intro hM
  obtain ⟨q, s, tree, hcost, haccuracy⟩ := hsim learner hS hM
  have hmass : distributionalSuccess μ learner ≤
      μ.expect (fun o => tree.correctProb task.property o.val) + ε := by
    calc
      _ ≤ μ.expect (fun o => tree.correctProb task.property o.val + ε) := by
        apply expectation_mono
        intro o
        linarith only [(abs_le.mp (haccuracy o)).1]
      _ = _ := by
        simp only [FinDist.expect, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_one, one_mul]
  have hs : 1 - δ ≤ μ.expect (fun o => tree.correctProb task.property o.val) := by
    linarith only [hsolves, hmass]
  have hqq : (Q : ℝ) ≤ q := by exact_mod_cast hhard.randomized tree hs
  exact hqq.trans hcost

/-- A uniform hidden class, followed by its chosen oracle distribution. -/
def balancedOraclePrior (p : Bool → FinDist task.Oracle) : FinDist task.Oracle :=
  finiteMixtureLaw (uniformLaw Bool) p

/-- The source balanced average is the expectation under its marginal oracle law. -/
theorem balancedOraclePrior_expect (p : Bool → FinDist task.Oracle) (f : task.Oracle → ℝ) :
    (balancedOraclePrior p).expect f = ((p false).expect f + (p true).expect f) / 2 := by
  rw [balancedOraclePrior, finiteMixtureLaw_expect]
  simp [FinDist.expect, uniformLaw]
  ring

/-- The source learner's success against the hidden label agrees with
the property-labelled oracle average when both class laws have the
required support. -/
theorem distributionalSuccess_balanced (p : Bool → FinDist task.Oracle)
    (hp : ∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ)
    {M S r : ℕ} (learner : task.RandomizedMachine M S r) :
    distributionalSuccess (balancedOraclePrior p) learner =
      (∑ γ : Bool, (p γ).expect (fun o => (task.dataLaw o M).expect (fun draw =>
        RandomizedMachine.success task learner γ (task.transcript draw)))) / 2 := by
  rw [distributionalSuccess, balancedOraclePrior_expect, Fintype.sum_bool]
  have he (γ : Bool) :
      (p γ).expect (fun o => task.successProbability learner o) =
        (p γ).expect (fun o => (task.dataLaw o M).expect (fun draw =>
          RandomizedMachine.success task learner γ (task.transcript draw))) := by
    unfold FinDist.expect
    apply Finset.sum_congr rfl
    intro o _
    by_cases h : (p γ).prob o = 0
    · simp only [h, zero_mul]
    · change (p γ).prob o * task.successProbability learner o = _
      rw [successProbability, hp γ o h]
      rfl
  rw [he false, he true, add_comm]

/-- Lemma E.28 with explicit source thresholds and genuinely class-labelled
data. The hardness premise uses deterministic queries under the balanced prior. -/
theorem lemmaE28 {Q M S r : ℕ} (p : Bool → FinDist task.Oracle)
    (hp : ∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ)
    (learner : task.RandomizedMachine M S r) (η δ : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hQ : 2 * (34600 / η + 1) ≤ (Q : ℝ))
    (hhard : task.DistributionalQueryLowerBound (balancedOraclePrior p) Q δ)
    (hsolves : 1 - δ + (2 : ℝ) ^ (-η * b / 8) ≤
      (∑ γ : Bool, (p γ).expect (fun o => (task.dataLaw o M).expect (fun draw =>
        RandomizedMachine.success task learner γ (task.transcript draw)))) / 2) :
    min 2 (1 / (2 * (34600 / η + 1))) * (Q : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) * S := by
  have hthreshold : (2 : ℕ) ^ 1 ≤ 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hN₂ : 2 ≤ N := by simpa only [pow_one] using hthreshold.trans hN
  have hlogWidth := sourceLogWidth_of_threshold (sourceSimulationScale_pos η hη hη₂) hN hwidth
  exact distributionalQueryLowerBound_of_simulation (by positivity) (by positivity) hQ hhard
    (sourceLowDiscrepancy_hasFinalAnswerSimulation η hη hη₂ hN₂ hg hwidth hlogWidth) learner
    (by rw [distributionalSuccess_balanced p hp]; exact hsolves)

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
