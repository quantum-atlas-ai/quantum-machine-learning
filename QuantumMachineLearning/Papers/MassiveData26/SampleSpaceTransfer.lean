module

public import QuantumMachineLearning.Papers.MassiveData26.Model
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# From the NOPE transcript simulation to the sample–space lower bound

This is E.3.5 of arXiv:2604.07639v2. The simulation premise is its
last-bit consequence of E.24. The resulting theorem consumes the
actual NOPE success probability and randomized decision-tree query bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26.NOPE

open Qatlib.Papers.Forrelation14.MainResults.Model (RandDecisionTree)

noncomputable section
@[expose] public section

/-- The consequence of E.24 used in E.3.5. The simulated learner's final
answer approximates the actual NOPE learner's probability of a correct answer. -/
def HasFinalAnswerSimulation {N T b : ℕ} (task : NOPE N T b) (C ε : ℝ) : Prop :=
  ∀ {M S r : ℕ} (learner : task.RandomizedMachine M S r), 1 ≤ S → M ≤ 2 * N * T * b →
    ∃ (q s : ℕ) (tree : RandDecisionTree (Fin N) s q),
      (q : ℝ) ≤ C * ((M : ℝ) * (S : ℝ) / ((T : ℝ) * b) + 1) ∧
      ∀ o : task.Oracle,
        |tree.correctProb task.property o.val - task.successProbability learner o| ≤ ε

/-- The common sample-space arithmetic in E.2 and E.28. The small
sample regime uses the query cap, and the large regime uses Q ≤ N. -/
theorem sample_space_lower_of_query_cap {N T b Q M S : ℕ} (task : NOPE N T b)
    {C : ℝ} (hC : 0 < C) (hQN : Q ≤ N) (hQ : 2 * C ≤ (Q : ℝ)) (hS : 1 ≤ S)
    (hsmall : M ≤ 2 * N * T * b → (Q : ℝ) ≤ C * ((M : ℝ) * S / ((T : ℝ) * b) + 1)) :
    min 2 (1 / (2 * C)) * (Q : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) * (S : ℝ) := by
  have hT : 0 < (T : ℝ) := by exact_mod_cast task.Tpos
  have hb : 0 < (b : ℝ) := by exact_mod_cast task.bpos
  have hq : 0 ≤ (Q : ℝ) := Nat.cast_nonneg _
  have hMS : (M : ℝ) ≤ (M : ℝ) * (S : ℝ) := by
    conv_lhs => rw [← mul_one (M : ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (Nat.cast_nonneg _)
  by_cases hM : M ≤ 2 * N * T * b
  · have hh := hsmall hM
    have hz : 0 < (T : ℝ) * (b : ℝ) := mul_pos hT hb
    have hscaled : (Q : ℝ) / 2 ≤ C * ((M : ℝ) * (S : ℝ) / ((T : ℝ) * b)) := by
      linarith
    have hp : (Q : ℝ) / (2 * C) ≤ (M : ℝ) * (S : ℝ) / ((T : ℝ) * b) := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr
      linarith
    calc
      _ ≤ (1 / (2 * C)) * (Q : ℝ) * (T : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hq) hT.le) hb.le
      _ = ((Q : ℝ) / (2 * C)) * ((T : ℝ) * b) := by ring
      _ ≤ _ := (le_div_iff₀ hz).mp hp
  · have hlarge : (2 : ℝ) * (N : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (le_of_lt (lt_of_not_ge hM))
    calc
      _ ≤ 2 * (Q : ℝ) * (T : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left _ _) hq) hT.le) hb.le
      _ ≤ 2 * (N : ℝ) * (T : ℝ) * (b : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hQN) (by norm_num)) hT.le) hb.le
      _ ≤ _ := hlarge.trans hMS

/-- E.3.5 transfers an E.24 simulation to the explicit sample–space product
bound. Large samples use the trivial (Q le N) query bound. -/
theorem sample_space_lower_of_simulation {N T b Q : ℕ} (task : NOPE N T b)
    {C ε δ : ℝ} (hC : 0 < C) (hQN : Q ≤ N) (hQ : 2 * C ≤ (Q : ℝ))
    (hhard : task.RandomizedQueryLowerBound Q δ) (hsim : task.HasFinalAnswerSimulation C ε)
    {M S r : ℕ} (learner : task.RandomizedMachine M S r) (hS : 1 ≤ S)
    (hsolves : task.SolvesWithSuccess learner (1 - δ + ε)) :
    min 2 (1 / (2 * C)) * (Q : ℝ) * (T : ℝ) * (b : ℝ) ≤ (M : ℝ) * (S : ℝ) := by
  apply sample_space_lower_of_query_cap task hC hQN hQ hS
  intro hM
  obtain ⟨q, s, tree, hqueries, haccuracy⟩ := hsim learner hS hM
  have hcorrect : task.QuerySolvesWithError tree δ := by
    intro o
    have h := (abs_le.mp (haccuracy o)).1
    linarith [hsolves o]
  have hqq : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hhard tree hcorrect
  exact hqq.trans hqueries

end
end
end QuantumMachineLearning.Papers.MassiveData26.NOPE
