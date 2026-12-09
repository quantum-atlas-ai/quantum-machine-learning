module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Balanced hard prior for Lemma E.39

This formalizes the change of prior in Zhao et al., arXiv:2604.07639v2,
equations (552)–(559). The input is the hard prior supplied by minimax. The
deterministic outputs are represented by the set of maps computed within
the query budget, which contains both constant outputs.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

noncomputable section
@[expose] public section

variable {X R : Type*} [Fintype X] [Fintype R]

/-- The input prior restricted to a label class, before normalization. -/
def classWeight (μ : FinDist X) (label : X → Bool) (γ : Bool) (x : X) : ℝ :=
  if label x = γ then μ.prob x else 0

/-- The probability of a label class under the hard prior. -/
def classMass (μ : FinDist X) (label : X → Bool) (γ : Bool) : ℝ :=
  ∑ x, classWeight μ label γ x

/-- The hard prior conditioned on a label with positive probability. -/
def conditionOnLabel (μ : FinDist X) (label : X → Bool) (γ : Bool)
    (hγ : 0 < classMass μ label γ) : FinDist X where
  prob x := classWeight μ label γ x / classMass μ label γ
  nonneg x := div_nonneg (by unfold classWeight; split <;> first | exact μ.nonneg x | exact le_rfl)
    hγ.le
  sum_one := by rw [← Finset.sum_div, ← classMass, div_self hγ.ne']

/-- Probability-weighted prediction errors under the designated prior. -/
def decisionError (μ : FinDist X) (label guess : X → Bool) : ℝ :=
  ∑ x, μ.prob x * (if guess x ≠ label x then 1 else 0)

/-- The same input prior is used for every fixed choice of the random seed. -/
def randomDecisionError (μ : FinDist X) (label : X → Bool) (seed : FinDist R)
    (guess : R → X → Bool) : ℝ :=
  ∑ r, seed.prob r * decisionError μ label (guess r)

private theorem classWeight_sum (μ : FinDist X) (label : X → Bool) (x : X) :
    classWeight μ label false x + classWeight μ label true x = μ.prob x := by
  cases h : label x <;> simp [classWeight, h]

private theorem classMass_add (μ : FinDist X) (label : X → Bool) :
    classMass μ label false + classMass μ label true = 1 := by
  simp only [classMass, ← Finset.sum_add_distrib, classWeight_sum, μ.sum_one]

private theorem classMass_eq_constant_error (μ : FinDist X) (label : X → Bool) (γ : Bool) :
    classMass μ label γ = decisionError μ label (fun _ => !γ) := by
  unfold classMass decisionError
  refine Finset.sum_congr rfl (fun x _ => ?_)
  cases γ <;> cases h : label x <;> simp [classWeight, h]

private theorem decisionError_split (μ : FinDist X) (label guess : X → Bool)
    (h₀ : 0 < classMass μ label false) (h₁ : 0 < classMass μ label true) :
    decisionError μ label guess =
      classMass μ label false * decisionError (conditionOnLabel μ label false h₀) label guess +
      classMass μ label true * decisionError (conditionOnLabel μ label true h₁) label guess := by
  have cancel (γ : Bool) (hγ : 0 < classMass μ label γ) (x : X) :
      classMass μ label γ * (conditionOnLabel μ label γ hγ).prob x =
        classWeight μ label γ x := by
    change classMass μ label γ * (classWeight μ label γ x / classMass μ label γ) = _
    rw [mul_comm, div_mul_cancel₀ _ hγ.ne']
  simp only [decisionError, Finset.mul_sum, ← Finset.sum_add_distrib, ← mul_assoc, cancel,
    ← add_mul, classWeight_sum]

private theorem randomDecisionError_nonneg (μ : FinDist X) (label : X → Bool) (seed : FinDist R)
    (guess : R → X → Bool) : 0 ≤ randomDecisionError μ label seed guess := by
  apply Finset.sum_nonneg fun r _ => mul_nonneg (seed.nonneg r) ?_
  apply Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) ?_
  split <;> norm_num

/-- From a `5/12` hard prior for deterministic algorithms, construct two supported
conditional laws for which every mixture of those algorithms has error greater
than one third when the labels occur with equal probability. -/
theorem balanced_hard_prior (μ : FinDist X) (label : X → Bool) (allowed : Set (X → Bool))
    (hconst : ∀ γ, (fun _ => γ) ∈ allowed)
    (hhard : ∀ d ∈ allowed, (5 : ℝ) / 12 ≤ decisionError μ label d) :
    ∃ p : Bool → FinDist X,
      (∀ γ x, (p γ).prob x ≠ 0 → μ.prob x ≠ 0 ∧ label x = γ) ∧
      ∀ (seed : FinDist R) (guess : R → X → Bool), (∀ r, guess r ∈ allowed) →
        (1 : ℝ) / 3 <
          (randomDecisionError (p false) label seed guess +
            randomDecisionError (p true) label seed guess) / 2 := by
  have hlo (γ : Bool) : (5 : ℝ) / 12 ≤ classMass μ label γ := by
    rw [classMass_eq_constant_error]
    exact hhard _ (hconst _)
  have hsum := classMass_add μ label
  have hhi₀ : classMass μ label false ≤ (7 : ℝ) / 12 := by linarith [hlo true]
  have hhi₁ : classMass μ label true ≤ (7 : ℝ) / 12 := by linarith [hlo false]
  let p (γ : Bool) : FinDist X := conditionOnLabel μ label γ (by linarith [hlo γ])
  refine ⟨p, ?_, ?_⟩
  · intro γ x h
    change classWeight μ label γ x / classMass μ label γ ≠ 0 at h
    by_cases hγ : label x = γ
    · exact ⟨fun hz => h (by simp [classWeight, hγ, hz]), hγ⟩
    · exact (h (by simp [classWeight, hγ])).elim
  intro seed guess hguess
  have hh : (5 : ℝ) / 12 ≤ randomDecisionError μ label seed guess := by
    calc
      (5 : ℝ) / 12 = ∑ r, seed.prob r * (5 / 12) := by
        rw [← Finset.sum_mul, seed.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hhard _ (hguess r)) (seed.nonneg r)
  have hsplit : randomDecisionError μ label seed guess =
      classMass μ label false * randomDecisionError (p false) label seed guess +
      classMass μ label true * randomDecisionError (p true) label seed guess := by
    unfold randomDecisionError
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [decisionError_split μ label (guess r) (by linarith [hlo false]) (by linarith [hlo true])]
    change _ = classMass μ label false * (seed.prob r * _) +
      classMass μ label true * (seed.prob r * _)
    ring
  have hu₀ := mul_le_mul_of_nonneg_right hhi₀ (randomDecisionError_nonneg (p false) label seed guess)
  have hu₁ := mul_le_mul_of_nonneg_right hhi₁ (randomDecisionError_nonneg (p true) label seed guess)
  by_contra! hb
  linarith

end
end
end QuantumMachineLearning.Papers.MassiveData26
