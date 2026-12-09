module

public import Qatlib.Papers.Forrelation14.MainResults.ForrelationModel
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Point-function identification under adaptive queries

Lemma 6 of arXiv:2101.02464v2 reduces restricted classical prediction
to identification of a single marked input. We use the locked
finite-randomness adaptive decision tree and allow a final choice of
any input index after its full answer transcript.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Papers.Forrelation14.MainResults.Model
open scoped BigOperators

noncomputable section
@[expose] public section

variable {X : Type} [Fintype X] [DecidableEq X] {r t : ℕ}

/-- The hidden point is the unique true answer of the Boolean oracle. -/
def pointOracle (hidden query : X) : Bool := decide (query = hidden)

/-- For fixed randomness, the zero transcript determines the addresses checked before any hit. -/
def zeroPathQueries (A : RandDecisionTree X r t) (seed : Fin r) : Finset X :=
  Finset.univ.image fun k : Fin t => A.query seed (transcript A seed (fun _ => false) k)

omit [Fintype X] in
/-- If the marked point does not appear among the first zero-path queries, its transcript is
exactly the zero-oracle transcript. -/
theorem point_transcript_eq_zero (A : RandDecisionTree X r t) (seed : Fin r)
    (hidden : X) (k : ℕ)
    (hmiss : ∀ j < k, A.query seed (transcript A seed (fun _ => false) j) ≠ hidden) :
    transcript A seed (pointOracle hidden) k = transcript A seed (fun _ => false) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [transcript, ih (fun j hj => hmiss j (Nat.lt_trans hj (Nat.lt_succ_self k))), pointOracle,
      decide_eq_false_iff_not.mpr (hmiss k (Nat.lt_succ_self k))]

/-- At fixed randomness the learner can identify at most `t + 1` marked inputs.
The extra input is the point it guesses when every answer is false. -/
theorem point_guess_card_le (A : RandDecisionTree X r t) (guess : Fin r → List Bool → X)
    (seed : Fin r) :
    (Finset.univ.filter (fun hidden =>
      guess seed (transcript A seed (pointOracle hidden) t) = hidden)).card ≤ t + 1 := by
  let missGuess := guess seed (transcript A seed (fun _ => false) t)
  have hsub : Finset.univ.filter (fun hidden =>
      guess seed (transcript A seed (pointOracle hidden) t) = hidden) ⊆
      insert missGuess (zeroPathQueries A seed) := by
    intro hidden hh
    by_cases hvisited : hidden ∈ zeroPathQueries A seed
    · exact Finset.mem_insert_of_mem hvisited
    · have hzero := point_transcript_eq_zero A seed hidden t (fun k hk he =>
          hvisited (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, he⟩))
      have hguess := (Finset.mem_filter.mp hh).2
      rw [hzero] at hguess
      exact Finset.mem_insert.mpr (Or.inl hguess.symm)
  have hpath : (zeroPathQueries A seed).card ≤ t :=
    Finset.card_image_le.trans_eq (by simp)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right hpath 1))

/-- Success probability of the randomized learner on the specified marked input. -/
def pointGuessProb (A : RandDecisionTree X r t) (guess : Fin r → List Bool → X) (hidden : X) : ℝ :=
  ∑ seed, A.weight seed * if guess seed (transcript A seed (pointOracle hidden) t) = hidden then 1 else 0

/-- Lemma 6's counting bound in finite form. To succeed with probability at least `p`
on every marked point requires `p * card X ≤ t + 1`. -/
theorem point_identification_budget (A : RandDecisionTree X r t) (guess : Fin r → List Bool → X)
    (p : ℝ) (hsuccess : ∀ hidden, p ≤ pointGuessProb A guess hidden) :
    p * Fintype.card X ≤ (t : ℝ) + 1 := by
  have hseed (seed : Fin r) :
      (∑ hidden : X,
        if guess seed (transcript A seed (pointOracle hidden) t) = hidden then (1 : ℝ) else 0)
        ≤ (t : ℝ) + 1 := by
    rw [Finset.sum_boole]
    exact_mod_cast point_guess_card_le A guess seed
  calc
    p * Fintype.card X = ∑ _ : X, p := by simp [mul_comm]
    _ ≤ ∑ hidden, pointGuessProb A guess hidden := Finset.sum_le_sum (fun hidden _ => hsuccess hidden)
    _ = ∑ seed, A.weight seed * ∑ hidden : X,
        if guess seed (transcript A seed (pointOracle hidden) t) = hidden then (1 : ℝ) else 0 := by
      simp only [pointGuessProb, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ seed, A.weight seed * ((t : ℝ) + 1) :=
      Finset.sum_le_sum (fun seed _ => mul_le_mul_of_nonneg_left (hseed seed) (A.weight_nonneg seed))
    _ = (t : ℝ) + 1 := by rw [← Finset.sum_mul, A.weight_sum, one_mul]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
