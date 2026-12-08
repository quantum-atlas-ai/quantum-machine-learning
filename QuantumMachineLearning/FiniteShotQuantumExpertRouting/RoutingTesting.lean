module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.RateIngredients
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.StoppedTranscript
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FinitePinsker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Testing the two hard routing instances with stopped measurements

The probability laws and the test use the actual leaves and decisions of the
finite measurement policy.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy

/-- The index type for the actual stopped transcript list. -/
public abbrev Leaf (policy : BernoulliPolicy) := Fin policy.transcripts.length

/-- The recorded word and chosen expert at a particular leaf. -/
@[expose] public def leafRecord (policy : BernoulliPolicy) (i : policy.Leaf) : List Bool × Bool :=
  policy.transcripts.get i

/-- A sum over the explicit stopped transcript list is a sum over its leaf index. -/
public theorem sum_leafRecord (policy : BernoulliPolicy) (f : List Bool × Bool → ℝ) :
    (∑ i : policy.Leaf, f (policy.leafRecord i)) = (policy.transcripts.map f).sum := by
  have hs := congrArg (fun l : List (List Bool × Bool) => (l.map f).sum)
    (List.ofFn_get (l := policy.transcripts))
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, leafRecord] using hs

/-- The finite law of the actual stopped transcript, including its decision. -/
@[expose] public def leafLaw (policy : BernoulliPolicy) (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    FinDist policy.Leaf where
  prob i := wordMass p (policy.leafRecord i).1
  nonneg i := (wordMass_pos p hp hp1 (policy.leafRecord i).1).le
  sum_one := (sum_leafRecord policy (fun w => wordMass p w.1)).trans
    (transcript_mass_sum p policy)

/-- Expected cost computed from physical transcript lengths is nonnegative. -/
public theorem expectedCost_nonneg (policy : BernoulliPolicy) (p : ℝ)
    (hp : 0 < p) (hp1 : p < 1) : 0 ≤ expectedCost p policy := by
  unfold expectedCost
  rw [← sum_leafRecord policy]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (wordMass_pos p hp hp1 (policy.leafRecord i).1).le (Nat.cast_nonneg _)

/-- The transcript relative entropy agrees with the information divergence of the leaf laws. -/
public theorem leafLaw_kl (policy : BernoulliPolicy) (p q : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    FiniteInformationDivergence.kl (policy.leafLaw p hp hp1) (policy.leafLaw q hq hq1) =
      transcriptKL p q policy := by
  unfold FiniteInformationDivergence.kl transcriptKL
  exact sum_leafRecord policy fun w =>
    wordMass p w.1 * (Real.log (wordMass p w.1) - Real.log (wordMass q w.1))

/-- The error sum of the two actual routing decisions on opposite hard instances. -/
@[expose] public noncomputable def hardErrorSum (policy : BernoulliPolicy) (t : ℝ) : ℝ :=
  ∑ i : policy.Leaf, if (policy.leafRecord i).2 then
    wordMass (1 / 2 - t) (policy.leafRecord i).1 else
    wordMass (1 / 2 + t) (policy.leafRecord i).1

/-- The ordinary one-shot KL specializes to the opposite-margin expression. -/
public theorem oppositeBitKL_eq {t : ℝ}
    (hp : 0 < (1 : ℝ) / 2 + t) (hq : 0 < (1 : ℝ) / 2 - t) :
    bitKL (1 / 2 + t) (1 / 2 - t) = oppositeBernoulliKL t := by
  let p : ℝ := 1 / 2 + t
  let q : ℝ := 1 / 2 - t
  change bitKL p q = oppositeBernoulliKL t
  unfold bitKL oppositeBernoulliKL
  have hpq : 1 - p = q := by dsimp [p, q]; ring
  have hqp : 1 - q = p := by dsimp [p, q]; ring
  simp only [bitMass, Bool.false_eq_true, ite_false, ite_true, hpq, hqp]
  change q * (Real.log q - Real.log p) + p * (Real.log p - Real.log q) =
    p * Real.log (p / q) + q * Real.log (q / p)
  rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne', add_comm]

/-- The two hard instances cannot both have small routing error at the given expected shot cost.
The positive expert is encoded by `true`, as in the dyadic stopping rule. -/
public theorem hardErrorSum_lower (policy : BernoulliPolicy) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    1 - Real.sqrt (8 * t ^ 2 * expectedCost (1 / 2 + t) policy) ≤
      hardErrorSum policy t := by
  let p : ℝ := 1 / 2 + t
  let q : ℝ := 1 / 2 - t
  have hp : 0 < p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hbit : bitKL p q = oppositeBernoulliKL t := oppositeBitKL_eq hp hq
  have htest := FinitePinsker.testing_lower (policy.leafLaw p hp hp1)
    (policy.leafLaw q hq hq1)
    (fun i => wordMass_pos p hp hp1 (policy.leafRecord i).1)
    (fun i => wordMass_pos q hq hq1 (policy.leafRecord i).1)
    (fun i => !(policy.leafRecord i).2)
  have herr : FiniteInformationDivergence.errorSum (policy.leafLaw p hp hp1)
      (policy.leafLaw q hq hq1) (fun i => !(policy.leafRecord i).2) = hardErrorSum policy t := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : (policy.leafRecord i).2 <;> simp [h, leafLaw, p, q]
  rw [herr, leafLaw_kl, transcriptKL_eq_expectedCost p q policy hp hp1 hq hq1, hbit] at htest
  have hcost := expectedCost_nonneg policy p hp hp1
  have hkl := mul_le_mul_of_nonneg_right (oppositeBernoulliKL_le ht ht') hcost
  have hroot : Real.sqrt (oppositeBernoulliKL t * expectedCost p policy / 2) ≤
      Real.sqrt (8 * t ^ 2 * expectedCost p policy) := Real.sqrt_le_sqrt (by linarith)
  exact (sub_le_sub_left hroot 1).trans htest

/-- A sufficiently small expected shot budget forces the summed error to be at least one half. -/
public theorem hardErrorSum_ge_half_of_cost (policy : BernoulliPolicy) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) (hcost : 32 * t ^ 2 * expectedCost (1 / 2 + t) policy ≤ 1) :
    (1 : ℝ) / 2 ≤ hardErrorSum policy t := by
  have hroot : Real.sqrt (8 * t ^ 2 * expectedCost (1 / 2 + t) policy) ≤ 1 / 2 := by
    calc
      _ ≤ Real.sqrt (((1 : ℝ) / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = _ := Real.sqrt_sq (by norm_num)
  linarith [hardErrorSum_lower policy ht ht']

end QuantumMachineLearning.FiniteShotQuantumExpertRouting.BernoulliPolicy
