module

public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.ScheduledRecord
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.ExponentialTesting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-sided reference audits of a fixed decision

All stages use prefixes of one master Bernoulli record. False agreement bounds
underwrite honesty, and the probability of remaining unresolved bounds charge.
The reduced address experiments count actual measurements through the parent's
finite randomized testing tree.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Some prefix up to the indicated stage supports the simulated decision. -/
@[expose] public def agreed (sch : ScheduledShots) (K : ℕ) (a : Bool) (s : ℕ → Bool) : Prop :=
  ∃ j : Fin (K + 1), marginThreshold j ≤ orientedMargin a (sch.empiricalMean j s)

/-- A false agreement anywhere on the one master record costs only the sum of the stage tails.
The non-strict wrong-side hypothesis includes an ideal-sign tie. -/
public theorem falseAgreement_le (sch : ScheduledShots) (K : ℕ) (p : FinDist Bool) (a : Bool)
    (h : orientedMargin a (p.prob true) ≤ 0) :
    p.probEvent (fun s : Fin (sch.shots K) → Bool => agreed sch K a (streamFromRecord s)) ≤
      ∑ j : Fin (K + 1), Real.exp (-2 * (sch.shots j : ℝ) * marginThreshold j ^ 2) := by
  let ev (j : Fin (K + 1)) (s : Fin (sch.shots K) → Bool) :=
    marginThreshold j ≤ orientedMargin a (sch.empiricalMean j (streamFromRecord s))
  calc
    _ ≤ p.probEvent (fun s => ∃ j, ev j s) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩
      · intro s _ _
        exact Finset.prod_nonneg fun i _ => p.nonneg (s i)
    _ ≤ ∑ j, p.probEvent (ev j) := FinDist.union_bound p ev
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      have hflip (x : ℝ) : orientedMargin (!a) x = -orientedMargin a x := by
        cases a <;> simp [orientedMargin]
      have ht := sch.oriented_stage_tail j _ (sch.increasing (Nat.le_of_lt_succ j.isLt))
        p (!a) (marginThreshold j) (by unfold marginThreshold; positivity)
      apply le_trans _ ht
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro s hs
        have hs' : marginThreshold j ≤ orientedMargin a (sch.empiricalMean j (streamFromRecord s)) :=
          (Finset.mem_filter.mp hs).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [hflip]
        linarith
      · intro s _ _
        exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

/-- A retained correct row still unresolved at a prefix pays the same one-stage lower tail
even when earlier prefixes of this same record were inspected. -/
public theorem unresolved_le (sch : ScheduledShots) (K j : ℕ) (hj : j ≤ K)
    (p : FinDist Bool) (a : Bool) (h : 2 * marginThreshold j ≤ orientedMargin a (p.prob true)) :
    p.probEvent (fun s : Fin (sch.shots K) → Bool => ¬ agreed sch j a (streamFromRecord s)) ≤
      Real.exp (-2 * (sch.shots j : ℝ) * (orientedMargin a (p.prob true) / 2) ^ 2) := by
  have hb : 0 < marginThreshold j := by unfold marginThreshold; positivity
  apply le_trans _ (sch.oriented_stage_tail j _ (sch.increasing hj) p a
    (orientedMargin a (p.prob true) / 2) (by linarith))
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    have hf : ¬ agreed sch j a (streamFromRecord s) := (Finset.mem_filter.mp hs).2
    have ht : orientedMargin a (sch.empiricalMean j (streamFromRecord s)) < marginThreshold j := by
      apply lt_of_not_ge
      exact fun hc => hf ⟨⟨j, Nat.lt_succ_self j⟩, hc⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by linarith⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

/-- The sharper the testing report at each flipped address, the more queries its actual
finite randomized binary test must consume in the all-positive world. Summing counts
each address's shots once. The screen event is the decision returned by the supplied trees. -/
public theorem addressTesting_charge {I S : Type} [Fintype I] [Fintype S]
    (law : FinDist S) (test : I → S → BernoulliPolicy) (g : I → ℝ)
    (hg : ∀ i, 0 < g i) (hgmax : ∀ i, g i ≤ 1 / 4)
    (q δ : ℝ)
    (htest : ∀ i, law.expect (fun seed => BernoulliPolicy.hardErrorSum (test i seed) (g i)) ≤ 2 * δ)
    (hbudget : (∑ i, law.expect (fun seed =>
      BernoulliPolicy.expectedCost (1 / 2 + g i) (test i seed))) ≤ q) :
    (∑ i, -Real.log (4 * δ) / (16 * g i ^ 2)) ≤ q := by
  apply le_trans _ hbudget
  apply Finset.sum_le_sum
  intro i _
  have ht := BernoulliPolicy.randomizedHardErrorSum_exp_lower law (test i) (hg i).le (hgmax i)
  have he : Real.exp (-(16 * g i ^ 2 * law.expect (fun seed =>
      BernoulliPolicy.expectedCost (1 / 2 + g i) (test i seed)))) ≤ 4 * δ := by
    linarith [htest i]
  have hlog := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at hlog
  have hgi := hg i
  apply (div_le_iff₀ (by positivity : 0 < 16 * g i ^ 2)).mpr
  linarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
