module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PopulationAudit
import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.BlockConfidence

set_option warningAsError true
set_option autoImplicit false

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- The reported flag uses the actual candidate orientation and the one shared record. -/
example (sch : ScheduledShots) (K : ℕ) (p : FinDist Bool) (a : Bool)
    (h : orientedMargin a (p.prob true) ≤ 0) :
    p.probEvent (fun s : Fin (sch.shots K) → Bool => ∃ j : Fin (K + 1),
      marginThreshold j ≤ orientedMargin a (sch.empiricalMean j (streamFromRecord s))) ≤
      ∑ j : Fin (K + 1), Real.exp (-2 * (sch.shots j : ℝ) * marginThreshold j ^ 2) :=
  by
    apply le_trans _ (falseAgreement_le sch K p a h)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
    · intro z _ _
      exact Finset.prod_nonneg fun i _ => p.nonneg (z i)

/-- Terminal flagging is bounded with the same record law used in the earlier checks. -/
example (sch : ScheduledShots) (K : ℕ) (p : FinDist Bool) (a : Bool)
    (h : 2 * marginThreshold K ≤ orientedMargin a (p.prob true)) :
    p.probEvent (fun s : Fin (sch.shots K) → Bool => ¬ agreed sch K a (streamFromRecord s)) ≤
      Real.exp (-2 * (sch.shots K : ℝ) * (orientedMargin a (p.prob true) / 2) ^ 2) :=
  unresolved_le sch K K le_rfl p a h

/-- Equal-gap addresses in one shell incur a separate information charge each. -/
example (n : ℕ) {S : Type} [Fintype S] (law : FinDist S) (test : Fin n → S → BernoulliPolicy)
    (g q δ : ℝ) (hg : 0 < g) (hquarter : g ≤ 1 / 4)
    (he : ∀ i, law.expect (fun s => BernoulliPolicy.hardErrorSum (test i s) g) ≤ 2 * δ)
    (hc : (∑ i, law.expect (fun s => BernoulliPolicy.expectedCost (1 / 2 + g) (test i s))) ≤ q) :
    (n : ℝ) * (-Real.log (4 * δ) / (16 * g ^ 2)) ≤ q := by
  simpa using addressTesting_charge law test (fun _ => g) (fun _ => hg)
    (fun _ => hquarter) q δ he hc

/-- Prices can include the full retention probability and candidate randomization. -/
example {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (sch : ScheduledShots) (K : ℕ)
    (h : (∑ j : Fin (K+1), Real.exp (-2 * (sch.shots j : ℝ) * marginThreshold j ^ 2)) ≤ 1/4) :
    (1 - 1/4) * priceRisk w p a ≤ ∑ x, w x * flagProbability sch K (p x) (a x) :=
  priceRisk_lower w hw p a sch K (1/4) h

/-- The common terminal flag's upper residual integrates against the actual input tail. -/
example {X : Type} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (p : X → FinDist Bool) (a : X → Bool) (sch : ScheduledShots) (K : ℕ)
    (C s : ℝ) (hs : 0 < s)
    (htail : ∀ u > 0, marginMass w (fun x => bernoulliMargin (p x)) u ≤ C * u ^ s) :
    (∑ x, w x * flagProbability sch K (p x) (a x)) ≤ priceRisk w p a +
      C * (2 * marginThreshold K) ^ s +
      C * (1 : ℝ) ^ s * ((sch.shots K : ℝ) / 2) ^ (-(s/2)) * Real.Gamma (1+s/2) :=
  priceRisk_upper w hw p a sch K C s hs htail

/-- Each completed block computes two tails from its observed binary flags. -/
example (p : FinDist Bool) (n : ℕ) (u : ℝ) :
    p.probEvent (fun w : Fin n → Bool => 2*(Real.log 2 * flaggedCount w + u) < n*p.prob true) ≤ Real.exp (-u) ∧
    p.probEvent (fun w : Fin n → Bool => n*p.prob true + u < Real.log 2 * flaggedCount w) ≤ Real.exp (-u) :=
  ⟨underreport_tail p n u, overreport_tail p n u⟩

#print axioms underreport_tail
#print axioms overreport_tail
#print axioms priceRisk_lower
#print axioms priceRisk_upper
#print axioms falseAgreement_le
#print axioms unresolved_le
#print axioms addressTesting_charge
