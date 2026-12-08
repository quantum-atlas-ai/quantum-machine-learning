module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.CriticalBudget

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- A protocol using an arbitrary random seed may ask for the deterministic anchor or any
active public address next. The source confidence statements are in its own seed measure;
the same single global event is used on both the zero- and positive-risk populations. -/
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℝ) (he : 0 < ε) (hsmall : ε ≤ 1/131072) (hlog : 320 ≤ Real.log (Real.log (1/ε)))
    (Q : ℕ) :
    let I := Fin (addressCount (hiddenDepth ε))
    ∀ (next : Ω → List (Option I × Bool) → Bool ⊕ Option I) (finalFlag : Ω → List (Option I × Bool) → Bool),
    let raw := fun ω => QueryPlan.ofHistory next finalFlag ω Q []
    let active := fun ω => QueryPlan.stripAnchor Q (raw ω)
    (∀ z, MeasurableSet (active ⁻¹' {z})) →
    let Psmall := fun p : I → ℝ => ∫ ω, AuditTree.value (fun j : Option I => j.elim 0 p)
      (fun _ => 0) (fun b => if b then 1 else 0) (QueryPlan.tree Q (raw ω)) ∂μ
    (∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) → CriticalClass p →
      (negativeRisk p=0 → 15/16 ≤ Psmall p) ∧ (32*ε < negativeRisk p → Psmall p ≤ 1/16)) →
    (1/ε)*Real.log (1/ε)*Real.log (Real.log (1/ε)) ≤ 4325376*Q := by
  intro I next last raw active hm Psmall hacc
  have h := critical_history_lower μ ε (1/16) he hsmall hlog (by norm_num) (by norm_num) Q next last hm
  apply h
  intro p hp ht
  simpa (config := {decide := true}) only [show (1-(1/16):ℝ)=15/16 by norm_num] using hacc p hp ht

#print axioms prior_resample
#print axioms QueryPlan.anchor_replay
#print axioms plan_expect_integral
#print axioms forced_tests
#print axioms scale_entropy
#print axioms global_critical_lower
#print axioms critical_budget_order
#print axioms critical_history_lower
