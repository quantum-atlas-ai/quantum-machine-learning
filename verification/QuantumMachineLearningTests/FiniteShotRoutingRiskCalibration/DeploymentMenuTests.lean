module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.KnownTailMenu
import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ObservedMenu

set_option autoImplicit false
set_option warningAsError true

open scoped Classical BigOperators
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- This measured candidate stops on the first negative bit and otherwise reads a second
bit. It has different actual charges on different points of the shared prefix space. -/
private def twoBit : QueryPlan Unit 2 :=
  .inr ((),.inl false,.inr ((),false,true))

example : runMenuPlan 2 twoBit (fun _ => false)=(false,1) ∧
    runMenuPlan 2 twoBit (fun _ => true)=(true,2) := by decide

/-- Arbitrary measurable input, label and private-seed spaces, any nonempty preset
menu, an active budget B<M, a real fallback and an arbitrary positive-cost comparator.
The event includes both fresh population criteria and every individual stopping path. -/
example {V Y S : Type} [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace S] {K M : ℕ}
    (P : VisibleMenu V Y S K M) (m n Q : ℕ) (hm : 0<m) (hn : 0<n) (hM : 0<M) (hQ : n*(m+M)≤Q)
    (h η B δ : ℝ) (hh : 0<h) (ηhi : η<1) (ηlo : Real.exp (-2*(m:ℝ)*h^2) ≤ η)
    (hB : 0≤B) (hactive : B<M) (hδ : 0<δ) (knownZero : Fin K → Bool)
    (hz : ∀ j, knownZero j=true → ∀ v s, (runMenuPlan M (P.plans v j) s).2=0)
    (fallback cmp : Fin K) (hf : knownZero fallback=true)
    (hslack : 2*P.cost cmp+4*(M:ℝ)*Real.log (4*(K:ℝ)/δ)/n ≤ B) :
    let u := Real.log (4*(K:ℝ)/δ)
    let tag := selected (n:=n) (observedLoss (K:=K) (M:=M) (m:=m) h) observedFraction knownZero M u η B hB fallback hf
    let U := menuRiskReport (n:=n) (observedLoss (K:=K) (M:=M) (m:=m) h) u η
    (P.rows m h).probEvent (fun w : Fin n → SharedRow K M m =>
      let J := tag (observeMenu ∘ w)
      ¬(P.risk J ≤ U (observeMenu ∘ w) J ∧ P.cost J ≤ B ∧ P.cost J < M ∧
        (∀ v s, (runMenuPlan M (P.plans v J) s).2 ≤ M) ∧
        U (observeMenu ∘ w) J ≤ min 1 ((2*(P.risk cmp+P.bias h η)+4*u/n)/(1-η)))) ≤ δ := by
  intro u tag U
  have htotal := (P.calibration_menu m n Q hm hn hM hQ h η B δ hh ηhi ηlo hB hδ knownZero hz fallback hf).2
  apply (event_subset (P.rows m h) n _ _ ?_).trans htotal
  intro w hw
  have hobs := visible_selection w h η u B hB knownZero fallback hf
  have hj : tag (observeMenu ∘ w) = selected (menuLoss h) menuFraction knownZero M u η B hB fallback hf w := hobs.1
  have hU : U (observeMenu ∘ w) = menuRiskReport (menuLoss h) u η w := hobs.2.1
  rw [hj,hU] at hw
  dsimp only at hw ⊢
  intro joint
  rcases joint with ⟨hrisk,hcost,hcap,horacle⟩
  exact hw ⟨hrisk,hcost,hcost.trans_lt hactive,hcap,horacle cmp (Or.inr (Or.inl hslack))⟩

/-- Every physical dyadic comparator fitting M has a realizable plan, including stopped
cost. Its oracle can therefore be represented on the same shared stream. -/
example (sch : ScheduledShots) (k M : ℕ) (hc : ∀ bits, sch.usedShots k bits ≤ M) :
    ∃ z : QueryPlan Unit M, ∀ bits : Fin M → Bool,
      runMenuPlan M z bits=(sch.selectExpert k (streamFromRecord bits),sch.usedShots k (streamFromRecord bits)) :=
  schedule_menu_plan sch k M hc

#print axioms visible_selection
#print axioms score_report_tail
#print axioms simultaneous_menu
#print axioms shared_surrogate
#print axioms VisibleMenu.fresh_values
#print axioms VisibleMenu.weighted_bias
#print axioms VisibleMenu.bias_power
#print axioms VisibleMenu.calibration_menu
#print axioms VisibleMenu.calibration_oracle
#print axioms schedule_menu_plan
#print axioms linear_parent_marginals
#print axioms VisibleMenu.critical_parent_menu
