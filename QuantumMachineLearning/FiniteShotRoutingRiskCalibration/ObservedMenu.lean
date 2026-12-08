module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.DeploymentMenu

/-!
# The chosen candidate and reports depend only on observable fields

The finite probability space also carries the true sign and a margin indicator
for analysis. Projection erases both. Applying the actual selection function
after projection gives the same index, risk bounds, and cost bounds, on every
realization of the full physical row.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

public abbrev ObservedRow (K M m : ℕ) := MenuPlans K M × Bool × (Fin M → Bool) × (Fin m → Bool)

@[expose] public def observeMenu {K M m : ℕ} (w : SharedRow K M m) : ObservedRow K M m :=
  (w.1.2.2,w.2)

@[expose] public noncomputable def observedLoss {K M m : ℕ} (h : ℝ) (j : Fin K) (w : ObservedRow K M m) : ℝ :=
  if w.2.1 && refFlag (runMenuPlan M (w.1 j) w.2.2.1).1 h w.2.2.2 then 1 else 0

@[expose] public noncomputable def observedFraction {K M m : ℕ} (j : Fin K) (w : ObservedRow K M m) : ℝ :=
  ((runMenuPlan M (w.1 j) w.2.2.1).2:ℝ)/M

private theorem pick_eq {K : ℕ} (U U' F F' : Fin K → ℝ) (B : ℝ) (j : Fin K)
    (h : F j ≤ B) (h' : F' j ≤ B) (hu : U=U') (hf : F=F') :
    (selectFeasible U F B j h).index = (selectFeasible U' F' B j h').index := by
  subst U'; subst F'; rfl

public theorem visible_selection {K M m n : ℕ} (w : Fin n → SharedRow K M m)
    (h η u B : ℝ) (hB : 0 ≤ B) (known : Fin K → Bool) (fallback : Fin K) (hz : known fallback=true) :
    selected (observedLoss h) observedFraction known M u η B hB fallback hz (observeMenu ∘ w) =
      selected (menuLoss h) menuFraction known M u η B hB fallback hz w ∧
    menuRiskReport (observedLoss h) u η (observeMenu ∘ w) = menuRiskReport (menuLoss h) u η w ∧
    menuCostReport observedFraction known M u (observeMenu ∘ w) = menuCostReport menuFraction known M u w :=
  by
    have hr : menuRiskReport (observedLoss h) u η (observeMenu ∘ w) = menuRiskReport (menuLoss h) u η w := by
      funext j; rfl
    have hc : menuCostReport observedFraction known M u (observeMenu ∘ w) = menuCostReport menuFraction known M u w := by
      funext j; rfl
    refine ⟨?_,hr,hc⟩
    unfold selected
    exact pick_eq _ _ _ _ B fallback _ _ hr hc

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
