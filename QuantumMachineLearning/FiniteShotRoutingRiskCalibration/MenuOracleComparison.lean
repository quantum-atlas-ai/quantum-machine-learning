module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.DeploymentMenu
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MenuOraclePlan
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.LinearCalibration

/-!
# Comparison with an actual known-tail stopping rule at a budget margin

A comparator may depend on the tail parameters in the proof; the selector only
reads its preset menu and the measured scores. Its stopped outcome must be present
in that menu. The two oracle bounds enter separately for risk and expected cost.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration.VisibleMenu

variable {V Y S : Type} [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace S]
    {K M : ℕ} (P : VisibleMenu V Y S K M)

@[expose] public noncomputable def oracleRisk (sch : ScheduledShots) (k : ℕ) : ℝ := ∫ x : (V × Y) × S,
  P.price x.1*(FiniteInformationDivergence.records (P.shot x.1.1) M).expect (fun s =>
    if sch.selectExpert k (streamFromRecord s)=trueExpert (P.shot x.1.1) then (0:ℝ) else 1)
    ∂(P.input.prod P.seed)

@[expose] public noncomputable def oracleCost (sch : ScheduledShots) (k : ℕ) : ℝ := ∫ x : (V × Y) × S,
  (FiniteInformationDivergence.records (P.shot x.1.1) M).expect (fun s =>
    (sch.usedShots k (streamFromRecord s):ℝ)) ∂(P.input.prod P.seed)

/-- The comparator's calibration simulation and its independent deployment are the
same stopping rule, including the actual number of bits before early stopping. -/
public theorem represented_oracle (sch : ScheduledShots) (k : ℕ) (j : Fin K)
    (rep : ∀ v s, runMenuPlan M (P.plans v j) s =
      (sch.selectExpert k (streamFromRecord s),sch.usedShots k (streamFromRecord s))) :
    P.risk j=P.oracleRisk sch k ∧ P.cost j=P.oracleCost sch k := by
  simp only [risk,oracleRisk,cost,oracleCost,rep,and_self]

/-- Explicit calibration price for comparing with an included dyadic oracle on the
same fresh input law. The known risk and fee envelopes may be supplied by any of
the parent tail regimes. The selector does not take either envelope as input. -/
public theorem calibration_oracle (m n Q : ℕ) (hm : 0<m) (hn : 0<n) (hM : 0<M)
    (hQ : n*(m+M) ≤ Q) (h η B δ : ℝ) (hh : 0<h) (ηhi : η<1)
    (ηlo : Real.exp (-2*(m:ℝ)*h^2) ≤ η) (hB : 0≤B) (hδ : 0<δ)
    (knownZero : Fin K → Bool) (hz : ∀ j, knownZero j=true → ∀ v s, (runMenuPlan M (P.plans v j) s).2=0)
    (fallback : Fin K) (hf : knownZero fallback=true) (sch : ScheduledShots) (k : ℕ) (j : Fin K)
    (rep : ∀ v s, runMenuPlan M (P.plans v j) s =
      (sch.selectExpert k (streamFromRecord s),sch.usedShots k (streamFromRecord s)))
    (r c layer : ℝ) (hr : P.oracleRisk sch k ≤ r) (hc : P.oracleCost sch k ≤ c)
    (hbias : P.bias h η ≤ layer) (slack : 2*c+4*(M:ℝ)*Real.log (4*(K:ℝ)/δ)/n ≤ B) :
    let u := Real.log (4*(K:ℝ)/δ)
    let tag := selected (n:=n) (menuLoss (K:=K) (M:=M) (m:=m) h) menuFraction knownZero M u η B hB fallback hf
    let U := menuRiskReport (n:=n) (menuLoss (K:=K) (M:=M) (m:=m) h) u η
    (P.rows m h).probEvent (fun w : Fin n → SharedRow K M m =>
      let J := tag w
      ¬(P.risk J ≤ U w J ∧ P.cost J ≤ B ∧ (∀ v s, (runMenuPlan M (P.plans v J) s).2 ≤ M) ∧
        U w J ≤ min 1 ((2*(r+layer)+4*u/n)/(1-η)))) ≤ δ := by
  intro u tag U
  have ht := (P.calibration_menu m n Q hm hn hM hQ h η B δ hh ηhi ηlo hB hδ knownZero hz fallback hf).2
  have hrepr := P.represented_oracle sch k j rep
  apply (event_subset (P.rows m h) n _ _ ?_).trans ht
  intro w hw
  dsimp only at hw ⊢
  intro hall
  rcases hall with ⟨hR,hC,hcap,hcompare⟩
  apply hw
  refine ⟨hR,hC,hcap,(hcompare j (Or.inr (Or.inl ?_))).trans ?_⟩
  · rw [hrepr.2]; linarith
  · apply min_le_min_left
    apply div_le_div_of_nonneg_right _ (by linarith)
    rw [hrepr.1]; linarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration.VisibleMenu
