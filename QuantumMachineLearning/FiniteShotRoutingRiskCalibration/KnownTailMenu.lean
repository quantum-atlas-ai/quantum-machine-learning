module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ScheduleLaw

/-!
# A strict bridge to the parent's critical-tail deployment theorem

The physical input-law identification is stated for arbitrary observables of
the shot law and the expert-loss price. The only inclusion premise is that the
preset menu actually contains the corresponding bounded terminal schedules.
Neither the known-tail depth nor its risk or expected fee is given to selection.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open RoutingPopulation

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration.VisibleMenu

variable {V Y S X : Type} [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace S] [Fintype X]
    {K M : ℕ} (P : VisibleMenu V Y S K M)

/-- Identification of one finite parent law with the law of physical means and prices on a fresh input. -/
@[expose] public def SameParentLaw (R : RoutingPopulation X) : Prop :=
  ∀ f : FinDist Bool → ℝ → ℝ, (∫ x : (V × Y) × S,
    f (P.shot x.1.1) (P.price x.1) ∂(P.input.prod P.seed)) =
    ∑ x, R.inputs.prob x*f (R.shot x) (R.penalty x)

public theorem parent_values (R : RoutingPopulation X) (same : P.SameParentLaw R)
    (A k : ℕ) (hA : 0<A) (cap : ∀ bits, (linearSchedule A k hA).usedShots k bits ≤ M) :
    P.oracleRisk (linearSchedule A k hA) k = R.linearRegret A k hA ∧
    P.oracleCost (linearSchedule A k hA) k = R.linearBudget A k hA := by
  let sch := linearSchedule A k hA
  constructor
  · unfold oracleRisk
    rw [same (fun p D => D*(FiniteInformationDivergence.records p M).expect
      (fun s => if sch.selectExpert k (streamFromRecord s)=trueExpert p then 0 else 1))]
    apply Finset.sum_congr rfl; intro x _
    rw [(linear_parent_marginals A k hA M (R.shot x) cap).1]
    unfold RoutingPopulation.weightedMass; ring
  · unfold oracleCost
    rw [same (fun p _ => (FiniteInformationDivergence.records p M).expect
      (fun s => (sch.usedShots k (streamFromRecord s):ℝ)))]
    apply Finset.sum_congr rfl; intro x _
    rw [(linear_parent_marginals A k hA M (R.shot x) cap).2]

/-- A comparator witnessed by the parent's established critical known-tail theorem is
actually budget feasible with the calibrated safety margin, and bounds the selected
fresh risk under the original law. B can be strictly smaller than M. -/
public theorem critical_parent_menu (R : RoutingPopulation X) (same : P.SameParentLaw R)
    (A : ℕ) (hA : 0<A) (C₀ C₁ γ B₀ : ℝ) (hC₁ : 0 ≤ C₁) (hγ : 0 < γ)
    (hRatio : linearErrorRatio A γ < 1) (h₀ : reachCoefficient C₀ 2*(A:ℝ) ≤ B₀)
    (hM₀ : 16*(A:ℝ) ≤ M)
    (hmargin : ∀ a>0, marginMass R.inputs.prob R.margin a ≤ C₀*a^(2:ℝ))
    (hweighted : ∀ a>0, marginMass R.weightedMass R.margin a ≤ C₁*a^γ)
    (included : ∀ k, (∀ bits, (linearSchedule A k hA).usedShots k bits ≤ M) →
      ∃ j : Fin K, ∀ v s, runMenuPlan M (P.plans v j) s =
        ((linearSchedule A k hA).selectExpert k (streamFromRecord s),(linearSchedule A k hA).usedShots k (streamFromRecord s)))
    (m n Q : ℕ) (hm : 0<m) (hn : 0<n) (hM : 0<M) (hQ : n*(m+M)≤Q)
    (h η B δ : ℝ) (hh : 0<h) (ηhi : η<1) (ηlo : Real.exp (-2*(m:ℝ)*h^2) ≤ η)
    (hB : 0≤B) (hδ : 0<δ) (knownZero : Fin K → Bool)
    (hz : ∀ j, knownZero j=true → ∀ v s, (runMenuPlan M (P.plans v j) s).2=0)
    (fallback : Fin K) (hf : knownZero fallback=true)
    (slack : 2*B₀+4*(M:ℝ)*Real.log (4*(K:ℝ)/δ)/n ≤ B) :
    let u := Real.log (4*(K:ℝ)/δ)
    let T := Real.sqrt (B₀/(reachCoefficient C₀ 2*(A:ℝ)))
    let r := linearRiskCoefficient C₁ γ A*(2:ℝ)^γ *
      (max ((2:ℝ)^(-(T+1))) (Real.sqrt ((A:ℝ)/M)))^γ
    let tag := selected (n:=n) (menuLoss (K:=K) (M:=M) (m:=m) h) menuFraction knownZero M u η B hB fallback hf
    let U := menuRiskReport (n:=n) (menuLoss (K:=K) (M:=M) (m:=m) h) u η
    (P.rows m h).probEvent (fun w : Fin n → SharedRow K M m =>
      let J := tag w
      ¬(P.risk J ≤ U w J ∧ P.cost J ≤ B ∧ (∀ v s, (runMenuPlan M (P.plans v J) s).2 ≤ M) ∧
        U w J ≤ min 1 ((2*(r+P.bias h η)+4*u/n)/(1-η)))) ≤ δ := by
  intro u T r tag U
  obtain ⟨k,hcost,hcap,hrisk⟩ := exists_critical_linear_rule R A hA C₀ C₁ γ B₀ M hC₁ hγ hRatio h₀ hM₀ hmargin hweighted
  have cap (bits) : (linearSchedule A k hA).usedShots k bits ≤ M := by exact_mod_cast hcap bits
  obtain ⟨j,rep⟩ := included k cap
  have hv := P.parent_values R same A k hA cap
  exact P.calibration_oracle m n Q hm hn hM hQ h η B δ hh ηhi ηlo hB hδ knownZero hz fallback hf
    _ k j rep r B₀ (P.bias h η) (hv.1.trans_le hrisk) (hv.2.trans_le hcost) le_rfl slack

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration.VisibleMenu
