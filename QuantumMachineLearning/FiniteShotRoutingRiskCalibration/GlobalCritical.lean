module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ScaleWindowEntropy
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.GlobalPriorAudit

/-!
# Fixed-class critical lower bound for arbitrary randomized addressed audits

The single global report is required to be sharp at zero risk and honest above
32ε on a single unit-price critical class. At every forced address its compiled
common testing tree incurs the entropy cost of the unknown scale. Resampling
the independent type at that coordinate puts all of these costs under one
all-negative product prior. The finite horizon charges every paid active visit.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

private theorem expectation_sum {X J : Type} [Fintype X] [Fintype J] (ρ : FinDist X)
    (f : X → J → ℝ) : ρ.expect (fun w => ∑ j, f w j) = ∑ j, ρ.expect (fun w => f w j) := by
  simp only [FinDist.expect,Finset.mul_sum]; rw [Finset.sum_comm]

private theorem expectation_upper {X : Type} [Fintype X] (ρ : FinDist X)
    (f : X → ℝ) (K : ℝ) (h : ∀ x, f x ≤ K) : ρ.expect f ≤ K := by
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => mul_le_mul_of_nonneg_left (h x) (ρ.nonneg x))
  simpa only [FinDist.expect,← Finset.sum_mul,ρ.sum_one,one_mul] using hsum

private theorem visits_total {L Q : ℕ} (π : FinDist (QueryPlan (Fin L) Q)) (p : Fin L → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) : ∑ i, auditVisits π p i ≤ Q := by
  unfold auditVisits
  rw [← expectation_sum]
  apply expectation_upper
  intro t
  have h := AuditTree.charge_sum p (fun i j : Fin L => if j=i then (1:ℝ) else 0) Finset.univ (QueryPlan.tree Q t)
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] at h
  rw [h]
  exact plan_cost p hp Q t

/-- The all-negative prior's i-charge dominates the weighted sum of its own forced negative charges. -/
private theorem coordinate_charge {n Q : ℕ} (d : ℕ) (π : FinDist (QueryPlan (Fin (n+1)) Q)) (i : Fin (n+1)) :
    let R := FiniteInformationDivergence.records (scalePrior d) (n+1)
    (3/4:ℝ)*(∑ j : Fin (d+1), marginThreshold j^2*R.expect
      (fun w => auditVisits π (Function.update (hiddenMean w) i (1/2-marginThreshold j)) i)) ≤
      R.expect (fun w => auditVisits π (hiddenMean w) i) := by
  intro R
  let f := fun w : Fin (n+1) → HiddenScale d => auditVisits π (hiddenMean w) i
  have h := prior_resample (scalePrior d) n i f
  change R.expect f = _ at h
  rw [show R.expect (fun w => auditVisits π (hiddenMean w) i) = R.expect f by rfl,h]
  change _ ≤ ∑ z : HiddenScale d, (scalePrior d).prob z * R.expect (fun w => f (Function.update w i z))
  rw [Fintype.sum_option,Finset.mul_sum]
  have he (w : Fin (n+1) → HiddenScale d) (j : Fin (d+1)) :
      hiddenMean (Function.update w i (some j)) = Function.update (hiddenMean w) i (1/2-marginThreshold j) := by
    funext a
    by_cases e : a=i
    · simp [hiddenMean,e,latentGap]
    · simp [hiddenMean,e]
  have hw (j : Fin (d+1)) : (scalePrior d).prob (some j) = (3/4:ℝ)*marginThreshold j^2 := by
    change (1-(1/2:ℝ)^(2:ℝ))*marginThreshold j^(2:ℝ) = _
    rw [Real.rpow_two,Real.rpow_two]; ring
  have h0 : 0 ≤ R.expect (fun w => f (Function.update w i none)) := Finset.sum_nonneg (fun w _ =>
    mul_nonneg (R.nonneg _) (auditVisits_nonnegative π _ (hiddenMean_valid _) i))
  have hex : (∑ j : Fin (d+1), (3/4:ℝ)*(marginThreshold j^2*R.expect
      (fun w => auditVisits π (Function.update (hiddenMean w) i (1/2-marginThreshold j)) i))) =
      ∑ j : Fin (d+1), (scalePrior d).prob (some j)*R.expect (fun w => f (Function.update w i (some j))) := by
    apply Finset.sum_congr rfl; intro j _
    simp only [f,he,hw,mul_assoc]
  rw [hex]
  linarith [mul_nonneg ((scalePrior d).nonneg none) h0]

/-- A quantitative finite-budget statement for the entire fixed critical class.
Q is the actual hard shot horizon of any randomized history-dependent program.
The antecedent tests one fixed negative candidate on the whole class. -/
public theorem global_critical_lower (d L Q : ℕ) (π : FinDist (QueryPlan (Fin L) Q))
    (ε δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/16) (hε : 32*ε < 1/(2*(L:ℝ)))
    (hdeep : 64 ≤ (L:ℝ)*marginThreshold d^2) (hacc : CriticalAccurate π ε δ) :
    (L:ℝ)*((d+1:ℕ):ℝ)*(Real.log (d+1)-128) ≤ 132*(Q:ℝ) := by
  cases L with
  | zero => norm_num at hdeep
  | succ n =>
    let R := FiniteInformationDivergence.records (scalePrior d) (n+1)
    let F := fun (i : Fin (n+1)) => R.expect (fun w => auditVisits π (hiddenMean w) i)
    have rows (i : Fin (n+1)) : ((d+1:ℕ):ℝ)*(Real.log (d+1)-128) ≤ 132*F i := by
      have htest := forced_tests d π i ε δ hδ hδmax hε hdeep hacc
      have h := scale_entropy d (forcedExperiment d π i) htest.1 htest.2
      simp_rw [forced_visits] at h
      have hrow := coordinate_charge d π i
      have hn : 0 ≤ F i := Finset.sum_nonneg fun w _ => mul_nonneg (R.nonneg _) (auditVisits_nonnegative π _ (hiddenMean_valid _) i)
      change _ ≤ R.expect (fun w => auditVisits π (hiddenMean w) i) at hrow
      change _ ≤ 132*R.expect (fun w => auditVisits π (hiddenMean w) i)
      change 0 ≤ R.expect (fun w => auditVisits π (hiddenMean w) i) at hn
      linarith
    have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => rows i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at hs
    have htot : (∑ i, F i) ≤ Q := by
      dsimp only [F]
      rw [← expectation_sum]
      exact expectation_upper R _ _ (fun w => visits_total π _ (hiddenMean_valid w))
    nlinarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
