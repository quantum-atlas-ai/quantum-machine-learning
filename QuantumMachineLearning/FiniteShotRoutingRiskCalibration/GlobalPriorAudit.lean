module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PriorProtocol
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ScaleWindowEntropy

/-!
# From class-conditional guarantees of a randomized auditor to its common testing tree

The hidden mean vector is drawn once per world, before any queried bits. The
same private plan law and the same pre-override product prior generate each
alternative. Report guarantees are assumed only for actual fixed-class populations.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Acceptance probability of the randomized calibration's one global small-report event. -/
@[expose] public noncomputable def auditSmall {L Q : ℕ} (π : FinDist (QueryPlan (Fin L) Q)) (p : Fin L → ℝ) : ℝ :=
  π.expect (fun z => value p (fun _ => 0) (fun b => if b then 1 else 0) (QueryPlan.tree Q z))

/-- Actual expected number of paid visits to one chosen address, averaged only over the
fixed plan law. During deployment the candidate is the same negative zero-shot rule. -/
@[expose] public noncomputable def auditVisits {L Q : ℕ} (π : FinDist (QueryPlan (Fin L) Q)) (p : Fin L → ℝ) (i : Fin L) : ℝ :=
  π.expect (fun z => charge p (fun j => if j=i then 1 else 0) (QueryPlan.tree Q z))

/-- Only zero-risk sharpness and honesty above 32ε on the single class C=4,s=2
are required here. The hard measurement ceiling is part of the plan type. -/
@[expose] public def CriticalAccurate {L Q : ℕ} (π : FinDist (QueryPlan (Fin L) Q)) (ε δ : ℝ) : Prop :=
  ∀ p : Fin L → ℝ, (∀ i, 0 < p i ∧ p i < 1) → CriticalClass p →
    (negativeRisk p=0 → 1-δ ≤ auditSmall π p) ∧ (32*ε < negativeRisk p → auditSmall π p ≤ δ)

private theorem hit_bounds {I : Type} (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (t : AuditTree I) :
    0 ≤ value p (fun _ => 0) (fun b => if b then 1 else 0) t ∧
    value p (fun _ => 0) (fun b => if b then 1 else 0) t ≤ 1 := by
  induction t with
  | report b => cases b <;> norm_num [value]
  | query i l r hl hr =>
    simp only [value,zero_add]
    have h0 := sub_nonneg.mpr (hp i).2.le
    exact ⟨add_nonneg (mul_nonneg h0 hl.1) (mul_nonneg (hp i).1.le hr.1),by
      nlinarith [mul_le_mul_of_nonneg_left hl.2 h0,mul_le_mul_of_nonneg_left hr.2 (hp i).1.le]⟩

public theorem auditSmall_bounds {L Q : ℕ} (π : FinDist (QueryPlan (Fin L) Q)) (p : Fin L → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) : 0 ≤ auditSmall π p ∧ auditSmall π p ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg (fun z _ => mul_nonneg (π.nonneg _) (hit_bounds _ hp _).1)
  · have hs := Finset.sum_le_sum (s:=Finset.univ) (fun z _ =>
      mul_le_mul_of_nonneg_left (hit_bounds p hp (QueryPlan.tree Q z)).2 (π.nonneg z))
    simpa only [auditSmall,FinDist.expect,mul_one,π.sum_one] using hs

public theorem auditVisits_nonnegative {L Q : ℕ} (π : FinDist (QueryPlan (Fin L) Q)) (p : Fin L → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (i : Fin L) : 0 ≤ auditVisits π p i := by
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (π.nonneg z)
    (charge_nonnegative (QueryPlan.tree Q z) p hp _ (fun x => by split <;> norm_num)))

private theorem avgBounds {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X) (L : ℕ)
    (f : (Fin L → X) → ℝ) (hunit : ∀ w, 0 ≤ f w ∧ f w ≤ 1)
    (good : (Fin L → X) → Prop) [DecidablePred good] (u v : ℝ)
    (hb : ρ.probEvent (fun w => ¬good w) ≤ 1/100) (hu : u ≤ 1) (hv : 0 ≤ v)
    (hvalid : ∀ w, good w → u ≤ f w ∧ f w ≤ v) :
    u-1/100 ≤ (FiniteInformationDivergence.records ρ L).expect f ∧
    (FiniteInformationDivergence.records ρ L).expect f ≤ v+1/100 := by
  let R := FiniteInformationDivergence.records ρ L
  let bad := fun w : Fin L → X => if good w then (0:ℝ) else 1
  have he : R.expect bad = ρ.probEvent (fun w => ¬good w) := by
    unfold FinDist.expect FinDist.probEvent
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro w _
    by_cases h : good w <;> simp [bad,h,R,FiniteInformationDivergence.records,independentSampleLaw,FinDist.probOf]
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun w _ =>
    mul_le_mul_of_nonneg_left (show u-bad w ≤ f w by
      by_cases h : good w
      · simpa [bad,h] using (hvalid w h).1
      · simp [bad,h]; linarith [(hunit w).1]) (R.nonneg w))
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun w _ =>
    mul_le_mul_of_nonneg_left (show f w ≤ v+bad w by
      by_cases h : good w
      · simpa [bad,h] using (hvalid w h).2
      · simp [bad,h]; linarith [(hunit w).2]) (R.nonneg w))
  simp only [mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,R.sum_one,one_mul] at l r
  change u-R.expect bad ≤ R.expect f at l
  change R.expect f ≤ v+R.expect bad at r
  rw [he] at l r
  exact ⟨by linarith,by linarith⟩

/-- One and the same tree samples the common hidden factors and original private plan.
Only its distinguished address changes across the hard and reference hypotheses. -/
@[expose] public noncomputable def forcedExperiment {L Q : ℕ}
    (d : ℕ) (π : FinDist (QueryPlan (Fin L) Q)) (i : Fin L) : AuditTree AuxAddress :=
  let R := FiniteInformationDivergence.records (scalePrior d) L
  randomize (productLaw R π) (fun s => replay i (hiddenMean s.1) (hiddenMean_valid s.1) (QueryPlan.tree Q s.2))

public theorem forced_observation {L Q : ℕ} (d : ℕ) (π : FinDist (QueryPlan (Fin L) Q)) (i : Fin L) (b : ℝ) :
    value (auxMean b) (fun _ => 0) (fun a => if a then 1 else 0) (forcedExperiment d π i) =
      (FiniteInformationDivergence.records (scalePrior d) L).expect
        (fun w => auditSmall π (Function.update (hiddenMean w) i b)) := by
  have c0 : (fun z : AuxAddress => if z=none then (0:ℝ) else 0) = (fun _ => 0) := by funext z; simp
  rw [← c0,forcedExperiment,randomize_value]
  simp_rw [replay_value]
  simp only [product_expect,auditSmall,ite_self]

public theorem forced_visits {L Q : ℕ} (d : ℕ) (π : FinDist (QueryPlan (Fin L) Q)) (i : Fin L) (b : ℝ) :
    charge (auxMean b) (fun z => if z=none then 1 else 0) (forcedExperiment d π i) =
      (FiniteInformationDivergence.records (scalePrior d) L).expect
        (fun w => auditVisits π (Function.update (hiddenMean w) i b) i) := by
  rw [← value_cost]
  simp only [forcedExperiment,randomize_value]
  simp_rw [replay_value]
  simp only [product_expect,value_cost,auditVisits]

public theorem forced_tests {L Q : ℕ} (d : ℕ) (π : FinDist (QueryPlan (Fin L) Q)) (i : Fin L)
    (ε δ : ℝ) (hδ : 0 ≤ δ) (hδmax : δ ≤ 1/16) (hε : 32*ε < 1/(2*(L:ℝ)))
    (hdeep : 64 ≤ (L:ℝ)*marginThreshold d^2) (hacc : CriticalAccurate π ε δ) :
    (∀ j : Fin (d+1), 7/8 ≤ value (auxMean (1/2-marginThreshold j)) (fun _ => 0)
      (fun b => if b then 1 else 0) (forcedExperiment d π i)) ∧
    value (auxMean (1/2+marginThreshold d)) (fun _ => 0)
      (fun b => if b then 1 else 0) (forcedExperiment d π i) ≤ 1/8 := by
  have hunit (w : Fin L → HiddenScale d) (b : ℝ) (hb : 0 < b ∧ b < 1) :
      ∀ j, 0 < Function.update (hiddenMean w) i b j ∧ Function.update (hiddenMean w) i b j < 1 :=
    fun j => by
      by_cases e : j=i
      · subst j; simpa only [Function.update_self] using hb
      · rw [Function.update_of_ne e]; exact hiddenMean_valid w j
  constructor
  · intro j
    rw [forced_observation]
    let b := 1/2-marginThreshold j
    have hb : 0 < b ∧ b < 1 := by dsimp [b]; constructor <;> linarith [marginThreshold_pos j,gap_quarter j]
    have hgap : |b-1/2|=marginThreshold j := by rw [show b-1/2 = -marginThreshold j by dsimp [b]; ring,abs_neg,abs_of_pos (marginThreshold_pos _)]
    have h := (avgBounds (scalePrior d) L (fun w => auditSmall π (Function.update (hiddenMean w) i b))
      (fun w => auditSmall_bounds π _ (hunit w b hb)) _ (1-δ) 1 (forced_class_failure i j b hgap hdeep)
      (by linarith) (by norm_num) (fun w hw => ⟨(hacc _ (hunit w b hb) hw).1 (forced_negativeRisk w i _ (marginThreshold_pos _)),
        (auditSmall_bounds π _ (hunit w b hb)).2⟩)).1
    exact (by linarith : (7/8:ℝ) ≤ 1-δ-1/100).trans h
  · rw [forced_observation]
    let b := 1/2+marginThreshold d
    have hb : 0 < b ∧ b < 1 := by dsimp [b]; constructor <;> linarith [marginThreshold_pos d,gap_quarter d]
    have hgap : |b-1/2|=marginThreshold (⟨d,by omega⟩:Fin (d+1)) := by simp [b,abs_of_pos (marginThreshold_pos d)]
    have h := (avgBounds (scalePrior d) L (fun w => auditSmall π (Function.update (hiddenMean w) i b))
      (fun w => auditSmall_bounds π _ (hunit w b hb)) _ 0 δ (forced_class_failure i ⟨d,by omega⟩ b hgap hdeep)
      (by norm_num) hδ (fun w hw => ⟨(auditSmall_bounds π _ (hunit w b hb)).1,
        (hacc _ (hunit w b hb) hw).2 (by rw [forced_positiveRisk w i _ (marginThreshold_pos d)]; exact hε)⟩)).2
    exact h.trans (by linarith)

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
