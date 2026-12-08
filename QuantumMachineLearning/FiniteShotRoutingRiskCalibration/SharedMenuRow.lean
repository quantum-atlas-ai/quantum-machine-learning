module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PriorProtocol
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MenuInterval
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.RowMixture

/-!
# One shared deployment stream and one independent reference stream per row

Each candidate is a bounded, adaptive decision tree. It may stop early, and its
reported charge is the number of bits it actually reads. All candidates see the
same potential M-bit stream on a calibration input. The ideal sign and near-margin
bit appear only in functions that specify a fresh risk or the comparison remainder.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Evaluate a bounded binary decision policy on the one potential stream. -/
@[expose] public def runMenuPlan : (M : ℕ) → QueryPlan Unit M → (Fin M → Bool) → Bool × ℕ
  | 0,b,_ => (b,0)
  | _+1,.inl b,_ => (b,0)
  | n+1,.inr (_,l,r),s =>
    let v := runMenuPlan n (if s 0 then r else l) (Fin.tail s)
    (v.1,v.2+1)

public theorem runMenuPlan_cap (M : ℕ) (z : QueryPlan Unit M) (s : Fin M → Bool) :
    (runMenuPlan M z s).2 ≤ M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    change Bool ⊕ (Unit × QueryPlan Unit n × QueryPlan Unit n) at z
    rcases z with b | ⟨u,l,r⟩
    · simp [runMenuPlan]
    · simpa only [runMenuPlan,Nat.add_le_add_iff_right] using ih (if s 0 then r else l) (Fin.tail s)

public abbrev MenuPlans (K M : ℕ) := Fin K → QueryPlan Unit M
public abbrev MenuMark (K M : ℕ) := Bool × Bool × MenuPlans K M
public abbrev SharedRow (K M m : ℕ) := MenuMark K M × Bool × (Fin M → Bool) × (Fin m → Bool)

@[expose] public noncomputable def pointLaw {Z : Type} [Fintype Z] (z : Z) : FinDist Z where
  prob a := if a=z then 1 else 0
  nonneg _ := by split <;> norm_num
  sum_one := by simp

@[expose] public noncomputable def priceCoin (D : ℝ) (hD : 0 ≤ D ∧ D ≤ 1) : FinDist Bool where
  prob b := if b then D else 1-D
  nonneg b := by cases b; exact sub_nonneg.mpr hD.2; exact hD.1
  sum_one := by simp

public theorem mean_coin (D : ℝ) (hD : 0 ≤ D ∧ D ≤ 1) (f : Bool → ℝ) :
    (priceCoin D hD).expect f = (1-D)*f false+D*f true := by
  simp only [FinDist.expect,Fintype.sum_bool,priceCoin,Bool.false_eq_true,ite_false,ite_true]
  ring

public theorem mean_point {Z : Type} [Fintype Z] (z : Z) (f : Z → ℝ) :
    (pointLaw z).expect f = f z := by simp [pointLaw,FinDist.expect,ite_mul]

public theorem mean_const {Z : Type} [Fintype Z] (p : FinDist Z) (c : ℝ) :
    p.expect (fun _ => c) = c := by simp only [FinDist.expect,← Finset.sum_mul,p.sum_one,one_mul]

public theorem mean_le_mean {Z : Type} [Fintype Z] (p : FinDist Z) (f g : Z → ℝ) (h : ∀ z, f z ≤ g z) :
    p.expect f ≤ p.expect g := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (p.nonneg z)

@[expose] public noncomputable def sharedKernel {K M : ℕ} (m : ℕ) (P : MenuPlans K M) (p : FinDist Bool)
    (D h : ℝ) (hD : 0 ≤ D ∧ D ≤ 1) : FinDist (SharedRow K M m) :=
  productLaw (pointLaw (trueExpert p,decide (|p.prob true-1/2| ≤ 2*h),P))
    (productLaw (priceCoin D hD) (productLaw (FiniteInformationDivergence.records p M)
      (FiniteInformationDivergence.records p m)))

@[expose] public def menuDecision {K M m : ℕ} (j : Fin K) (w : SharedRow K M m) : Bool × ℕ :=
  runMenuPlan M (w.1.2.2 j) w.2.2.1

/-- The observed risk flag uses the candidate's actual output, the independently
drawn retention bit, and the separate reference bits. -/
@[expose] public noncomputable def menuLoss {K M m : ℕ} (h : ℝ) (j : Fin K) (w : SharedRow K M m) : ℝ :=
  if w.2.1 && refFlag (menuDecision j w).1 h w.2.2.2 then 1 else 0

@[expose] public noncomputable def menuFraction {K M m : ℕ} (j : Fin K) (w : SharedRow K M m) : ℝ :=
  ((menuDecision j w).2:ℝ)/M

/-- Truth and margin labels are analysis-only. The mean on a fresh independently
generated row is the disagreement-weighted risk for the chosen deployment. -/
@[expose] public noncomputable def freshMarkLoss {K M m : ℕ} (j : Fin K) (w : SharedRow K M m) : ℝ :=
  if w.2.1 && decide ((menuDecision j w).1 ≠ w.1.1) then 1 else 0

@[expose] public noncomputable def tailPrice {K M m : ℕ} (η : ℝ) (w : SharedRow K M m) : ℝ :=
  (if w.2.1 && w.1.2.1 then 1 else 0) + η*(if w.2.1 then 1 else 0)

public theorem menuLoss_unit {K M m : ℕ} (h : ℝ) (j : Fin K) (w : SharedRow K M m) :
    0 ≤ menuLoss h j w ∧ menuLoss h j w ≤ 1 := by unfold menuLoss; split <;> norm_num

public theorem menuFraction_unit {K M m : ℕ} (hM : 0 < M) (j : Fin K) (w : SharedRow K M m) :
    0 ≤ menuFraction j w ∧ menuFraction j w ≤ 1 := by
  constructor
  · unfold menuFraction; positivity
  · apply (div_le_one (Nat.cast_pos.mpr hM)).mpr
    exact_mod_cast runMenuPlan_cap M (w.1.2.2 j) w.2.2.1

public theorem shared_surrogate {K M : ℕ} (m : ℕ) (hm : 0 < m) (P : MenuPlans K M) (p : FinDist Bool)
    (D h η : ℝ) (hD : 0 ≤ D ∧ D ≤ 1) (hh : 0 < h) (hη : Real.exp (-2*(m:ℝ)*h^2) ≤ η) (j : Fin K) :
    let κ := sharedKernel m P p D h hD
    κ.expect (fun w => (1-η)*freshMarkLoss j w) ≤ κ.expect (menuLoss h j) ∧
    κ.expect (menuLoss h j) ≤ κ.expect (fun w => freshMarkLoss j w+tailPrice η w) := by
  intro κ
  simp only [κ,sharedKernel,product_expect,mean_point]
  constructor
  · apply mean_le_mean; intro b
    apply mean_le_mean; intro s
    let a := (runMenuPlan M (P j) s).1
    cases b
    · simp [menuLoss,freshMarkLoss,mean_const]
    · have h₁ := (refLoss_bounds m hm p a h η hh hη).1
      by_cases e : a=trueExpert p <;>
        simpa [menuLoss,freshMarkLoss,menuDecision,a,mean_const,refLoss,e] using h₁
  · apply mean_le_mean; intro b
    apply mean_le_mean; intro s
    let a := (runMenuPlan M (P j) s).1
    cases b
    · simp [menuLoss,freshMarkLoss,tailPrice,mean_const]
    · have h₂ := (refLoss_bounds m hm p a h η hh hη).2
      by_cases e : a=trueExpert p <;>
        simpa [menuLoss,freshMarkLoss,menuDecision,a,mean_const,refLoss,tailPrice,e,add_assoc] using h₂

/-- The two terminal means on a fresh input integrate the label price and the
cost of the actual finite stopping program. The independent reference stream
drops out of both formulas. -/
public theorem fresh_kernel_values {K M : ℕ} (m : ℕ) (P : MenuPlans K M) (p : FinDist Bool)
    (D h : ℝ) (hD : 0 ≤ D ∧ D ≤ 1) (j : Fin K) :
    let κ := sharedKernel m P p D h hD
    κ.expect (freshMarkLoss j) = D*(FiniteInformationDivergence.records p M).expect
      (fun s => if (runMenuPlan M (P j) s).1=trueExpert p then 0 else 1) ∧
    κ.expect (fun w => ((menuDecision j w).2:ℝ)) = (FiniteInformationDivergence.records p M).expect
      (fun s => ((runMenuPlan M (P j) s).2:ℝ)) := by
  intro κ
  simp only [κ,sharedKernel,product_expect,mean_point]
  constructor
  · rw [mean_coin]
    simp only [freshMarkLoss,menuDecision,Bool.false_and,Bool.true_and, Bool.false_eq_true,ite_false,
      mean_const,mul_zero,zero_add]
    congr 1
    apply congrArg (FiniteInformationDivergence.records p M).expect
    funext s
    by_cases e : (runMenuPlan M (P j) s).1=trueExpert p <;> simp [e,mean_const]
  · simp only [menuDecision,mean_const]

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
