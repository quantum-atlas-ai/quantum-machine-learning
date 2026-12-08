module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PhysicalMenu

/-!
# The selected policy on independent deployment data

The statistical event for the selected index holds jointly with mean-budget
feasibility, its hard deployment cap, and comparison with each feasible
known-tail rule in the menu. The two calibration streams and deployment budget
are separate resources.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration.VisibleMenu

variable {V Y S : Type} [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace S]
    {K M : ℕ} (P : VisibleMenu V Y S K M)

/-- Weighted contribution of the physical margin layer and the allowed reference error. -/
@[expose] public noncomputable def bias (h η : ℝ) : ℝ := ∫ x : (V × Y) × S,
  P.price x.1*(if |(P.shot x.1.1).prob true-1/2| ≤ 2*h then 1 else 0)+η*P.price x.1 ∂(P.input.prod P.seed)

public theorem weighted_bias (m : ℕ) (h η : ℝ) :
    (P.rows m h).expect (tailPrice η) = P.bias h η := by
  rw [rows,mixedRecord_expect,bias]
  apply integral_congr_ae; filter_upwards with x
  simp only [kernel,sharedKernel,product_expect,mean_point,mean_coin,tailPrice]
  by_cases hx : |(P.shot x.1.1).prob true-1/2| ≤ 2*h <;>
    simp only [hx,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_true,ite_false,
      mul_zero,mul_one,add_zero,zero_add,mean_const] <;> ring

/-- The fixed weighted tail of the actual input law supplies the comparator bias
used by the global selection theorem. -/
public theorem bias_power (h η C s : ℝ) (hh : 0 < h) (hη : 0 ≤ η)
    (htail : ∀ u>0, (∫ x : (V × Y) × S, P.price x.1*
      (if |(P.shot x.1.1).prob true-1/2| ≤ u then (1:ℝ) else 0) ∂(P.input.prod P.seed)) ≤ C*u^s) :
    P.bias h η ≤ C*(2*h)^s+η := by
  let ν := P.input.prod P.seed
  let D := fun x : (V × Y) × S => P.price x.1
  let t := fun x : (V × Y) × S => |(P.shot x.1.1).prob true-1/2| ≤ 2*h
  have hmD : Measurable D := P.measurable_price.comp measurable_fst
  have hint : Integrable D ν := (integrable_const (1:ℝ)).mono' hmD.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (P.price_range _).1]; exact (P.price_range _).2))
  have hprob : Measurable (fun x : (V × Y) × S => (P.shot x.1.1).prob true) :=
    (P.measurable_shot true).comp (measurable_fst.comp measurable_fst)
  have ht : MeasurableSet {x | t x} := by
    simpa only [t,Real.norm_eq_abs,Pi.sub_apply] using measurableSet_le (hprob.sub measurable_const).norm (measurable_const (a:=2*h))
  have hig : Integrable (fun x => D x*(if t x then (1:ℝ) else 0)) ν := by
    have h := hint.indicator ht
    convert h using 1
    funext x; by_cases e : t x <;> simp [Set.indicator,e]
  have hmean : (∫ x, D x ∂ν) ≤ 1 := by
    have h := integral_mono hint (integrable_const (1:ℝ)) (fun x => (P.price_range x.1).2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  change (∫ x, D x*(if t x then 1 else 0)+η*D x ∂ν) ≤ _
  rw [integral_add hig (hint.const_mul η),integral_const_mul]
  have h2 := htail (2*h) (by linarith)
  change (∫ x, D x*(if t x then 1 else 0) ∂ν) ≤ _ at h2
  linarith [mul_le_mul_of_nonneg_left hmean hη]

private theorem zero_mean (j : Fin K)
    (hzero : ∀ v s, (runMenuPlan M (P.plans v j) s).2=0) : P.cost j=0 := by
  simp [cost,hzero,mean_const]

public theorem calibration_menu (m n Q : ℕ) (hm : 0<m) (hn : 0<n) (hM : 0<M)
    (hQ : n*(m+M) ≤ Q) (h η B δ : ℝ) (hh : 0<h) (ηhi : η<1)
    (ηlo : Real.exp (-2*(m:ℝ)*h^2) ≤ η) (hB : 0≤B) (hδ : 0<δ)
    (knownZero : Fin K → Bool) (hz : ∀ j, knownZero j=true → ∀ v s, (runMenuPlan M (P.plans v j) s).2=0)
    (fallback : Fin K) (hf : knownZero fallback=true) :
    let u := Real.log (4*(K:ℝ)/δ)
    let Ω := SharedRow K M m
    let tag := selected (n:=n) (menuLoss (K:=K) (M:=M) (m:=m) h) menuFraction knownZero M u η B hB fallback hf
    let U := menuRiskReport (n:=n) (menuLoss (K:=K) (M:=M) (m:=m) h) u η
    n*(m+M) ≤ Q ∧
    (P.rows m h).probEvent (fun w : Fin n → Ω =>
      let J := tag w
      ¬(P.risk J ≤ U w J ∧ P.cost J ≤ B ∧
        (∀ v s, (runMenuPlan M (P.plans v J) s).2 ≤ M) ∧
        ∀ j, (knownZero j=true ∨ 2*P.cost j+4*(M:ℝ)*u/n ≤ B ∨ (M:ℝ) ≤ B) →
          U w J ≤ min 1 ((2*(P.risk j+P.bias h η)+4*u/n)/(1-η)))) ≤ δ := by
  intro u Ω tag U
  refine ⟨hQ,?_⟩
  have hMn : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hK : 0 < (K:ℝ) := Nat.cast_pos.mpr (by have := fallback.isLt; omega)
  have hval : 4*(K:ℝ)*Real.exp (-u) = δ := by
    dsimp [u]; rw [Real.exp_neg,Real.exp_log (by positivity)]; field_simp
  have hcost (j : Fin K) : P.cost j = (M:ℝ)*(P.rows m h).expect (menuFraction j) := by
    rw [← (P.fresh_values m h j).2]
    change (∑ z, (P.rows m h).prob z*((menuDecision j z).2:ℝ)) = M*_
    have he : (P.rows m h).expect (menuFraction j) =
        (∑ z, (P.rows m h).prob z*((menuDecision j z).2:ℝ))/(M:ℝ) := by
      simp only [FinDist.expect,menuFraction,div_eq_mul_inv,←mul_assoc,Finset.sum_mul]
    rw [he]; field_simp
  have hr (j : Fin K) : P.risk j ≤ 1 := by
    rw [← (P.fresh_values m h j).1,← mean_const (P.rows m h) 1]
    exact mean_le_mean _ _ _ (fun z => by unfold freshMarkLoss; split <;> norm_num)
  have ht := simultaneous_menu (P.rows m h) K n hn (menuLoss h) menuFraction
    (fun j z => menuLoss_unit h j z) (fun j z => menuFraction_unit hM j z)
    P.risk P.cost (fun _ => P.bias h η) hr M u η B hMn.le ηhi hB
    (fun j => (P.mean_risk_bounds m hm h η hh ηlo j).1)
    (fun j => (P.mean_risk_bounds m hm h η hh ηlo j).2.trans_eq (by rw [P.weighted_bias]))
    hcost knownZero (fun j z => P.zero_mean j (hz j z)) fallback hf
  rw [hval] at ht
  apply (event_subset (P.rows m h) n _ _ ?_).trans ht
  intro w hw
  dsimp only at hw ⊢
  intro hold
  rcases hold with ⟨hR,hC,hcmp⟩
  exact hw ⟨hR,hC,(fun v s => runMenuPlan_cap M _ s),hcmp⟩

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration.VisibleMenu
