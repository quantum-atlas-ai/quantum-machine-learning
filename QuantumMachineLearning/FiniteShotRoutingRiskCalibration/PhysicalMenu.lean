module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.SharedMenuRow
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MenuSelection

/-!
# Calibrating actual positive-cost menus on general input distributions

The underlying inputs may be continuous. Integrating the finite physical row
kernel produces a finite observation law for concentration. A fresh row gives
the selected deployment's actual expected regret and number of shots.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Every observed joint kernel probability is integrable under standard measurability
of the finite plan tag, Bernoulli probabilities, and the labeled price. -/
public theorem shared_integrable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K M : ℕ} (m : ℕ) (P : X → MenuPlans K M) (p : X → FinDist Bool) (D : X → ℝ) (h : ℝ)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (hmD : Measurable D) (hp : ∀ b, Measurable (fun x => (p x).prob b))
    (ht : ∀ a : MenuMark K M, MeasurableSet {x | a = (trueExpert (p x),decide (|(p x).prob true-1/2| ≤ 2*h),P x)})
    (w : SharedRow K M m) : Integrable (fun x => (sharedKernel m (P x) (p x) (D x) h (hD x)).prob w) μ := by
  let κ := fun x => sharedKernel m (P x) (p x) (D x) h (hD x)
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    simp only [sharedKernel,productLaw,pointLaw,priceCoin,FiniteInformationDivergence.records,independentSampleLaw]
    apply Measurable.mul (Measurable.ite (ht w.1) measurable_const measurable_const)
    apply Measurable.mul
    · cases w.2.1 <;> simp <;> fun_prop
    · exact (Finset.measurable_prod _ (fun i _ => hp _)).mul (Finset.measurable_prod _ (fun i _ => hp _))
  · filter_upwards with x
    change ‖(κ x).prob w‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg ((κ x).nonneg w),← (κ x).sum_one]
    exact Finset.single_le_sum (fun z _ => (κ x).nonneg z) (Finset.mem_univ w)

/-- A fresh observable plan may read its visible input and an independent private seed;
only the calibration price reads the label. The finite plan type can carry arbitrary
correlations across candidates while all share the actual M-bit deployment prefix. -/
public structure VisibleMenu (V Y S : Type) [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace S]
    (K M : ℕ) where
  input : Measure (V × Y)
  input_probability : IsProbabilityMeasure input
  seed : Measure S
  seed_probability : IsProbabilityMeasure seed
  shot : V → FinDist Bool
  measurable_shot : ∀ b, Measurable (fun v => (shot v).prob b)
  price : V × Y → ℝ
  price_range : ∀ x, 0 ≤ price x ∧ price x ≤ 1
  measurable_price : Measurable price
  plans : V × S → MenuPlans K M
  measurable_fiber : ∀ z, MeasurableSet {v | plans v = z}

attribute [instance] VisibleMenu.input_probability VisibleMenu.seed_probability

namespace VisibleMenu

variable {V Y S : Type} [MeasurableSpace V] [MeasurableSpace Y] [MeasurableSpace S]
    {K M : ℕ} (P : VisibleMenu V Y S K M)

private theorem tag_fiber (h : ℝ) (z : MenuMark K M) :
    MeasurableSet {x : (V × Y) × S | z = (trueExpert (P.shot x.1.1),
      decide (|(P.shot x.1.1).prob true-1/2| ≤ 2*h),P.plans (x.1.1,x.2))} := by
  have hp : Measurable (fun x : (V × Y) × S => (P.shot x.1.1).prob true) :=
    (P.measurable_shot true).comp (measurable_fst.comp measurable_fst)
  have hp1 : MeasurableSet {x : (V × Y) × S | 1/2 ≤ (P.shot x.1.1).prob true} := measurableSet_le measurable_const hp
  have hp2 : MeasurableSet {x : (V × Y) × S | |(P.shot x.1.1).prob true-1/2| ≤ 2*h} :=
    by simpa only [Real.norm_eq_abs,Pi.sub_apply] using measurableSet_le (hp.sub measurable_const).norm (measurable_const (a:=2*h))
  have hm (B : ((V × Y) × S) → Prop) [DecidablePred B] (hB : MeasurableSet {x | B x}) (b : Bool) :
      MeasurableSet {x | b=decide (B x)} := by
    cases b
    · simpa only [false_eq_decide_iff,Set.compl_ofPred] using hB.compl
    · simpa using hB
  have hplan : MeasurableSet {x : (V × Y) × S | P.plans (x.1.1,x.2)=z.2.2} :=
    (P.measurable_fiber z.2.2).preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have he : {x : (V × Y) × S | z = (trueExpert (P.shot x.1.1),
      decide (|(P.shot x.1.1).prob true-1/2| ≤ 2*h),P.plans (x.1.1,x.2))} =
      {x | z.1=decide (1/2 ≤ (P.shot x.1.1).prob true)} ∩
      ({x | z.2.1=decide (|(P.shot x.1.1).prob true-1/2| ≤ 2*h)} ∩
       {x | P.plans (x.1.1,x.2)=z.2.2}) := by ext x; simp [Prod.ext_iff,trueExpert,eq_comm]
  rw [he]
  exact (hm _ hp1 _).inter ((hm _ hp2 _).inter hplan)

@[expose] public noncomputable def kernel (m : ℕ) (h : ℝ) (x : (V × Y) × S) : FinDist (SharedRow K M m) :=
  sharedKernel m (P.plans (x.1.1,x.2)) (P.shot x.1.1) (P.price x.1) h (P.price_range x.1)

public theorem kernel_int (m : ℕ) (h : ℝ) (w : SharedRow K M m) :
    Integrable (fun x => (P.kernel m h x).prob w) (P.input.prod P.seed) :=
  shared_integrable _ m _ _ _ h _ (P.measurable_price.comp measurable_fst)
    (fun b => (P.measurable_shot b).comp (measurable_fst.comp measurable_fst)) (P.tag_fiber h) w

@[expose] public noncomputable def rows (m : ℕ) (h : ℝ) : FinDist (SharedRow K M m) :=
  mixedRecord (P.input.prod P.seed) (P.kernel m h) (P.kernel_int m h)

/-- Fresh risk and cost refer to a new independent draw of input, seed and
deployment stream. Labels influence D alone. -/
@[expose] public noncomputable def risk (j : Fin K) : ℝ := ∫ x : (V × Y) × S,
  P.price x.1*(FiniteInformationDivergence.records (P.shot x.1.1) M).expect
    (fun s => if (runMenuPlan M (P.plans (x.1.1,x.2) j) s).1=trueExpert (P.shot x.1.1) then 0 else 1)
    ∂(P.input.prod P.seed)

@[expose] public noncomputable def cost (j : Fin K) : ℝ := ∫ x : (V × Y) × S,
  (FiniteInformationDivergence.records (P.shot x.1.1) M).expect
    (fun s => ((runMenuPlan M (P.plans (x.1.1,x.2) j) s).2:ℝ))
    ∂(P.input.prod P.seed)

public theorem fresh_values (m : ℕ) (h : ℝ) (j : Fin K) :
    (P.rows m h).expect (freshMarkLoss j) = P.risk j ∧
    (P.rows m h).expect (fun w => ((menuDecision j w).2:ℝ)) = P.cost j := by
  simp only [rows,mixedRecord_expect,risk,cost]
  constructor
  · apply integral_congr_ae; filter_upwards with x
    exact (fresh_kernel_values m _ _ _ h (P.price_range x.1) j).1
  · apply integral_congr_ae; filter_upwards with x
    exact (fresh_kernel_values m _ _ _ h (P.price_range x.1) j).2

private theorem expectation_mono_cond (m : ℕ) (h : ℝ) (f g : SharedRow K M m → ℝ)
    (hall : ∀ x, (P.kernel m h x).expect f ≤ (P.kernel m h x).expect g) :
    (P.rows m h).expect f ≤ (P.rows m h).expect g := by
  simp only [rows,mixedRecord_expect]
  have hi (v : SharedRow K M m → ℝ) : Integrable (fun x => (P.kernel m h x).expect v) (P.input.prod P.seed) :=
    integrable_finsetSum _ (fun z _ => (P.kernel_int m h z).mul_const (v z))
  exact integral_mono (hi _) (hi _) hall

public theorem mean_risk_bounds (m : ℕ) (hm : 0 < m) (h η : ℝ) (hh : 0 < h)
    (hη : Real.exp (-2*(m:ℝ)*h^2) ≤ η) (j : Fin K) :
    (1-η)*P.risk j ≤ (P.rows m h).expect (menuLoss h j) ∧
    (P.rows m h).expect (menuLoss h j) ≤ P.risk j+(P.rows m h).expect (tailPrice η) := by
  rw [← (P.fresh_values m h j).1]
  have hw (x : (V × Y) × S) := shared_surrogate m hm (P.plans (x.1.1,x.2)) (P.shot x.1.1)
    (P.price x.1) h η (P.price_range _) hh hη j
  constructor
  · have h1 := P.expectation_mono_cond m h _ _ (fun x => (hw x).1)
    have scalar (w : SharedRow K M m) : (P.rows m h).prob w*((1-η)*freshMarkLoss j w) =
        (1-η)*((P.rows m h).prob w*freshMarkLoss j w) := by ring
    simpa only [FinDist.expect,scalar,←Finset.mul_sum] using h1
  · have h2 := P.expectation_mono_cond m h _ _ (fun x => (hw x).2)
    simpa only [FinDist.expect,mul_add,Finset.sum_add_distrib] using h2

end VisibleMenu
end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
