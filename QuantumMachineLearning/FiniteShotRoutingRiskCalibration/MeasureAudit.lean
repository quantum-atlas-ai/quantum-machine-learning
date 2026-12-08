module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.RowMixture
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MeasureMargin
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.FixedTailRate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population audit on general measurable input laws

A row type can include the label and separately simulated candidate coins.
Only the orientation, retention and reference record need survive compression.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Measurable fixed trained model and independent calibration input distribution. -/
public structure AuditPopulation (X : Type) [MeasurableSpace X] where
  input : Measure X
  input_probability : IsProbabilityMeasure input
  shot : X → FinDist Bool
  measurable_shot : ∀ b, Measurable (fun x => (shot x).prob b)
  candidate : X → Bool
  measurable_candidate : Measurable candidate
  price : X → ℝ
  price_range : ∀ x, 0 ≤ price x ∧ price x ≤ 1
  measurable_price : Measurable price

attribute [instance] AuditPopulation.input_probability

namespace AuditPopulation

/-- A zero-shot deployed decision reads only the public input and a fresh private seed.
The labeled calibration law can correlate inputs with their labels; the seed law is its
independent product. The price may read the label, while the physical Bernoulli law
reads only the public input. -/
@[expose] public noncomputable def ofVisible {V Y S : Type} [MeasurableSpace V] [MeasurableSpace Y]
    [MeasurableSpace S] (μ : Measure (V × Y)) (ν : Measure S) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (p : V → FinDist Bool) (hp : ∀ b, Measurable (fun v => (p v).prob b))
    (D : V × Y → ℝ) (hD : Measurable D) (hrange : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (decide : V × S → Bool) (hdec : Measurable decide) : AuditPopulation ((V × Y) × S) where
  input := μ.prod ν
  input_probability := inferInstance
  shot z := p z.1.1
  measurable_shot b := (hp b).comp (measurable_fst.comp measurable_fst)
  candidate z := decide (z.1.1,z.2)
  measurable_candidate := hdec.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  price z := D z.1
  price_range z := hrange z.1
  measurable_price := hD.comp measurable_fst

variable {X : Type} [MeasurableSpace X] (P : AuditPopulation X)

/-- The monetary weight of a true disagreement at an input, including threshold ties. -/
@[expose] public noncomputable def errorAt (x : X) : ℝ :=
  if P.candidate x = trueExpert (P.shot x) then 0 else P.price x

/-- Fresh-input population regret on an arbitrary measurable input distribution. -/
@[expose] public noncomputable def risk : ℝ := ∫ x, P.errorAt x ∂P.input

/-- The conditional reference-record kernel compresses any input law to finitely many outputs. -/
@[expose] public noncomputable def records (n : ℕ) : FinDist (AuditRow Bool n) :=
  mixedRecord P.input (fun x => conditionalRow (P.candidate x) (P.price x) (P.price_range x) (P.shot x) n)
    (conditionalRow_integrable P.input P.candidate P.price P.shot P.price_range P.measurable_candidate
      P.measurable_price P.measurable_shot n)

/-- Every finite conditional observation has integrable conditional expectation under mixing. -/
private theorem kernel_integrable {Ω : Type} [Fintype Ω] (κ : X → FinDist Ω)
    (hk : ∀ z, Integrable (fun x => (κ x).prob z) P.input) (f : Ω → ℝ) :
    Integrable (fun x => (κ x).expect f) P.input := integrable_finsetSum _ (fun z _ => (hk z).mul_const _)

/-- The distribution of retained flags on the actual, finite-valued observations. -/
public theorem flag_mean (sch : ScheduledShots) (d : ℕ) :
    (P.records (sch.shots d)).expect (fun z => if realizedFlag id sch d z then (1:ℝ) else 0) =
      ∫ x, P.price x * flagProbability sch d (P.shot x) (P.candidate x) ∂P.input := by
  unfold records
  rw [mixedRecord_expect]
  simp only [conditionalFlag_eq]

/-- The weighted flag integrand is integrable for every prefix length. -/
private theorem flag_integrable (sch : ScheduledShots) (d : ℕ) :
    Integrable (fun x => P.price x * flagProbability sch d (P.shot x) (P.candidate x)) P.input := by
  simpa only [conditionalFlag_eq] using P.kernel_integrable
    (fun x => conditionalRow (P.candidate x) (P.price x) (P.price_range x) (P.shot x) (sch.shots d))
    (conditionalRow_integrable P.input P.candidate P.price P.shot P.price_range P.measurable_candidate
      P.measurable_price P.measurable_shot _) (fun z => if realizedFlag id sch d z then (1:ℝ) else 0)

/-- The true ideal-error integrand is measurable and integrable, with no restriction on support. -/
private theorem error_integrable : Integrable P.errorAt P.input := by
  have htrue : Measurable (fun x => trueExpert (P.shot x)) := by
    apply measurable_to_bool
    convert measurableSet_le (measurable_const (a := (1/2:ℝ))) (P.measurable_shot true) using 1
    ext x
    simp [trueExpert]
  have hf : Measurable P.errorAt := Measurable.ite
    (measurableSet_eq_fun P.measurable_candidate htrue) measurable_const P.measurable_price
  apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall _)
  intro x
  unfold errorAt
  split <;> simp [abs_of_nonneg (P.price_range x).1, (P.price_range x).2]

/-- On a general input law, the uncapped joint-row flag mean conservatively dominates
the true priced misrouting risk independently of the margin distribution. -/
public theorem honest_flag (d : ℕ) :
    (3/4)*P.risk ≤ (P.records ((referenceSchedule d).shots d)).expect
      (fun z => if realizedFlag id (referenceSchedule d) d z then (1:ℝ) else 0) := by
  rw [flag_mean]
  unfold risk
  rw [← integral_const_mul]
  apply integral_mono ((P.error_integrable).const_mul _) (P.flag_integrable _ _)
  intro x
  have hh := priceRisk_lower (X:=Unit) (fun _ => P.price x) (fun _ => (P.price_range x).1)
    (fun _ => P.shot x) (fun _ => P.candidate x) (referenceSchedule d) d (1/4)
    ((reference_error_sum d).trans (by norm_num))
  norm_num [priceRisk, errorAt] at hh ⊢
  exact hh

/-- The true fresh-input risk never exceeds one. -/
public theorem risk_le_one : P.risk ≤ 1 := by
  calc
    P.risk ≤ ∫ _ : X, (1:ℝ) ∂P.input := by
      apply integral_mono P.error_integrable (integrable_const _)
      intro x
      unfold errorAt
      split <;> first | exact zero_le_one | exact (P.price_range x).2
    _ = 1 := by simp

/-- A physical block is honest for any measurable input law, also with an atomic tie
or a nonatomic input region and at every hard calibration budget. -/
public theorem block_honest (d m : ℕ) (hm : 0 < m) (q u : ℝ) :
    let sch := referenceSchedule d
    (P.records (sch.shots d)).probEvent (fun z : Fin m → AuditRow Bool (sch.shots d) =>
      auditReport (realizedCharge id sch d) (realizedFlag id sch d) m q u z < P.risk) ≤ Real.exp (-u) :=
  blockReport_honest _ _ _ m hm q u _ P.risk_le_one (P.honest_flag d)

/-- Loss-weighted margin condition on the original, possibly nonatomic training-independent
population. The candidate's independent seed may be included in X. -/
@[expose] public def Tail (C s : ℝ) : Prop :=
  ∀ t > 0, (∫ x, if bernoulliMargin (P.shot x) ≤ t then P.price x else 0 ∂P.input) ≤ C*t^s

private theorem price_integrable : Integrable P.price P.input :=
  (integrable_const (1:ℝ)).mono' P.measurable_price.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simp [abs_of_nonneg (P.price_range x).1, (P.price_range x).2])

private theorem measurable_gap : Measurable (fun x => bernoulliMargin (P.shot x)) := by
  unfold bernoulliMargin
  exact continuous_abs.measurable.comp ((P.measurable_shot true).sub_const (1/2))

/-- Risk calibration bias on any measurable input law, evaluated for the same observable
flag that the physical budgeted procedure computes. -/
public theorem flag_upper (sch : ScheduledShots) (d : ℕ) (C s : ℝ) (hs : 0 < s) (ht : P.Tail C s) :
    (P.records (sch.shots d)).expect (fun z => if realizedFlag id sch d z then (1:ℝ) else 0) ≤
      P.risk + prefixResidual sch C s d := by
  let g (x : X) := bernoulliMargin (P.shot x)
  let h := marginThreshold d
  let c : ℝ := (sch.shots d : ℝ)/2
  have hh : 0 < h := marginThreshold_pos d
  have hc : 0 < c := div_pos (Nat.cast_pos.mpr (sch.positive _)) (by norm_num)
  let small (x : X) := if g x ≤ 2*h then P.price x else 0
  let large (x : X) := P.price x * Real.exp (-c*(g x)^2)
  have hg (x : X) : 0 ≤ g x := abs_nonneg _
  have hsi : Integrable small P.input := P.price_integrable.indicator (measurableSet_le P.measurable_gap measurable_const)
  have hli : Integrable large P.input := by
    apply (integrable_const (1:ℝ)).mono' _ (Filter.Eventually.of_forall _)
    · change AEStronglyMeasurable (fun x => P.price x * Real.exp (-c*(g x)^2)) P.input
      have hm : Measurable g := P.measurable_gap
      exact (P.measurable_price.mul (Real.measurable_exp.comp (measurable_const.mul (hm.pow_const _)))).aestronglyMeasurable
    · intro x
      have he : Real.exp (-c*g x^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (P.price_range x).1 (Real.exp_pos _).le)]
      exact (mul_le_mul_of_nonneg_left he (P.price_range x).1).trans (by simpa using (P.price_range x).2)
  have hub (x : X) : P.price x * flagProbability sch d (P.shot x) (P.candidate x) ≤ P.errorAt x + small x + large x := by
    have hz := flagProbability_complement sch d (P.shot x) (P.candidate x)
    have hpos : 0 ≤ (P.shot x).probEvent (fun z : Fin (sch.shots d) → Bool => agreed sch d (P.candidate x) (streamFromRecord z)) :=
      Finset.sum_nonneg fun z _ => Finset.prod_nonneg fun i _ => (P.shot x).nonneg _
    have hunit : P.price x * flagProbability sch d (P.shot x) (P.candidate x) ≤ P.price x :=
      (mul_le_mul_of_nonneg_left (by linarith : flagProbability sch d (P.shot x) (P.candidate x) ≤ 1)
        (P.price_range x).1).trans_eq (mul_one _)
    have hl : 0 ≤ large x := mul_nonneg (P.price_range x).1 (Real.exp_pos _).le
    by_cases her : P.candidate x = trueExpert (P.shot x)
    · simp only [errorAt, her, ite_true, zero_add]
      by_cases hb : g x ≤ 2*h
      · simpa [small, hb, her] using hunit.trans (le_add_of_nonneg_right hl)
      · have hu := unresolved_le sch d d le_rfl (P.shot x) (trueExpert (P.shot x))
          (by rw [oriented_trueExpert]; exact le_of_not_ge hb)
        change flagProbability sch d (P.shot x) (trueExpert (P.shot x)) ≤ _ at hu
        rw [oriented_trueExpert] at hu
        simp only [small, hb, ite_false, zero_add]
        apply (mul_le_mul_of_nonneg_left hu (P.price_range x).1).trans
        apply mul_le_mul_of_nonneg_left _ (P.price_range x).1
        apply Real.exp_le_exp.mpr
        dsimp [g,c]
        ring_nf
        exact le_rfl
    · have hsmall : 0 ≤ small x := by unfold small; split <;> first | exact (P.price_range x).1 | exact le_rfl
      simp only [errorAt, her, ite_false]
      linarith
  have hgint := gaussian_margin_integral P.input P.price g P.measurable_price P.measurable_gap
    P.price_range hg C s 1 c hs zero_lt_one hc ht
  simp only [div_one] at hgint
  have hsmall := ht (2*h) (by positivity)
  rw [P.flag_mean]
  calc
    _ ≤ ∫ x, P.errorAt x + small x + large x ∂P.input :=
      integral_mono (P.flag_integrable sch d) ((P.error_integrable.add hsi).add hli) hub
    _ ≤ _ := by
      rw [integral_add (f := fun x => P.errorAt x + small x) (g := large) (P.error_integrable.add hsi) hli, integral_add P.error_integrable hsi]
      change P.risk + (∫ x, small x ∂P.input) + (∫ x, large x ∂P.input) ≤ _
      change (∫ x, large x ∂P.input) ≤ _ at hgint
      change (∫ x, small x ∂P.input) ≤ _ at hsmall
      unfold prefixResidual
      dsimp [h,c] at *
      linarith only [hsmall, hgint]

/-- A scalar bound for the reference charges, retaining the actual integrated price and risk. -/
@[expose] public noncomputable def ledger (sch : ScheduledShots) (d : ℕ) (C s : ℝ) : ℝ :=
  (∫ x, P.price x ∂P.input) * sch.shots 0 +
    ∑ j ∈ Finset.range d, extraShots sch j * (P.risk + prefixResidual sch C s j)

/-- The cost of actual observed rows is bounded by this general fixed-tail ledger. -/
public theorem cost_upper (sch : ScheduledShots) (d : ℕ) (C s : ℝ) (hs : 0 < s) (ht : P.Tail C s) :
    (P.records (sch.shots d)).expect (realizedCharge id sch d) ≤ P.ledger sch d C s := by
  unfold records
  rw [mixedRecord_expect]
  simp_rw [conditionalCharge_eq, rowCharge_expect sch _ _ d d le_rfl]
  have he (x : X) : P.price x * ((sch.shots 0:ℝ) + ∑ j ∈ Finset.range d, extraShots sch j *
      flagProbability sch j (P.shot x) (P.candidate x)) = P.price x * (sch.shots 0:ℝ) +
      ∑ j ∈ Finset.range d, extraShots sch j * (P.price x * flagProbability sch j (P.shot x) (P.candidate x)) := by
    simp only [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  have hI (j : ℕ) : Integrable
      (fun x => extraShots sch j * (P.price x * flagProbability sch j (P.shot x) (P.candidate x))) P.input :=
    (P.flag_integrable sch j).const_mul _
  rw [integral_add (P.price_integrable.mul_const _) (integrable_finsetSum (Finset.range d) (fun j _ => hI j)),
    integral_mul_const, integral_finsetSum (Finset.range d) (fun j _ => hI j)]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j _
  rw [integral_const_mul, ← P.flag_mean sch j]
  exact mul_le_mul_of_nonneg_left (P.flag_upper sch j C s hs ht) (sub_nonneg.mpr
    (Nat.cast_le.mpr (sch.increasing (Nat.le_succ j))))

/-- A fresh-input probability law, potentially continuous, produces finite calibration
records whose actual capped and sorted reports use only finite ledger and tail conditions. -/
public theorem median_fixedTail (d m r : ℕ) (hm : 0 < m) (C s q u target : ℝ)
    (hs : 0 < s) (hq : 0 < q) (ht : P.Tail C s) (horder : P.risk ≤ target)
    (hscale : (4/3)*(2*(P.risk+prefixResidual (referenceSchedule d) C s d)+4*u/m) ≤ target)
    (hbudget : 2*Real.exp (-u) + m*P.ledger (referenceSchedule d) d C s/q ≤ 1/4) :
    let sch := referenceSchedule d
    let law := P.records (sch.shots d)
    let report := auditReport (realizedCharge id sch d) (realizedFlag id sch d) m q u
    (iidBlockLaw law m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow Bool (sch.shots d) =>
      sortedBlockMedian r (report ∘ z) < P.risk ∨ target < sortedBlockMedian r (report ∘ z)) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  dsimp only
  let sch := referenceSchedule d
  let law := P.records (sch.shots d)
  apply median_of_endpoint_errors _ _ _ r _ _ horder
  have h1 := P.block_honest d m hm q u
  let charge := realizedCharge (X:=Bool) id sch d
  have hn (z) : 0 ≤ charge z := by
    dsimp [charge,realizedCharge]
    split
    · exact rowCharge_nonnegative ..
    · exact le_rfl
  have h2 := blockReport_sharp law charge hn (realizedFlag id sch d) m hm q u target hq (by
    apply le_trans _ hscale
    have h := P.flag_upper sch d C s hs ht
    dsimp only [law]
    linarith)
  have h3 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.cost_upper sch d C s hs ht) (Nat.cast_nonneg (α:=ℝ) m)) hq.le
  dsimp only [sch, law, charge] at h1 h2 h3
  linarith only [h1,h2,h3,hbudget]

/-- The exact same three-phase depth function bounds the real mean work on an arbitrary
input distribution. The scalar ledger depends on it only through total price and risk. -/
public theorem ledger_phases (d : ℕ) (C s : ℝ) (hC : 0 ≤ C) (hs : 0 < s) :
    P.ledger (referenceSchedule d) d C s ≤ normalWork d C s + 40*(4:ℝ)^d*P.risk := by
  let W := ∫ x, P.price x ∂P.input
  have hW : W ≤ 1 := by
    calc
      _ ≤ ∫ _ : X, (1:ℝ) ∂P.input := integral_mono P.price_integrable (integrable_const _) (fun x => (P.price_range x).2)
      _ = 1 := by simp
  have hR0 : 0 ≤ P.risk := integral_nonneg fun x => by unfold errorAt; split <;> first | exact le_rfl | exact (P.price_range x).1
  have hRW : P.risk ≤ W := integral_mono P.error_integrable P.price_integrable fun x => by
    unfold errorAt
    split <;> first | exact (P.price_range x).1 | exact le_rfl
  let w (b : Bool) := if b then P.risk else W-P.risk
  let p (_ : Bool) := orientationLaw true
  let a (b : Bool) := !b
  have hw (b : Bool) : 0 ≤ w b := by cases b <;> simp [w, hR0, sub_nonneg.mpr hRW]
  have hsum : ∑ b, w b = W := by simp [w]
  have hrisk : priceRisk w p a = P.risk := by norm_num [priceRisk, w, p, a, trueExpert, orientationLaw]
  have he := concreteLedger_phases w hw p a d C s hC hs
  unfold blockLedger at he
  rw [hsum, hrisk] at he
  change P.ledger (referenceSchedule d) d C s ≤ _ at he
  rcases reference_endpoints d with ⟨he0,hed⟩
  rw [he0,hed] at he
  push_cast at he
  unfold normalWork tailFactor
  linarith only [he,hW]

/-- Fully measured data may have arbitrary support. The sufficient conditions involve only
the external resources, the fixed tail class, and the target precision, with the small-risk
regime as the comparison assumption. -/
public theorem rate (d m r : ℕ) (ε C s q : ℝ) (hε : 0 < ε) (hC : 0 ≤ C)
    (hs : 0 < s) (hq : 0 < q) (hm : 1 ≤ (m:ℝ)*ε) (hm' : (m:ℝ)*ε ≤ 2)
    (hd : 100000*(4:ℝ)^d ≤ q) (hr : P.risk ≤ ε) (ht : P.Tail C s)
    (hbias : tailFactor C s * marginThreshold d ^ s ≤ ε)
    (hbudget : 64*normalWork d C s ≤ ε*q) :
    let sch := referenceSchedule d
    let law := P.records (sch.shots d)
    let report := auditReport (realizedCharge id sch d) (realizedFlag id sch d) m q (Real.log 64)
    (iidBlockLaw law m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow Bool (sch.shots d) =>
      sortedBlockMedian r (report ∘ z) < P.risk ∨ 32*ε < sortedBlockMedian r (report ∘ z)) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  have hn : 0 < m := by
    cases m with
    | zero => norm_num at hm
    | succ m => omega
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log 64 ≤ 5 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  apply P.median_fixedTail d m r hn C s q (Real.log 64) (32*ε) hs hq ht (by linarith)
  · have hres := (scheduled_residual_le d d C s hC hs).trans hbias
    have hw : 4*Real.log 64/m ≤ 20*ε := by apply (div_le_iff₀ hmR).mpr; linarith
    linarith
  · have hW := P.ledger_phases d C s hC hs
    have hnW : (m:ℝ)*normalWork d C s ≤ q/32 := by
      linarith only [mul_le_mul_of_nonneg_left hbudget hmR.le, mul_le_mul_of_nonneg_right hm' hq.le]
    have hL := mul_le_mul_of_nonneg_left hr (show 0 ≤ 40*(4:ℝ)^d by positivity)
    have hrW := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 40*(4:ℝ)^d by positivity)
    have hh : (m:ℝ)*P.ledger (referenceSchedule d) d C s / q ≤ 1/16 := by
      apply (div_le_iff₀ hq).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hW hmR.le, mul_le_mul_of_nonneg_left hL hmR.le, hnW, hrW, hd, hq]
    rw [Real.exp_neg, Real.exp_log (by norm_num : 0 < (64:ℝ))]
    linarith

end AuditPopulation
end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
