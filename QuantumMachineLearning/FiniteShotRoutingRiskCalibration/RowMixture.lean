module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.CalibrationBlock
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Observable rows for general input distributions

The calibration transcript for a fixed decision orientation consists of a
retention coin and finitely many potential reference bits. Its unconditional
law is finite even if calibration inputs are sampled from a continuum.

-/

open MeasureTheory
open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Integrate any finite-observation conditional kernel against an arbitrary input law. -/
@[expose] public noncomputable def mixedRecord {X Ω : Type} [MeasurableSpace X] [Fintype Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : X → FinDist Ω)
    (hk : ∀ z, Integrable (fun x => (κ x).prob z) μ) : FinDist Ω where
  prob z := ∫ x, (κ x).prob z ∂μ
  nonneg z := integral_nonneg (fun x => (κ x).nonneg z)
  sum_one := by
    rw [← integral_finsetSum Finset.univ (fun z _ => hk z)]
    simp only [FinDist.sum_one, integral_const, probReal_univ, one_smul]

/-- A finite reported observable has as its unconditional expectation precisely the integral
of the conditional expectations; no finiteness of the input distribution is assumed. -/
public theorem mixedRecord_expect {X Ω : Type} [MeasurableSpace X] [Fintype Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : X → FinDist Ω)
    (hk : ∀ z, Integrable (fun x => (κ x).prob z) μ) (f : Ω → ℝ) :
    (mixedRecord μ κ hk).expect f = ∫ x, (κ x).expect f ∂μ := by
  unfold FinDist.expect mixedRecord
  rw [integral_finsetSum Finset.univ (fun z _ => (hk z).mul_const (f z))]
  simp only [integral_mul_const]

/-- Deterministically encode a row's simulated orientation in the compressed record;
all other factors are the independent physical draws conditional on the input. -/
@[expose] public def orientationLaw (a : Bool) : FinDist Bool where
  prob b := if b=a then 1 else 0
  nonneg b := by split <;> norm_num
  sum_one := by cases a <;> simp

/-- A single conditional row, retaining the input with probability D, now uses only a
Boolean decision mark instead of storing the original input itself. -/
@[expose] public noncomputable def conditionalRow (a : Bool) (D : ℝ) (hD : 0 ≤ D ∧ D ≤ 1)
    (p : FinDist Bool) (n : ℕ) : FinDist (AuditRow Bool n) :=
  auditRowLaw (orientationLaw a) (fun _ => D) (fun _ => hD) (fun _ => p) n

/-- The compressed conditional record has the true retention-weighted flag mean. -/
public theorem conditionalFlag_eq (a : Bool) (D : ℝ) (hD : 0 ≤ D ∧ D ≤ 1)
    (p : FinDist Bool) (sch : ScheduledShots) (d : ℕ) :
    (conditionalRow a D hD p (sch.shots d)).expect
      (fun z => if realizedFlag id sch d z then (1:ℝ) else 0) =
      D * flagProbability sch d p a := by
  unfold conditionalRow
  rw [realizedFlag_expect]
  cases a <;> simp [orientationLaw]

/-- The exact ordered path costs also pass through the compressed row. -/
public theorem conditionalCharge_eq (a : Bool) (D : ℝ) (hD : 0 ≤ D ∧ D ≤ 1)
    (p : FinDist Bool) (sch : ScheduledShots) (d : ℕ) :
    (conditionalRow a D hD p (sch.shots d)).expect (realizedCharge id sch d) =
      D * ∑ z : Fin (sch.shots d) → Bool, p.probOf z * rowCharge sch a (streamFromRecord z) d := by
  unfold conditionalRow
  rw [realizedCharge_expect]
  cases a <;> simp [orientationLaw]

/-- Measurability of the input-dependent Bernoulli means, price and orientation guarantees
integrability of every physical record probability without a finite support assumption. -/
public theorem conditionalRow_integrable {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (a : X → Bool) (D : X → ℝ) (p : X → FinDist Bool)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (hma : Measurable a) (hmD : Measurable D)
    (hmp : ∀ b, Measurable (fun x => (p x).prob b)) (n : ℕ) (z : AuditRow Bool n) :
    Integrable (fun x => (conditionalRow (a x) (D x) (hD x) (p x) n).prob z) μ := by
  let κ (x : X) := conditionalRow (a x) (D x) (hD x) (p x) n
  apply (integrable_const (1:ℝ)).mono'
  · change AEStronglyMeasurable (fun x => (if z.1=a x then (1:ℝ) else 0) *
      (if z.2.1 then D x else 1-D x) * (p x).probOf z.2.2) μ
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Measurable.ite (measurableSet_eq_fun measurable_const hma) measurable_const measurable_const
      · cases z.2.1 <;> simp <;> fun_prop
    · exact Finset.measurable_prod _ (fun i _ => hmp _)
  · apply Filter.Eventually.of_forall
    intro x
    change ‖(κ x).prob z‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg ((κ x).nonneg _), ← (κ x).sum_one]
    exact Finset.single_le_sum (fun i _ => (κ x).nonneg i) (Finset.mem_univ z)

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
