module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurablePauliReadout
public import Mathlib.Probability.Kernel.Defs
import QuantumInfo.Channels.Dual
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.VectorMeasure.Order
import Mathlib.Topology.Instances.Matrix

/-!

# Scalar Born laws for measurable adaptive measurements

Pairing a normalized positive operator-valued measure with a density matrix
gives a genuine probability measure. A policy with measurable event effects
then gives a Markov kernel on arbitrary measurable outcome spaces.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory ProbabilityTheory
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Foundations.PureStateMath (IsDensityOperator Operator)
open scoped ComplexOrder

noncomputable section
public section

/-- The real additive trace pairing with the input operator. -/
private def bornTracePairing {D : ℕ} (ρ : Operator D) : Operator D →+ ℝ where
  toFun E := (Matrix.trace (E * ρ)).re
  map_zero' := by simp
  map_add' E F := by simp only [Matrix.add_mul, Matrix.trace_add, Complex.add_re]

/-- The trace pairing is continuous in the finite matrix entries. -/
private theorem bornTracePairing_continuous {D : ℕ} (ρ : Operator D) :
    Continuous (bornTracePairing ρ) :=
  Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)

private def bornSignedMeasure {D : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : CountablePOVM D Ω)
    (ρ : Operator D) : SignedMeasure Ω :=
  P.measure.mapRange (bornTracePairing ρ) (bornTracePairing_continuous ρ)

/-- Positive event effects give a nonnegative signed measure. -/
private theorem bornSignedMeasure_nonneg {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM D Ω) (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    0 ≤[Set.univ] bornSignedMeasure P ρ := by
  rw [VectorMeasure.restrict_univ, VectorMeasure.restrict_univ]
  exact VectorMeasure.le_iff.2 (fun s hs => by
    rw [zero_apply]
    exact P.toEvent.born_nonneg ρ hρ s hs)

/-- The actual Born measure of a countably additive POVM on any measurable
outcome space, including uncountable spaces. -/
def measurableBornMeasure {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM D Ω) (ρ : Operator D) (hρ : IsDensityOperator ρ) : Measure Ω :=
  (bornSignedMeasure P ρ).toMeasureOfZeroLE Set.univ MeasurableSet.univ
    (bornSignedMeasure_nonneg P ρ hρ)

/-- The scalar measure assigns the exact Born probability to each measurable
event of the original operator-valued measurement. -/
theorem measurableBornMeasure_apply {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM D Ω) (ρ : Operator D) (hρ : IsDensityOperator ρ)
    (s : Set Ω) (hs : MeasurableSet s) :
    measurableBornMeasure P ρ hρ s = ENNReal.ofReal (P.toEvent.born ρ s) := by
  have hfinite : measurableBornMeasure P ρ hρ s ≠ ⊤ := by
    rw [measurableBornMeasure, SignedMeasure.toMeasureOfZeroLE_apply _ _ _ hs]
    exact ENNReal.coe_ne_top
  rw [← ENNReal.ofReal_toReal hfinite]
  congr 1
  change (measurableBornMeasure P ρ hρ).real s = _
  rw [measurableBornMeasure, SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hs, Set.univ_inter,
    bornSignedMeasure, VectorMeasure.mapRange_apply]
  rfl

/-- The law of the quantum readout is a probability measure. -/
theorem measurableBornMeasure_isProbabilityMeasure {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM D Ω) (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    IsProbabilityMeasure (measurableBornMeasure P ρ hρ) where
  measure_univ := by
    rw [measurableBornMeasure_apply P ρ hρ _ MeasurableSet.univ]
    change ENNReal.ofReal (Matrix.trace (P.measure Set.univ * ρ)).re = 1
    rw [P.total, Matrix.one_mul, hρ.2, Complex.one_re, ENNReal.ofReal_one]

/-- A positive semidefinite domination of input operators transfers to
domination of their full measurable Born laws. -/
theorem measurableBornMeasure_le_smul {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM D Ω) (ρ σ : Operator D)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ((c : ℂ) • σ - ρ).PosSemidef) :
    measurableBornMeasure P ρ hρ ≤ ENNReal.ofReal c • measurableBornMeasure P σ hσ := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.smul_apply, measurableBornMeasure_apply P ρ hρ s hs,
    measurableBornMeasure_apply P σ hσ s hs]
  change ENNReal.ofReal (P.toEvent.born ρ s) ≤ ENNReal.ofReal c * ENNReal.ofReal (P.toEvent.born σ s)
  rw [← ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  have hn := (Complex.nonneg_iff.mp (Matrix.PosSemidef.trace_mul_nonneg (P.positive s hs) hdom)).1
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re] at hn
  change 0 ≤ ((c : ℂ) * Matrix.trace (P.measure s * σ)).re -
    (Matrix.trace (P.measure s * ρ)).re at hn
  simpa only [EventPOVM.born, CountablePOVM.toEvent, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] using hn

/-- A dominated input state has an absolutely continuous output law, so
its likelihood can be expressed relative to the reference output. -/
theorem measurableBornMeasure_absolutelyContinuous {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM D Ω) (ρ σ : Operator D)
    (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ) {c : ℝ} (hc : 0 ≤ c)
    (hdom : ((c : ℂ) • σ - ρ).PosSemidef) :
    measurableBornMeasure P ρ hρ ≪ measurableBornMeasure P σ hσ := by
  intro s hs
  have hle := Measure.le_iff'.1 (measurableBornMeasure_le_smul P ρ σ hρ hσ hc hdom) s
  rw [Measure.smul_apply, hs, smul_zero] at hle
  exact le_antisymm hle bot_le

/-- A history policy whose effect for every measurable event depends
measurably on the history yields an actual Born transition kernel. -/
def measurablePOVMBornKernel {D : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω]
    (policy : Hist → CountablePOVM D Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) : Kernel Hist Ω where
  toFun h := measurableBornMeasure (policy h) ρ hρ
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [measurableBornMeasure_apply _ _ _ _ hs]
    apply ENNReal.measurable_ofReal.comp
    apply Complex.continuous_re.measurable.comp
    change Measurable fun h => ∑ i, ∑ j, (policy h).measure s i j * ρ j i
    exact Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ => (hmeas s hs i j).mul measurable_const

/-- Each conditional readout kernel has the original Born weights on
measurable events. -/
theorem measurablePOVMBornKernel_apply {D : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (policy : Hist → CountablePOVM D Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (h : Hist) (s : Set Ω)
    (hs : MeasurableSet s) :
    measurablePOVMBornKernel policy hmeas ρ hρ h s = ENNReal.ofReal ((policy h).toEvent.born ρ s) :=
  measurableBornMeasure_apply (policy h) ρ hρ s hs

/-- A kernel value is the scalar Born probability measure for that history. -/
theorem measurablePOVMBornKernel_measure {D : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (policy : Hist → CountablePOVM D Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (h : Hist) :
    measurablePOVMBornKernel policy hmeas ρ hρ h = measurableBornMeasure (policy h) ρ hρ := by
  ext s hs
  rw [measurablePOVMBornKernel_apply policy hmeas ρ hρ h s hs, measurableBornMeasure_apply _ _ _ _ hs]

/-- The normalization holds at every history, including histories of
probability zero. -/
instance measurablePOVMBornKernel_isMarkov {D : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (policy : Hist → CountablePOVM D Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    IsMarkovKernel (measurablePOVMBornKernel policy hmeas ρ hρ) where
  isProbabilityMeasure h := measurableBornMeasure_isProbabilityMeasure (policy h) ρ hρ

end
end
end QuantumMachineLearning.Papers.InformationBounds21
