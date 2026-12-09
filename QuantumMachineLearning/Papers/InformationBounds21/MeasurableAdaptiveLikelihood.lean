module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableBornKernel
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!

# Likelihoods on measurable adaptive transcripts

Extend a transcript using the next Born kernel. A one-step likelihood can be
defined on the joint reference law of history and outcome, without any
countability hypothesis on either measurable space.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory ProbabilityTheory
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Foundations.PureStateMath (IsDensityOperator Operator)
open scoped ENNReal ComplexOrder

noncomputable section
public section

/-- Born probabilities are affine in the input state. This two-state form
keeps the two probability measures normalized. -/
theorem measurableBornMeasure_midpoint {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM D Ω) (positive negative ρ₀ : Operator D)
    (hpositive : IsDensityOperator positive) (hnegative : IsDensityOperator negative) (h₀ : IsDensityOperator ρ₀)
    (hpair : positive + negative = ρ₀ + ρ₀) :
    measurableBornMeasure P positive hpositive + measurableBornMeasure P negative hnegative =
      measurableBornMeasure P ρ₀ h₀ + measurableBornMeasure P ρ₀ h₀ := by
  ext s hs
  simp only [Measure.add_apply, measurableBornMeasure_apply _ _ _ _ hs]
  rw [← ENNReal.ofReal_add (P.toEvent.born_nonneg positive hpositive s hs)
    (P.toEvent.born_nonneg negative hnegative s hs),
    ← ENNReal.ofReal_add (P.toEvent.born_nonneg ρ₀ h₀ s hs) (P.toEvent.born_nonneg ρ₀ h₀ s hs)]
  apply congrArg ENNReal.ofReal
  change (Matrix.trace (P.measure s * positive)).re + (Matrix.trace (P.measure s * negative)).re =
    (Matrix.trace (P.measure s * ρ₀)).re + (Matrix.trace (P.measure s * ρ₀)).re
  simp only [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, hpair]

/-- The same midpoint identity holds at every history of a measurable
policy, with the same measurement used for both signs. -/
theorem measurablePOVMBornKernel_midpoint {D : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (policy : Hist → CountablePOVM D Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (positive negative ρ₀ : Operator D)
    (hpositive : IsDensityOperator positive) (hnegative : IsDensityOperator negative)
    (h₀ : IsDensityOperator ρ₀) (hpair : positive + negative = ρ₀ + ρ₀) :
    measurablePOVMBornKernel policy hmeas positive hpositive +
      measurablePOVMBornKernel policy hmeas negative hnegative =
      measurablePOVMBornKernel policy hmeas ρ₀ h₀ + measurablePOVMBornKernel policy hmeas ρ₀ h₀ := by
  apply Kernel.ext
  intro h
  simpa only [add_apply, measurablePOVMBornKernel_measure] using
    measurableBornMeasure_midpoint (policy h) positive negative ρ₀ hpositive hnegative h₀ hpair

/-- Appending a kernel multiplies the prefix likelihood by the likelihood
of the kernel's joint law on the reference prefix. -/
theorem measurable_joint_transcript_rnDeriv {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω]
    (μ ν : Measure Hist) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (κ η : Kernel Hist Ω) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hac : ν ⊗ₘ κ ≪ ν ⊗ₘ η) :
    (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) =ᵐ[ν ⊗ₘ η] fun p =>
      μ.rnDeriv ν p.1 * (ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p := by
  have hweighted := Measure.withDensity_rnDeriv_eq (ν ⊗ₘ κ) (ν ⊗ₘ η) hac
  have hprefix : ∀ᵐ p ∂(ν ⊗ₘ η), (ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p ≠ 0 →
      (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ κ) p = μ.rnDeriv ν p.1 := by
    apply (ae_withDensity_iff (Measure.measurable_rnDeriv _ _)).mp
    rw [hweighted]
    exact rnDeriv_measure_compProd_left μ ν κ
  have hsplit := Measure.rnDeriv_mul_rnDeriv (κ := ν ⊗ₘ η) (hμν.compProd_left κ)
  filter_upwards [hsplit, hprefix] with p hp hpref
  rw [← hp, Pi.mul_apply]
  by_cases hz : (ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p = 0
  · simp only [hz, mul_zero]
  · rw [hpref hz]

/-- Append a readout from a dominated input state. The transcript likelihood
is its prefix likelihood times the likelihood of the new joint law formed
using the reference prefix. -/
theorem measurable_born_transcript_rnDeriv {D : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω]
    (μ ν : Measure Hist) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (policy : Hist → CountablePOVM D Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (ρ σ : Operator D) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    {c : ℝ} (hc : 0 ≤ c) (hdom : ((c : ℂ) • σ - ρ).PosSemidef) :
    let κ := measurablePOVMBornKernel policy hmeas ρ hρ
    let η := measurablePOVMBornKernel policy hmeas σ hσ
    (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) =ᵐ[ν ⊗ₘ η] fun p =>
      μ.rnDeriv ν p.1 * (ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p := by
  dsimp only
  let κ := measurablePOVMBornKernel policy hmeas ρ hρ
  let η := measurablePOVMBornKernel policy hmeas σ hσ
  change (μ ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) =ᵐ[ν ⊗ₘ η] fun p =>
    μ.rnDeriv ν p.1 * (ν ⊗ₘ κ).rnDeriv (ν ⊗ₘ η) p
  have hac : ν ⊗ₘ κ ≪ ν ⊗ₘ η :=
    Measure.AbsolutelyContinuous.compProd_right (Filter.Eventually.of_forall fun h => by
      change measurablePOVMBornKernel policy hmeas ρ hρ h ≪ measurablePOVMBornKernel policy hmeas σ hσ h
      rw [measurablePOVMBornKernel_measure, measurablePOVMBornKernel_measure]
      exact measurableBornMeasure_absolutelyContinuous (policy h) ρ σ hρ hσ hc hdom)
  exact measurable_joint_transcript_rnDeriv μ ν hμν κ η hac

/-- The two signs of a Pauli alternative have opposite deviations from the
reference likelihood on the joint history/outcome law. -/
theorem midpoint_joint_likelihood_sum {Hist Ω : Type} [MeasurableSpace Hist] [MeasurableSpace Ω]
    (ν : Measure Hist) [IsFiniteMeasure ν] (positive negative η : Kernel Hist Ω)
    [IsMarkovKernel positive] [IsMarkovKernel negative] [IsMarkovKernel η]
    (hpair : positive + negative = η + η) :
    ∀ᵐ p ∂(ν ⊗ₘ η),
      (ν ⊗ₘ positive).rnDeriv (ν ⊗ₘ η) p + (ν ⊗ₘ negative).rnDeriv (ν ⊗ₘ η) p = 2 := by
  let m := ν ⊗ₘ η
  let p := ν ⊗ₘ positive
  let q := ν ⊗ₘ negative
  have hsum : p + q = m + m := by
    change ν ⊗ₘ positive + ν ⊗ₘ negative = ν ⊗ₘ η + ν ⊗ₘ η
    rw [← Measure.compProd_add_right, ← Measure.compProd_add_right, hpair]
  have h := (Measure.rnDeriv_add' p q m).symm
  rw [hsum] at h
  filter_upwards [h, Measure.rnDeriv_add' m m m, Measure.rnDeriv_self m] with x hx hadd hone
  simpa only [Pi.add_apply, hone, one_add_one_eq_two] using hx.trans hadd

end
end
end QuantumMachineLearning.Papers.InformationBounds21
