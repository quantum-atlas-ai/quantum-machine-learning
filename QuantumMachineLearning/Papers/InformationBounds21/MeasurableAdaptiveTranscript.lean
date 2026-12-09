module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableAdaptiveLikelihood

/-!

# Finite-depth measurable adaptive transcripts

This file packages finite-depth adaptive transcripts over an arbitrary
measurable outcome space. The history is the concrete recursive product
`Unit`, `Unit × Ω`, `(Unit × Ω) × Ω`, and so on. A process supplies one
history-dependent Markov kernel at every depth. Its actual law is obtained by
composing those kernels from the initial Dirac law.

The likelihood recurrence is stated for two such processes. It only assumes
absolute continuity of the alternative conditional law at each history under
the reference prefix law. A Born specialization obtains that hypothesis from
positive-semidefinite domination of the two input states. No countability
assumption is imposed on the outcome space or on the history.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory ProbabilityTheory
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Foundations.PureStateMath (IsDensityOperator Operator)
open scoped ENNReal ComplexOrder

noncomputable section
@[expose] public section

/-- A transcript of depth `t` records the outcomes in chronological order. -/
def Transcript (Ω : Type) : ℕ → Type
  | 0 => Unit
  | t + 1 => Transcript Ω t × Ω

/-- Transcript histories carry the product measurable structure. -/
instance transcriptMeasurableSpace (Ω : Type) [MeasurableSpace Ω] :
    ∀ t, MeasurableSpace (Transcript Ω t)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | t + 1 => @Prod.instMeasurableSpace (Transcript Ω t) Ω
      (transcriptMeasurableSpace Ω t) inferInstance

/-- A finite-depth adaptive Markov process consists of one measurable
probability kernel from each history to the next outcome. -/
structure AdaptiveProcess (Ω : Type) [MeasurableSpace Ω] where
  kernel : ∀ t, Kernel (Transcript Ω t) Ω
  isMarkov : ∀ t, IsMarkovKernel (kernel t)

/-- Every process kernel is a Markov kernel, including at histories that
have reference probability zero. -/
instance adaptiveProcess_isMarkov {Ω : Type} [MeasurableSpace Ω]
    (P : AdaptiveProcess Ω) (t : ℕ) : IsMarkovKernel (P.kernel t) :=
  P.isMarkov t

/-- The actual finite-depth law starts at the unique empty transcript and
appends one outcome according to the process kernel at each depth. -/
def AdaptiveProcess.law {Ω : Type} [MeasurableSpace Ω]
    (P : AdaptiveProcess Ω) : ∀ t, Measure (Transcript Ω t)
  | 0 => Measure.dirac ()
  | t + 1 => P.law t ⊗ₘ P.kernel t

/-- Every actual law produced by an adaptive Markov process is normalized. -/
theorem adaptiveProcess_law_isProbabilityMeasure {Ω : Type} [MeasurableSpace Ω]
    (P : AdaptiveProcess Ω) : ∀ t, IsProbabilityMeasure (P.law t)
  | 0 => by
      change IsProbabilityMeasure (Measure.dirac ())
      infer_instance
  | t + 1 => by
      let _ : IsProbabilityMeasure (P.law t) := adaptiveProcess_law_isProbabilityMeasure P t
      change IsProbabilityMeasure (P.law t ⊗ₘ P.kernel t)
      infer_instance

/-- Pointwise conditional absolute continuity transfers from prefixes to the
actual finite-depth laws. -/
theorem adaptiveProcess_law_absolutelyContinuous {Ω : Type} [MeasurableSpace Ω]
    (alternative reference : AdaptiveProcess Ω)
    (hkernel : ∀ t, ∀ᵐ h ∂reference.law t,
      alternative.kernel t h ≪ reference.kernel t h) :
    ∀ t, alternative.law t ≪ reference.law t
  | 0 => by
      change Measure.dirac () ≪ Measure.dirac ()
      exact Measure.AbsolutelyContinuous.rfl
  | t + 1 => by
      have hprefix : alternative.law t ≪ reference.law t :=
        adaptiveProcess_law_absolutelyContinuous alternative reference hkernel t
      let _ : IsProbabilityMeasure (alternative.law t) :=
        adaptiveProcess_law_isProbabilityMeasure alternative t
      let _ : IsProbabilityMeasure (reference.law t) :=
        adaptiveProcess_law_isProbabilityMeasure reference t
      have hright : alternative.law t ⊗ₘ alternative.kernel t ≪
          alternative.law t ⊗ₘ reference.kernel t :=
        Measure.AbsolutelyContinuous.compProd_right (hprefix.ae_le (hkernel t))
      exact hright.trans (hprefix.compProd_left (reference.kernel t))

/-- At the next depth, the transcript likelihood is the prefix likelihood
times the likelihood of the next joint law formed from the reference prefix.
This is the general measurable analogue of the Born one-step recurrence. -/
theorem adaptiveProcess_law_rnDeriv_succ {Ω : Type} [MeasurableSpace Ω]
    (alternative reference : AdaptiveProcess Ω)
    (hkernel : ∀ t, ∀ᵐ h ∂reference.law t,
      alternative.kernel t h ≪ reference.kernel t h) (t : ℕ) :
    (alternative.law (t + 1)).rnDeriv (reference.law (t + 1)) =ᵐ[reference.law (t + 1)]
      fun p => (alternative.law t).rnDeriv (reference.law t) p.1 *
        (reference.law t ⊗ₘ alternative.kernel t).rnDeriv
          (reference.law t ⊗ₘ reference.kernel t) p := by
  let μ := alternative.law t
  let ν := reference.law t
  let κ := alternative.kernel t
  let η := reference.kernel t
  let _ : IsProbabilityMeasure μ := adaptiveProcess_law_isProbabilityMeasure alternative t
  let _ : IsProbabilityMeasure ν := adaptiveProcess_law_isProbabilityMeasure reference t
  have hμν : μ ≪ ν :=
    adaptiveProcess_law_absolutelyContinuous alternative reference hkernel t
  have hac : ν ⊗ₘ κ ≪ ν ⊗ₘ η :=
    Measure.AbsolutelyContinuous.compProd_right (hkernel t)
  exact measurable_joint_transcript_rnDeriv μ ν hμν κ η hac

/-- The actual cumulative likelihood takes the product of the joint
one-step likelihoods along one transcript. The empty product is one. -/
def AdaptiveProcess.likelihoodProduct {Ω : Type} [MeasurableSpace Ω]
    (alternative reference : AdaptiveProcess Ω) : ∀ t, Transcript Ω t → ℝ≥0∞
  | 0 => fun _ => 1
  | t + 1 => fun p =>
      alternative.likelihoodProduct reference t p.1 *
        (reference.law t ⊗ₘ alternative.kernel t).rnDeriv
          (reference.law t ⊗ₘ reference.kernel t) p

/-- The product can be read measurably from the terminal transcript. -/
theorem adaptiveProcess_likelihoodProduct_measurable {Ω : Type} [MeasurableSpace Ω]
    (alternative reference : AdaptiveProcess Ω) :
    ∀ t, Measurable (alternative.likelihoodProduct reference t)
  | 0 => measurable_const
  | t + 1 =>
      ((adaptiveProcess_likelihoodProduct_measurable alternative reference t).comp measurable_fst).mul
        (Measure.measurable_rnDeriv _ _)

/-- The terminal likelihood is precisely the cumulative product, up to
one reference-null set at the given finite depth. -/
theorem adaptiveProcess_law_rnDeriv_product {Ω : Type} [MeasurableSpace Ω]
    (alternative reference : AdaptiveProcess Ω)
    (hkernel : ∀ t, ∀ᵐ h ∂reference.law t,
      alternative.kernel t h ≪ reference.kernel t h) :
    ∀ t, (alternative.law t).rnDeriv (reference.law t) =ᵐ[reference.law t]
      alternative.likelihoodProduct reference t
  | 0 => by
      let _ : IsProbabilityMeasure (reference.law 0) := adaptiveProcess_law_isProbabilityMeasure reference 0
      exact Measure.rnDeriv_self (reference.law 0)
  | t + 1 => by
      let _ : IsProbabilityMeasure (reference.law t) := adaptiveProcess_law_isProbabilityMeasure reference t
      have hprefix := Measure.ae_eq_compProd_of_ae_eq_fst (reference.kernel t)
        (Measure.measurable_rnDeriv _ _)
        (adaptiveProcess_likelihoodProduct_measurable alternative reference t)
        (adaptiveProcess_law_rnDeriv_product alternative reference hkernel t)
      refine (adaptiveProcess_law_rnDeriv_succ alternative reference hkernel t).trans ?_
      filter_upwards [hprefix] with p hp
      simp only [AdaptiveProcess.likelihoodProduct]
      exact congrArg (· * _) hp

/-- A Born adaptive process uses a history-dependent measurable POVM and a
density operator at every depth, with a positive-semidefinite domination of
each alternative input by the corresponding reference input. -/
structure BornAdaptiveProcess (D : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  policy : ∀ t, Transcript Ω t → CountablePOVM D Ω
  measurable_policy : ∀ t s, MeasurableSet s → ∀ i j,
    Measurable (fun h => (policy t h).measure s i j)
  alternative : ℕ → Operator D
  reference : ℕ → Operator D
  alternative_isDensity : ∀ t, IsDensityOperator (alternative t)
  reference_isDensity : ∀ t, IsDensityOperator (reference t)
  bound : ℕ → ℝ
  bound_nonneg : ∀ t, 0 ≤ bound t
  domination : ∀ t, (((bound t : ℂ) • reference t) - alternative t).PosSemidef

/-- The measurable Born kernels associated with a Born adaptive process. -/
def BornAdaptiveProcess.toAdaptiveProcess {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : BornAdaptiveProcess D Ω) : AdaptiveProcess Ω where
  kernel t := measurablePOVMBornKernel (P.policy t) (P.measurable_policy t)
    (P.alternative t) (P.alternative_isDensity t)
  isMarkov t := measurablePOVMBornKernel_isMarkov (P.policy t) (P.measurable_policy t)
    (P.alternative t) (P.alternative_isDensity t)

/-- The reference Born kernels form the reference adaptive process. -/
def BornAdaptiveProcess.referenceProcess {D : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : BornAdaptiveProcess D Ω) : AdaptiveProcess Ω where
  kernel t := measurablePOVMBornKernel (P.policy t) (P.measurable_policy t)
    (P.reference t) (P.reference_isDensity t)
  isMarkov t := measurablePOVMBornKernel_isMarkov (P.policy t) (P.measurable_policy t)
    (P.reference t) (P.reference_isDensity t)

/-- Positive-semidefinite input domination gives conditional domination of
the Born kernels at every transcript history. -/
theorem BornAdaptiveProcess.kernel_absolutelyContinuous {D : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (P : BornAdaptiveProcess D Ω) :
    ∀ t, ∀ᵐ h ∂P.referenceProcess.law t,
      P.toAdaptiveProcess.kernel t h ≪ P.referenceProcess.kernel t h := by
  intro t
  refine Filter.Eventually.of_forall fun h => ?_
  change measurablePOVMBornKernel (P.policy t) (P.measurable_policy t)
      (P.alternative t) (P.alternative_isDensity t) h ≪
    measurablePOVMBornKernel (P.policy t) (P.measurable_policy t)
      (P.reference t) (P.reference_isDensity t) h
  rw [measurablePOVMBornKernel_measure, measurablePOVMBornKernel_measure]
  exact measurableBornMeasure_absolutelyContinuous (P.policy t h)
    (P.alternative t) (P.reference t) (P.alternative_isDensity t) (P.reference_isDensity t)
    (P.bound_nonneg t) (P.domination t)

/-- The actual Born transcript laws are normalized at every finite depth. -/
theorem BornAdaptiveProcess.law_isProbabilityMeasure {D : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (P : BornAdaptiveProcess D Ω) :
    ∀ t, IsProbabilityMeasure (P.toAdaptiveProcess.law t) :=
  adaptiveProcess_law_isProbabilityMeasure P.toAdaptiveProcess

/-- Born input domination gives the finite-depth transcript likelihood
recurrence, with the new outcome and extended history in the same pair. -/
theorem BornAdaptiveProcess.law_rnDeriv_succ {D : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (P : BornAdaptiveProcess D Ω) (t : ℕ) :
    (P.toAdaptiveProcess.law (t + 1)).rnDeriv (P.referenceProcess.law (t + 1)) =ᵐ[
        P.referenceProcess.law (t + 1)]
      fun p => (P.toAdaptiveProcess.law t).rnDeriv (P.referenceProcess.law t) p.1 *
        (P.referenceProcess.law t ⊗ₘ P.toAdaptiveProcess.kernel t).rnDeriv
          (P.referenceProcess.law t ⊗ₘ P.referenceProcess.kernel t) p := by
  simpa only [AdaptiveProcess.law] using
    adaptiveProcess_law_rnDeriv_succ P.toAdaptiveProcess P.referenceProcess
      P.kernel_absolutelyContinuous t

/-- The joint likelihood factors multiply along the original adaptive Born
transcript at any finite depth. -/
theorem BornAdaptiveProcess.law_rnDeriv_product {D : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (P : BornAdaptiveProcess D Ω) (t : ℕ) :
    (P.toAdaptiveProcess.law t).rnDeriv (P.referenceProcess.law t) =ᵐ[P.referenceProcess.law t]
      P.toAdaptiveProcess.likelihoodProduct P.referenceProcess t :=
  adaptiveProcess_law_rnDeriv_product P.toAdaptiveProcess P.referenceProcess
    P.kernel_absolutelyContinuous t

end
end
end QuantumMachineLearning.Papers.InformationBounds21
