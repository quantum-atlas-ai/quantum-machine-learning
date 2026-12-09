module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableTranscriptPrefix
public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableMaskedDecision
public import QuantumMachineLearning.Papers.InformationBounds21.MeasurablePauliEventSupport
import Mathlib.Tactic.Linarith

/-!

# The measurable adaptive Pauli hard experiment

Each input state is fixed for an entire run. The hidden-sign alternative
therefore mixes the two terminal laws. Local comparisons use the same
reference prefix for both signed kernels.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory ProbabilityTheory
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open QuantumMachineLearning.Papers.LearningExperiments21
open scoped BigOperators ComplexOrder ENNReal

noncomputable section
@[expose] public section

/-- A single-copy measurement policy measurable in its recorded history. -/
structure MeasurablePauliPolicy (n : ℕ) (Ω : Type) [MeasurableSpace Ω] where
  povm : ∀ t, Transcript Ω t → CountablePOVM (2 ^ n) Ω
  measurable_effect : ∀ t s, MeasurableSet s → ∀ i j,
    Measurable (fun h => (povm t h).measure s i j)

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The actual transcript process on copies of the maximally mixed state. -/
def MeasurablePauliPolicy.reference (P : MeasurablePauliPolicy n Ω) : AdaptiveProcess Ω where
  kernel t := measurablePauliReferenceKernel (P.povm t) (P.measurable_effect t)
  isMarkov t := measurablePauliReferenceKernel_isMarkov (P.povm t) (P.measurable_effect t)

/-- The process on copies of a fixed signed Pauli alternative. -/
def MeasurablePauliPolicy.signed (P : MeasurablePauliPolicy n Ω) (j : NonidentityPauli n)
    (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) : AdaptiveProcess Ω where
  kernel t := measurablePauliSignedKernel (P.povm t) (P.measurable_effect t) j a ha
  isMarkov t := measurablePauliSignedKernel_isMarkov (P.povm t) (P.measurable_effect t) j a ha

/-- The positive sign of the Pauli hard family has amplitude nine tenths. -/
abbrev MeasurablePauliPolicy.positive (P : MeasurablePauliPolicy n Ω)
    (j : NonidentityPauli n) : AdaptiveProcess Ω :=
  P.signed j (9 / 10) (by constructor <;> norm_num)

/-- The other sign has the same magnitude throughout the run. -/
abbrev MeasurablePauliPolicy.negative (P : MeasurablePauliPolicy n Ω)
    (j : NonidentityPauli n) : AdaptiveProcess Ω :=
  P.signed j (-(9 / 10)) (by constructor <;> norm_num)

/-- The alternative samples a sign once and keeps it for all copies. -/
def MeasurablePauliPolicy.hidden (P : MeasurablePauliPolicy n Ω) (j : NonidentityPauli n)
    (t : ℕ) : Measure (Transcript Ω t) :=
  measurableHiddenSignLaw ((P.positive j).law t) ((P.negative j).law t)

/-- Both signed experiments are dominated at each history by the null experiment. -/
theorem MeasurablePauliPolicy.signed_kernel_absolutelyContinuous
    (P : MeasurablePauliPolicy n Ω) (j : NonidentityPauli n) (a : ℝ)
    (ha : a ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) (h : Transcript Ω t) :
    (P.signed j a ha).kernel t h ≪ P.reference.kernel t h := by
  have hneg : -a ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hmid : (P.signed j a ha).kernel t + (P.signed j (-a) hneg).kernel t =
      P.reference.kernel t + P.reference.kernel t :=
    measurablePauliSignedKernel_midpoint (P.povm t) (P.measurable_effect t) j a ha hneg
  have hsum := congrArg (fun (K : Kernel (Transcript Ω t) Ω) => K h) hmid
  simp only [add_apply] at hsum
  have hdom : (P.signed j a ha).kernel t h + (P.signed j (-a) hneg).kernel t h ≪
      P.reference.kernel t h := by
    rw [hsum]
    exact Measure.AbsolutelyContinuous.add_left .rfl .rfl
  exact (Measure.AbsolutelyContinuous.add_left_iff.mp hdom).1

/-- The next signed likelihoods add to two under the reference law. -/
theorem MeasurablePauliPolicy.stepLikelihood_sum (P : MeasurablePauliPolicy n Ω)
    (j : NonidentityPauli n) (t : ℕ) :
    ∀ᵐ p ∂P.reference.law (t + 1),
      (P.positive j).stepLikelihood P.reference t p +
      (P.negative j).stepLikelihood P.reference t p = 2 := by
  let _ := adaptiveProcess_law_isProbabilityMeasure P.reference t
  exact midpoint_joint_likelihood_sum (P.reference.law t)
    ((P.positive j).kernel t) ((P.negative j).kernel t) (P.reference.kernel t)
    (measurablePauliSignedKernel_midpoint (P.povm t) (P.measurable_effect t) j (9 / 10)
      (by constructor <;> norm_num) (by constructor <;> norm_num))

/-- At one step, the positive likelihood minus one gives a genuine tilt,
and the negative likelihood has the opposite tilt. -/
theorem MeasurablePauliPolicy.stepLikelihood_real (P : MeasurablePauliPolicy n Ω)
    (j : NonidentityPauli n) (t : ℕ) :
    ∀ᵐ p ∂P.reference.law (t + 1),
      let u := ((P.positive j).stepLikelihood P.reference t p).toReal - 1
      u ∈ Set.Icc (-1 : ℝ) 1 ∧ ((P.negative j).stepLikelihood P.reference t p).toReal = 1 - u := by
  let _ := adaptiveProcess_law_isProbabilityMeasure P.reference t
  let ν := P.reference.law t
  let ρ := P.reference.law (t + 1)
  have hp := Measure.rnDeriv_ne_top (ν ⊗ₘ (P.positive j).kernel t) ρ
  have hm := Measure.rnDeriv_ne_top (ν ⊗ₘ (P.negative j).kernel t) ρ
  filter_upwards [P.stepLikelihood_sum j t, hp, hm] with p hsum hp hm
  change (P.positive j).stepLikelihood P.reference t p ≠ ∞ at hp
  change (P.negative j).stepLikelihood P.reference t p ≠ ∞ at hm
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hp hm, ENNReal.toReal_ofNat] at hreal
  have hpn : 0 ≤ ((P.positive j).stepLikelihood P.reference t p).toReal := ENNReal.toReal_nonneg
  have hmn : 0 ≤ ((P.negative j).stepLikelihood P.reference t p).toReal := ENNReal.toReal_nonneg
  dsimp only
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

end
end
end QuantumMachineLearning.Papers.InformationBounds21
