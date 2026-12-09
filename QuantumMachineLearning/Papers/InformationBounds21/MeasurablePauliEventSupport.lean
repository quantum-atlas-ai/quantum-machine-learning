module

public import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalPauliLearning
public import QuantumMachineLearning.Papers.InformationBounds21.CountablePauliDecision
public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableBornKernel
public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableAdaptiveLikelihood
public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableTiltMoment
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Module

/-!

# Support inequality for measurable Pauli events

The conventional Pauli tilt bound extends from finite readout outcomes to an
individual measurable event of an arbitrary countably additive POVM.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open MeasureTheory ProbabilityTheory
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Foundations.PureStateMath (Reg bitVecEquiv)
open QuantumMachineLearning.Papers.LearningExperiments21
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-- The scalar support inequality for a positive Pauli-register effect. -/
private theorem pauliRegisterEffectSupport_le {n : ℕ}
    (A : Matrix (Reg n) (Reg n) ℂ) (hA : A.PosSemidef) (a : NonidentityPauli n → ℝ) :
    ∑ j, a j * ((Matrix.trace (A * pauliAlternativeState j (9 / 10))).re -
        (Matrix.trace (A * pauliNullState n)).re) ≤
      (9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1) * Real.sqrt (∑ j, a j ^ 2) *
        (Matrix.trace (A * pauliNullState n)).re := by
  classical
  have hdiff (j : NonidentityPauli n) :
      a j * ((Matrix.trace (A * pauliAlternativeState j (9 / 10))).re -
          (Matrix.trace (A * pauliNullState n)).re) =
        (Matrix.trace (A * pauliNullState n)).re *
          (a j * pauliTilt j (9 / 10) A) := by
    rw [pauli_alternative_born_factor j (9 / 10) A hA]
    ring
  have hsum :
      ∑ j, a j * ((Matrix.trace (A * pauliAlternativeState j (9 / 10))).re -
          (Matrix.trace (A * pauliNullState n)).re) =
        (Matrix.trace (A * pauliNullState n)).re *
          ∑ j, a j * pauliTilt j (9 / 10) A := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hdiff j
  have hcauchy :
      ∑ j, a j * pauliTilt j (9 / 10) A ≤
        Real.sqrt (∑ j, a j ^ 2) *
          Real.sqrt (∑ j, (pauliTilt j (9 / 10) A) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a
      (fun j => pauliTilt j (9 / 10) A)
  have hp0 : 0 ≤ (Matrix.trace (A * pauliNullState n)).re :=
    trace_mul_nonneg hA pauliNullState_pos
  have htilt_sqrt :
      Real.sqrt (∑ j, (pauliTilt j (9 / 10) A) ^ 2) ≤
        (9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1) := by
    calc
      Real.sqrt (∑ j, (pauliTilt j (9 / 10) A) ^ 2) ≤
          Real.sqrt ((9 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1)) :=
        Real.sqrt_le_sqrt (pauli_tilt_moment_le (9 / 10) A hA)
      _ = (9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1) := by
        rw [Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity : 0 ≤ (9 / 10 : ℝ))]
  calc
    ∑ j, a j * ((Matrix.trace (A * pauliAlternativeState j (9 / 10))).re -
        (Matrix.trace (A * pauliNullState n)).re) =
        (Matrix.trace (A * pauliNullState n)).re *
          ∑ j, a j * pauliTilt j (9 / 10) A := hsum
    _ ≤ (Matrix.trace (A * pauliNullState n)).re *
        (Real.sqrt (∑ j, a j ^ 2) *
          Real.sqrt (∑ j, (pauliTilt j (9 / 10) A) ^ 2)) :=
      mul_le_mul_of_nonneg_left hcauchy hp0
    _ ≤ (Matrix.trace (A * pauliNullState n)).re *
        (Real.sqrt (∑ j, a j ^ 2) *
          ((9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htilt_sqrt (Real.sqrt_nonneg _)) hp0
    _ = (9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1) *
        Real.sqrt (∑ j, a j ^ 2) *
        (Matrix.trace (A * pauliNullState n)).re := by ring

/-- A measurable event Born weight equals the Boolean-register trace pairing. -/
private theorem countablePauliEvent_born_eq_register_trace {n : ℕ} {Ω : Type}
    [MeasurableSpace Ω] (P : CountablePOVM (2 ^ n) Ω) (s : Set Ω)
    (σ : Matrix (Reg n) (Reg n) ℂ) :
    P.toEvent.born (countablePauliNumberedState σ) s =
      (Matrix.trace ((P.measure s).submatrix (bitVecEquiv n) (bitVecEquiv n) * σ)).re := by
  change (Matrix.trace (P.measure s * countablePauliNumberedState σ)).re =
    (Matrix.trace ((P.measure s).submatrix (bitVecEquiv n) (bitVecEquiv n) * σ)).re
  conv_rhs =>
    rw [← countablePauliNumberedState_restore σ]
  rw [Matrix.submatrix_mul_equiv, countablePauli_trace_bitVec]

/-- The scalar support inequality for one measurable event of a countable POVM. -/
theorem measurable_pauli_event_support_le {n : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : CountablePOVM (2 ^ n) Ω) (s : Set Ω) (hs : MeasurableSet s)
    (a : NonidentityPauli n → ℝ) :
    ∑ j, a j * (P.toEvent.born
        (countablePauliNumberedState (pauliAlternativeState j (9 / 10))) s -
      P.toEvent.born (countablePauliNumberedState (pauliNullState n)) s) ≤
      (9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1) * Real.sqrt (∑ j, a j ^ 2) *
        P.toEvent.born (countablePauliNumberedState (pauliNullState n)) s := by
  have hApos :
      ((P.measure s).submatrix (bitVecEquiv n) (bitVecEquiv n)).PosSemidef :=
    (P.positive s hs).submatrix (bitVecEquiv n)
  have hleft :
      ∑ j, a j * (P.toEvent.born
          (countablePauliNumberedState (pauliAlternativeState j (9 / 10))) s -
        P.toEvent.born (countablePauliNumberedState (pauliNullState n)) s) =
      ∑ j, a j * ((Matrix.trace
          ((P.measure s).submatrix (bitVecEquiv n) (bitVecEquiv n) *
            pauliAlternativeState j (9 / 10))).re -
        (Matrix.trace
          ((P.measure s).submatrix (bitVecEquiv n) (bitVecEquiv n) *
            pauliNullState n)).re) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [countablePauliEvent_born_eq_register_trace P s
      (pauliAlternativeState j (9 / 10)),
      countablePauliEvent_born_eq_register_trace P s (pauliNullState n)]
  have hright :
      P.toEvent.born (countablePauliNumberedState (pauliNullState n)) s =
        (Matrix.trace
          ((P.measure s).submatrix (bitVecEquiv n) (bitVecEquiv n) *
            pauliNullState n)).re :=
    countablePauliEvent_born_eq_register_trace P s (pauliNullState n)
  rw [hleft, hright]
  exact pauliRegisterEffectSupport_le _ hApos a

/-- The Born kernel of the completely mixed state for a measurable policy. -/
def measurablePauliReferenceKernel {n : ℕ} {Hist Ω : Type} [MeasurableSpace Hist] [MeasurableSpace Ω]
    (policy : Hist → CountablePOVM (2 ^ n) Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j)) :
    Kernel Hist Ω :=
  measurablePOVMBornKernel policy hmeas (countablePauliNumberedState (pauliNullState n))
    (countablePauliNumberedState_density _ pauliNullState_pos pauliNullState_trace)

/-- The Born kernel of the signed Pauli perturbation for the same policy. -/
def measurablePauliSignedKernel {n : ℕ} {Hist Ω : Type} [MeasurableSpace Hist] [MeasurableSpace Ω]
    (policy : Hist → CountablePOVM (2 ^ n) Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (j : NonidentityPauli n) (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) : Kernel Hist Ω :=
  measurablePOVMBornKernel policy hmeas (countablePauliNumberedState (pauliAlternativeState j a))
    (countablePauliNumberedState_density _ (pauliAlternativeState_pos j a ha)
      (pauliAlternativeState_trace j a))

instance measurablePauliReferenceKernel_isMarkov {n : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (policy : Hist → CountablePOVM (2 ^ n) Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j)) :
    IsMarkovKernel (measurablePauliReferenceKernel policy hmeas) := by
  unfold measurablePauliReferenceKernel
  infer_instance

instance measurablePauliSignedKernel_isMarkov {n : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (policy : Hist → CountablePOVM (2 ^ n) Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (j : NonidentityPauli n) (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    IsMarkovKernel (measurablePauliSignedKernel policy hmeas j a ha) := by
  unfold measurablePauliSignedKernel
  infer_instance

private theorem measurable_joint_section_integrable {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (ν : Measure Hist) [IsFiniteMeasure ν]
    (κ : Kernel Hist Ω) [IsMarkovKernel κ] {s : Set (Hist × Ω)} (hs : MeasurableSet s) :
    Integrable (fun h => (κ h).real (Prod.mk h ⁻¹' s)) ν := by
  refine Integrable.mono' (integrable_const κ.bound.toReal)
    ((Kernel.measurable_kernel_prodMk_left hs).ennreal_toReal.aestronglyMeasurable)
    (ae_of_all ν fun h => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_mono (Kernel.bound_ne_top _) (Kernel.measure_le_bound _ _ _)

private theorem measurable_joint_section_integral {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (ν : Measure Hist) [IsFiniteMeasure ν]
    (κ : Kernel Hist Ω) [IsMarkovKernel κ] {s : Set (Hist × Ω)} (hs : MeasurableSet s) :
    (∫ h, (κ h).real (Prod.mk h ⁻¹' s) ∂ν) = (ν ⊗ₘ κ).real s := by
  rw [measureReal_def, Measure.compProd_apply hs]
  exact integral_toReal (Kernel.measurable_kernel_prodMk_left hs).aemeasurable
    (ae_of_all ν fun h => measure_lt_top (κ h) _)

/-- A measurable Pauli event on the joint history/outcome record satisfies
the same support bound, using a common reference prefix for every label. -/
theorem measurable_pauli_joint_event_support_le {n : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (ν : Measure Hist) [IsFiniteMeasure ν]
    (policy : Hist → CountablePOVM (2 ^ n) Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (s : Set (Hist × Ω)) (hs : MeasurableSet s) (a : NonidentityPauli n → ℝ) :
    let reference := measurablePauliReferenceKernel policy hmeas
    let positive j := measurablePauliSignedKernel policy hmeas j (9 / 10) (by constructor <;> norm_num)
    ∑ j, a j * ((ν ⊗ₘ positive j).real s - (ν ⊗ₘ reference).real s) ≤
      (9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1) * Real.sqrt (∑ j, a j ^ 2) * (ν ⊗ₘ reference).real s := by
  let reference := measurablePauliReferenceKernel policy hmeas
  let positive (j : NonidentityPauli n) :=
    measurablePauliSignedKernel policy hmeas j (9 / 10) (by constructor <;> norm_num)
  let _ (j : NonidentityPauli n) : IsMarkovKernel (positive j) :=
    measurablePauliSignedKernel_isMarkov policy hmeas j (9 / 10) (by constructor <;> norm_num)
  let C := (9 / 10) * Real.sqrt ((2 : ℝ) ^ n - 1) * Real.sqrt (∑ j, a j ^ 2)
  let refMass (h : Hist) := (reference h).real (Prod.mk h ⁻¹' s)
  let posMass (j : NonidentityPauli n) (h : Hist) := (positive j h).real (Prod.mk h ⁻¹' s)
  change (∑ j, a j * ((ν ⊗ₘ positive j).real s - (ν ⊗ₘ reference).real s)) ≤
    C * (ν ⊗ₘ reference).real s
  have hRefInt : Integrable refMass ν := measurable_joint_section_integrable ν reference hs
  have hPosInt (j : NonidentityPauli n) : Integrable (posMass j) ν :=
    measurable_joint_section_integrable ν (positive j) hs
  have hterms (j : NonidentityPauli n) :
      Integrable (fun h => a j * (posMass j h - refMass h)) ν :=
    ((hPosInt j).sub hRefInt).const_mul (a j)
  have hsupport (h : Hist) : (∑ j, a j * (posMass j h - refMass h)) ≤ C * refMass h := by
    let t := Prod.mk h ⁻¹' s
    have ht : MeasurableSet t := measurable_prodMk_left hs
    have hRef : refMass h = (policy h).toEvent.born (countablePauliNumberedState (pauliNullState n)) t := by
      dsimp only [refMass, reference, t, measurablePauliReferenceKernel, measureReal_def]
      rw [measurablePOVMBornKernel_apply _ _ _ _ _ _ ht, ENNReal.toReal_ofReal]
      exact (policy h).toEvent.born_nonneg _
        (countablePauliNumberedState_density _ pauliNullState_pos pauliNullState_trace) _ ht
    have hPos (j : NonidentityPauli n) : posMass j h =
        (policy h).toEvent.born (countablePauliNumberedState (pauliAlternativeState j (9 / 10))) t := by
      dsimp only [posMass, positive, t, measurablePauliSignedKernel, measureReal_def]
      rw [measurablePOVMBornKernel_apply _ _ _ _ _ _ ht, ENNReal.toReal_ofReal]
      exact (policy h).toEvent.born_nonneg _
        (countablePauliNumberedState_density _
          (pauliAlternativeState_pos j _ (by constructor <;> norm_num))
          (pauliAlternativeState_trace j _)) _ ht
    simpa only [hRef, hPos, C] using measurable_pauli_event_support_le (policy h) t ht a
  calc
    _ = ∫ h, ∑ j, a j * (posMass j h - refMass h) ∂ν := by
      rw [integral_finsetSum _ fun j _ => hterms j]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul, integral_sub (hPosInt j) hRefInt]
      exact congrArg (fun t : ℝ => a j * t) (congrArg₂ (· - ·)
        (measurable_joint_section_integral ν (positive j) hs).symm
        (measurable_joint_section_integral ν reference hs).symm)
    _ ≤ ∫ h, C * refMass h ∂ν :=
      integral_mono_ae (integrable_finsetSum _ fun j _ => hterms j) (hRefInt.const_mul C)
        (ae_of_all ν hsupport)
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (C * ·) (measurable_joint_section_integral ν reference hs)

/-- The two signed kernels have twice the reference as their sum, with the
same actual POVM used at each history. -/
theorem measurablePauliSignedKernel_midpoint {n : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (policy : Hist → CountablePOVM (2 ^ n) Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j))
    (j : NonidentityPauli n) (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1)
    (hneg : -a ∈ Set.Icc (-1 : ℝ) 1) :
    measurablePauliSignedKernel policy hmeas j a ha + measurablePauliSignedKernel policy hmeas j (-a) hneg =
      measurablePauliReferenceKernel policy hmeas + measurablePauliReferenceKernel policy hmeas := by
  unfold measurablePauliSignedKernel measurablePauliReferenceKernel
  apply measurablePOVMBornKernel_midpoint
  have hmid : pauliAlternativeState j a + pauliAlternativeState j (-a) =
      pauliNullState n + pauliNullState n := by
    simp only [pauliAlternativeState, pauliNullState, Complex.ofReal_neg]
    rw [← smul_add, ← smul_add]
    congr 1
    module
  ext i k
  simpa only [countablePauliNumberedState, Matrix.submatrix_apply, Matrix.add_apply] using
    congrArg (fun (A : Matrix (Reg n) (Reg n) ℂ) =>
      A ((bitVecEquiv n).symm i) ((bitVecEquiv n).symm k)) hmid

/-- The joint positive likelihood deviations have the Pauli second-moment
bound for arbitrary measurable histories and outcomes. -/
theorem measurable_pauli_joint_tilt_moment_le {n : ℕ} {Hist Ω : Type}
    [MeasurableSpace Hist] [MeasurableSpace Ω] (ν : Measure Hist) [IsFiniteMeasure ν]
    (policy : Hist → CountablePOVM (2 ^ n) Ω)
    (hmeas : ∀ s, MeasurableSet s → ∀ i j, Measurable (fun h => (policy h).measure s i j)) :
    let reference := ν ⊗ₘ measurablePauliReferenceKernel policy hmeas
    let positive j := ν ⊗ₘ measurablePauliSignedKernel policy hmeas j (9 / 10) (by constructor <;> norm_num)
    ∀ᵐ p ∂reference, (∑ j, (((positive j).rnDeriv reference p).toReal - 1) ^ 2) ≤
      (9 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1) := by
  let η := measurablePauliReferenceKernel policy hmeas
  let κ (j : NonidentityPauli n) :=
    measurablePauliSignedKernel policy hmeas j (9 / 10) (by constructor <;> norm_num)
  let _ (j : NonidentityPauli n) : IsMarkovKernel (κ j) :=
    measurablePauliSignedKernel_isMarkov policy hmeas j (9 / 10) (by constructor <;> norm_num)
  let C := (9 / 10 : ℝ) * Real.sqrt ((2 : ℝ) ^ n - 1)
  have hac (j : NonidentityPauli n) : ν ⊗ₘ κ j ≪ ν ⊗ₘ η := by
    apply Measure.AbsolutelyContinuous.compProd_right
    refine ae_of_all ν fun h => ?_
    have hmid := measurablePauliSignedKernel_midpoint policy hmeas j (9 / 10)
      (by constructor <;> norm_num) (by constructor <;> norm_num)
    have heval := congrArg (fun (k : Kernel Hist Ω) => k h) hmid
    simp only [_root_.add_apply] at heval
    intro s hs
    have hm := congrArg (fun (m : Measure Ω) => m s) heval
    simp only [Measure.add_apply] at hm
    have hz : measurablePauliReferenceKernel policy hmeas h s = 0 := hs
    rw [hz, add_zero] at hm
    exact le_antisymm ((self_le_add_right _ _).trans hm.le) bot_le
  have htest := ae_rnDeriv_tilt_sum_sq_le (ν ⊗ₘ η) (fun j => ν ⊗ₘ κ j) hac C (by dsimp [C]; positivity)
    (fun a s hs => measurable_pauli_joint_event_support_le ν policy hmeas s hs (fun j => a j))
  have hd : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hC : C ^ 2 = (9 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1) := by
    rw [show C = _ from rfl, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hd)]
  rw [hC] at htest
  exact htest

end
end
end QuantumMachineLearning.Papers.InformationBounds21
