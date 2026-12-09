module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-!

# Squared likelihood tilts from integrated support inequalities

It suffices to test rational directions against measurable events. The
directions are countable, so the resulting bounds hold on one reference
full-measure set. Density and continuity then allow the realized tilt
vector itself as a test direction.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory
open scoped BigOperators

/-- An integrated Euclidean support bound for each rational direction
implies the pointwise bound on the squared norm of the measurable tilts. -/
public theorem ae_sum_sq_le_of_integrated_tilt_support {X J : Type} [MeasurableSpace X]
    [Fintype J] (μ : Measure X) [IsFiniteMeasure μ] (u : X → J → ℝ)
    (hu : ∀ j, Integrable (fun x => u x j) μ) (C : ℝ) (hC : 0 ≤ C)
    (htests : ∀ (a : J → ℚ) (s : Set X), MeasurableSet s →
      (∫ x in s, ∑ j, (a j : ℝ) * u x j ∂μ) ≤
        (C * Real.sqrt (∑ j, (a j : ℝ) ^ 2)) * μ.real s) :
    ∀ᵐ x ∂μ, (∑ j, u x j ^ 2) ≤ C ^ 2 := by
  have hrat (a : J → ℚ) :
      ∀ᵐ x ∂μ, (∑ j, (a j : ℝ) * u x j) ≤ C * Real.sqrt (∑ j, (a j : ℝ) ^ 2) := by
    apply ae_le_of_forall_setIntegral_le
      (integrable_finsetSum _ fun j _ => (hu j).const_mul (a j : ℝ)) (integrable_const _)
    intro s hs _
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using htests a s hs
  have hdense : DenseRange (fun (a : J → ℚ) (j : J) => (a j : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  filter_upwards [ae_all_iff.2 hrat] with x hx
  let test (a : J → ℝ) := (∑ j, a j * u x j) ≤ C * Real.sqrt (∑ j, a j ^ 2)
  have hclosed : IsClosed {a | test a} := by
    apply isClosed_le <;> fun_prop
  have htest : test (u x) := hdense.induction_on (p := test) (u x) hclosed hx
  let z := ∑ j, u x j ^ 2
  have hz : 0 ≤ z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsupport : z ≤ C * Real.sqrt z := by
    simpa only [test, z, pow_two] using htest
  have hroot : Real.sqrt z ≤ C := by
    by_cases hzero : Real.sqrt z = 0
    · rw [hzero]
      exact hC
    · have hpos := lt_of_le_of_ne (Real.sqrt_nonneg z) (Ne.symm hzero)
      apply le_of_mul_le_mul_right _ hpos
      rw [Real.mul_self_sqrt hz]
      exact hsupport
  exact (Real.sq_sqrt hz).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg z) hroot 2)

/-- Support inequalities for measurable event probabilities bound the
pointwise second moment of the joint likelihood deviations from one. -/
public theorem ae_rnDeriv_tilt_sum_sq_le {X J : Type} [MeasurableSpace X] [Fintype J]
    (reference : Measure X) [IsFiniteMeasure reference] (alternative : J → Measure X)
    [∀ j, IsFiniteMeasure (alternative j)] (hac : ∀ j, alternative j ≪ reference)
    (C : ℝ) (hC : 0 ≤ C)
    (htest : ∀ (a : J → ℚ) (s : Set X), MeasurableSet s →
      (∑ j, (a j : ℝ) * ((alternative j).real s - reference.real s)) ≤
        (C * Real.sqrt (∑ j, (a j : ℝ) ^ 2)) * reference.real s) :
    ∀ᵐ x ∂reference, (∑ j, (((alternative j).rnDeriv reference x).toReal - 1) ^ 2) ≤ C ^ 2 := by
  let u (x : X) (j : J) := ((alternative j).rnDeriv reference x).toReal - 1
  have hRN (j : J) : Integrable (fun x => ((alternative j).rnDeriv reference x).toReal) reference :=
    Measure.integrable_toReal_rnDeriv
  have hu (j : J) : Integrable (fun x => u x j) reference :=
    (hRN j).sub (integrable_const 1)
  apply ae_sum_sq_le_of_integrated_tilt_support reference u hu C hC
  intro a s hs
  refine le_trans ?_ (htest a s hs)
  apply le_of_eq
  rw [integral_finsetSum _ fun j _ => ((hu j).const_mul (a j : ℝ)).restrict]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [u]
  rw [integral_const_mul, integral_sub (hRN j).restrict (integrable_const (1 : ℝ)),
    Measure.setIntegral_toReal_rnDeriv (hac j) s, setIntegral_const, smul_eq_mul, mul_one]

end QuantumMachineLearning.Papers.InformationBounds21
