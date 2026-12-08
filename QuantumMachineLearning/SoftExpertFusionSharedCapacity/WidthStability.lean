module

public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedScoreComplexity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stability and measurability of finite fitted score widths

A common sup-norm perturbation of an observed prediction table moves its
empirical signed complexity by at most that perturbation. The supremum
and sign average are measurable for any finite, nonempty parameter class.

-/

open MeasureTheory
open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Replacing each observed score by another value within eps changes even the
optimized signed complexity by at most eps. The two sample spaces can differ. -/
public theorem width_perturbation {X Y S : Type} [Fintype S] [Nonempty S]
    {n : ℕ} (hn : 0 < n) (f : S → X → ℝ) (g : S → Y → ℝ) (x : Fin n → X) (y : Fin n → Y)
    (eps : ℝ) (h : ∀ θ i, |f θ (x i)-g θ (y i)| ≤ eps) :
    |empiricalSignedComplexity (Set.range f) x - empiricalSignedComplexity (Set.range g) y| ≤ eps := by
  classical
  let Z (u : S → Fin n → ℝ) (σ : Fin n → Bool) (θ : S) := ∑ i, fairSign (σ i) * u θ i
  let A (u : S → Fin n → ℝ) (σ : Fin n → Bool) := sSup (Set.range (Z u σ))
  have side (u v : S → Fin n → ℝ) (hab : ∀ θ i, |u θ i-v θ i| ≤ eps) :
      (𝔼 σ, A u σ)/(n:ℝ) ≤ (𝔼 σ, A v σ)/(n:ℝ) + eps := by
    have this (σ : Fin n → Bool) : A u σ ≤ A v σ + (n:ℝ)*eps := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨θ,rfl⟩
      have hi (i : Fin n) : fairSign (σ i)*u θ i ≤ fairSign (σ i)*v θ i + eps := by
        have H := abs_le.mp (hab θ i)
        cases σ i <;> simp only [fairSign,Bool.false_eq_true,ite_false,ite_true,one_mul,neg_mul] <;>
          linarith
      have H := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at H
      exact H.trans (add_le_add (le_csSup (Set.finite_range _).bddAbove ⟨θ,rfl⟩) le_rfl)
    have H := Finset.expect_le_expect (s:=Finset.univ) fun σ _ => this σ
    rw [Finset.expect_add_distrib,Fintype.expect_const] at H
    refine (div_le_div_of_nonneg_right H (by positivity : (0:ℝ) ≤ n)).trans_eq ?_
    have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  let u := fun θ i => f θ (x i)
  let v := fun θ i => g θ (y i)
  have h₁ := side u v h
  have h₂ := side v u (fun θ i => (abs_sub_comm (u θ i) (v θ i)) ▸ h θ i)
  have heq {T : Type} (ft : S → T → ℝ) (t : Fin n → T) :
      empiricalSignedComplexity (Set.range ft) t =
        (𝔼 σ, A (fun θ i => ft θ (t i)) σ)/(n:ℝ) := by
    simp only [empiricalSignedComplexity, ← Set.range_comp]
    rfl
  rw [heq f x,heq g y]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Finite simultaneous score selection preserves measurability of the empirical statistic. -/
public theorem width_measurable {X S : Type} [MeasurableSpace X] [Fintype S] [Nonempty S]
    (f : S → X → ℝ) (hf : ∀ θ, Measurable (f θ)) (n : ℕ) :
    Measurable (fun x : Fin n → X => empiricalSignedComplexity (Set.range f) x) := by
  have sup (σ : Fin n → Bool) :
      Measurable fun x : Fin n → X => sSup ((fun a => ∑ i, fairSign (σ i)*a (x i)) '' Set.range f) := by
    simp only [← Set.range_comp]
    apply Measurable.iSup
    intro θ
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul ((hf θ).comp (measurable_pi_apply i)))
  simp only [empiricalSignedComplexity, Fintype.expect_eq_sum_div_card]
  exact ((Finset.measurable_sum _ (fun σ _ => sup σ)).div_const _).div_const _

/-- Bounded finite score classes give a uniformly bounded, integrable width on the actual
iid input law, even when the feature space has infinitely many values. -/
public theorem width_bounded {X S : Type} [Fintype S] [Nonempty S] (f : S → X → ℝ)
    (B : ℝ) (hb : ∀ θ x, |f θ x| ≤ B) {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    |empiricalSignedComplexity (Set.range f) x| ≤ B := by
  have H := width_perturbation hn f (fun _ : S => fun _ : X => (0:ℝ)) x x B
    (fun θ i => by simpa using hb θ (x i))
  have hz : empiricalSignedComplexity (Set.range fun _ : S => fun _ : X => (0:ℝ)) x = 0 := by
    simp [empiricalSignedComplexity]
  simpa only [hz,sub_zero] using H

/-- Uniformly bounded measurable real statistics are integrable under a finite measure. -/
public theorem real_integrable_bounded {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hb : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

/-- Uniform approximation also controls the difference of population expectations. -/
public theorem integral_close {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (eps : ℝ) (h : ∀ x, |f x-g x| ≤ eps) : |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ eps := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs, measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun x => f x-g x)
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using h x))

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
