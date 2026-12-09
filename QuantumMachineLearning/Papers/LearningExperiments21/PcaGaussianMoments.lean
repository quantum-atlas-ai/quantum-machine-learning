module

public import Qatlib.Foundations.ProbabilityCore.Concentration.ComplexMixed
public import QuantumMachineLearning.Papers.LearningExperiments21.PcaPermutationMoments
import Qatlib.Papers.LinearOptics10.StockmeyerSrc.PermanentSecondMoment
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!

# Complex Gaussian coordinate moments for the projective moment calculation

These are the finite-dimensional Gaussian moments prior to radial
normalization. The law is the product of the standard plane densities.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open MeasureTheory
open scoped ComplexConjugate
open Qatlib.Foundations.ProbabilityCore.Concentration.ComplexShift (density)
open Qatlib.Foundations.ProbabilityCore.Concentration.ComplexMixed (balanced)
open Qatlib.Papers.LinearOptics10.StockmeyerSrc.PermanentSecondMoment
  (integral_conjRotation loGaussianDensity_conjRotation)

noncomputable section
@[expose] public section

/-- An arbitrary Gaussian monomial pairing is a factorial when the two
powers agree, and zero otherwise by rotation of the plane. -/
theorem pca_gaussian_monomial_pair (a b : ℕ) :
    (∫ z : ℂ, z ^ a * conj (z ^ b) * (density z : ℂ)) =
      if a = b then (a.factorial : ℂ) else 0 := by
  by_cases h : a = b
  · subst b
    simpa only [ite_true, mul_comm (conj (_ ^ _)) (_ ^ _)] using balanced a
  rw [ite_eq_right h]
  let θ : ℝ := Real.pi / ((a : ℝ) - (b : ℝ))
  let u := Complex.exp ((θ : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hdiff : ((a : ℂ) - (b : ℂ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have hθ : ((a : ℂ) - (b : ℂ)) * (θ : ℂ) = (Real.pi : ℂ) := by
    unfold θ
    rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
    field_simp
  have hconj : conj u = Complex.exp (-((θ : ℂ) * Complex.I)) := by
    rw [show u = Complex.exp ((θ : ℂ) * Complex.I) from rfl, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hphase : u ^ a * conj u ^ b = -1 := by
    rw [hconj, show u = Complex.exp ((θ : ℂ) * Complex.I) from rfl, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    have harg : (a : ℂ) * ((θ : ℂ) * Complex.I) + (b : ℂ) * (-((θ : ℂ) * Complex.I)) =
        (Real.pi : ℂ) * Complex.I := by
      rw [← hθ]
      ring
    rw [harg, Complex.exp_pi_mul_I]
  have hrot := integral_conjRotation u hu (fun z => z ^ a * conj (z ^ b) * (density z : ℂ))
  have hf (z : ℂ) : (u * z) ^ a * conj ((u * z) ^ b) * (density (u * z) : ℂ) =
      (-1 : ℂ) * (z ^ a * conj (z ^ b) * (density z : ℂ)) := by
    have hd : density (u * z) = density z := loGaussianDensity_conjRotation u hu z
    calc
      _ = (u ^ a * conj u ^ b) * (z ^ a * conj (z ^ b) * (density z : ℂ)) := by
        simp only [hd, mul_pow, map_mul, map_pow]
        ring
      _ = _ := by rw [hphase]
  simp_rw [hf, integral_const_mul, neg_one_mul] at hrot
  linear_combination (1 / 2 : ℂ) * hrot

/-- The actual product Gaussian integral vanishes on unequal exponent
vectors. When the vectors agree, it is the product of the factorials. -/
@[nolint unusedArguments]
theorem pca_gaussian_coordinate_moment {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℕ) :
    (∫ z : I → ℂ, ∏ i, z i ^ a i * conj (z i ^ b i) * (density (z i) : ℂ)) =
      if a = b then ∏ i, (Nat.factorial (a i) : ℂ) else 0 := by
  classical
  rw [integral_fintype_prod_volume_eq_prod (fun (i : I) (z : ℂ) => z ^ a i * conj (z ^ b i) * (density z : ℂ))]
  simp_rw [pca_gaussian_monomial_pair]
  by_cases h : a = b
  · subst b
    simp
  rw [ite_eq_right h]
  obtain ⟨i, hi⟩ := not_forall.mp (fun hpoint => h (funext hpoint))
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The number of occurrences of each basis index in one tensor entry. -/
def pcaCoordinateCount {I J : Type*} [Fintype J] [DecidableEq I] (x : J → I) (i : I) : ℕ :=
  (Finset.univ.filter (fun j => x j = i)).card

private theorem pca_prod_eq_coordinate_powers {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (x : J → I) (z : I → ℂ) :
    (∏ j, z (x j)) = ∏ i, z i ^ pcaCoordinateCount x i := by
  rw [← Finset.prod_fiberwise' Finset.univ x z]
  simp only [pcaCoordinateCount, Finset.prod_const]

/-- A product-Gaussian tensor entry depends only on the two vectors of
basis-index multiplicities. -/
theorem pca_gaussian_tensor_entry_moment {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (x y : J → I) :
    (∫ z : I → ℂ, ((∏ j, z (x j)) * conj (∏ j, z (y j))) *
      (∏ i, (density (z i) : ℂ))) =
      if pcaCoordinateCount x = pcaCoordinateCount y then
        ∏ i, (Nat.factorial (pcaCoordinateCount x i) : ℂ) else 0 := by
  simp_rw [pca_prod_eq_coordinate_powers x, pca_prod_eq_coordinate_powers y, map_prod,
    ← Finset.prod_mul_distrib]
  exact pca_gaussian_coordinate_moment (pcaCoordinateCount x) (pcaCoordinateCount y)

private def pcaPermutationsByFiber {I J : Type*} (x y : J → I) :
    {σ : Equiv.Perm J // y ∘ σ = x} ≃ (∀ i : I, {j // x j = i} ≃ {j // y j = i}) where
  toFun σ i := Equiv.subtypeEquiv σ.val (fun j => by
    change x j = i ↔ y (σ.val j) = i
    rw [show y (σ.val j) = x j from congrFun σ.property j])
  invFun e := ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro j
    rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨j, hj⟩
    subst i
    rfl

private theorem pca_card_fiber {I J : Type*} [Fintype J] [DecidableEq I] (x : J → I) (i : I) :
    Fintype.card {j // x j = i} = pcaCoordinateCount x i :=
  Fintype.card_subtype (fun j => x j = i)

/-- Permutations matching two strings can be chosen independently on
the fibers of each basis label. The count is zero if multiplicities differ. -/
theorem pca_compatible_permutation_count {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (x y : J → I) :
    Fintype.card {σ : Equiv.Perm J // y ∘ σ = x} =
      if pcaCoordinateCount x = pcaCoordinateCount y then
        ∏ i, Nat.factorial (pcaCoordinateCount x i) else 0 := by
  classical
  rw [Fintype.card_congr (pcaPermutationsByFiber x y)]
  by_cases h : pcaCoordinateCount x = pcaCoordinateCount y
  · rw [ite_eq_left h, Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro i _
    have hc : Fintype.card {j // x j = i} = Fintype.card {j // y j = i} := by
      rw [pca_card_fiber x, pca_card_fiber y, congrFun h i]
    let e : {j // x j = i} ≃ {j // y j = i} :=
      (Fintype.equivFin _).trans ((finCongr hc).trans (Fintype.equivFin _).symm)
    rw [Fintype.card_equiv e, pca_card_fiber]
  · rw [ite_eq_right h]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun e => h (funext fun i => ?_)⟩
    rw [← pca_card_fiber x, ← pca_card_fiber y]
    exact Fintype.card_congr (e i)

/-- Before radial normalization, each Gaussian tensor moment entry is
exactly the corresponding entry of the unnormalized permutation sum. -/
theorem pca_gaussian_tensor_entry_permutations {I : Type*} [Fintype I] [DecidableEq I]
    {j : ℕ} (x y : Fin j → I) :
    (∫ z : I → ℂ, ((∏ i, z (x i)) * conj (∏ i, z (y i))) *
      (∏ i, (density (z i) : ℂ))) =
      (∑ σ : Equiv.Perm (Fin j), pcaPermutationOperator σ) x y := by
  rw [pca_gaussian_tensor_entry_moment, Matrix.sum_apply]
  have hc (σ : Equiv.Perm (Fin j)) : (y = x ∘ σ) = (x ∘ σ = y) := propext eq_comm
  simp only [pcaPermutationOperator, Matrix.of_apply, hc]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype (fun σ : Equiv.Perm (Fin j) => x ∘ σ = y),
    pca_compatible_permutation_count y x]
  by_cases h : pcaCoordinateCount x = pcaCoordinateCount y
  · simp [h]
  · simp [h, Ne.symm h]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
