module

public import QuantumMachineLearning.Papers.InformationBounds21.SequentialProjections
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Ordered projection probabilities for a density matrix

The vector projection bound gives the same bound on actual mixed-state
Born probabilities by applying it to the columns of the square root of
the density operator. Matrix products are in measurement order.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix WithLp
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator MatrixOrder

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I]

local notation "𝒯" => Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ)

/-- The ordered product for the branch with all the requested outcomes. -/
def orderedProjectorProduct (steps : List (Matrix I I ℂ)) : Matrix I I ℂ :=
  steps.foldl (fun X P => P * X) 1

private theorem sequentialProject_map_matrix (steps : List (Matrix I I ℂ))
    (X : Matrix I I ℂ) (ψ : EuclideanSpace ℂ I) :
    sequentialProject (steps.map (fun P => (𝒯 P).toLinearMap)) (𝒯 X ψ) =
      𝒯 (steps.foldl (fun A P => P * A) X) ψ := by
  induction steps generalizing X with
  | nil => rfl
  | cons P steps ih =>
    change sequentialProject (steps.map (fun Q => (𝒯 Q).toLinearMap)) (𝒯 P (𝒯 X ψ)) =
      𝒯 (steps.foldl (fun A Q => Q * A) (P * X)) ψ
    change sequentialProject (steps.map (fun Q => (𝒯 Q).toLinearMap)) ((𝒯 P * 𝒯 X) ψ) = _
    rw [← map_mul]
    exact ih _

private theorem trace_product_columns (X R : Matrix I I ℂ) :
    (∑ j : I, ‖𝒯 X (toLp 2 fun i => R i j)‖ ^ 2) =
      (trace (X * (R * Rᴴ) * Xᴴ)).re := by
  rw [← mul_assoc X R Rᴴ, mul_assoc (X * R), ← conjTranspose_mul]
  let B := X * R
  have hvec (j : I) : 𝒯 X (toLp 2 fun i => R i j) = toLp 2 (fun i => B i j) := by
    rw [toEuclideanCLM_toLp]
    rfl
  simp only [hvec, EuclideanSpace.norm_sq_eq, trace, diag_apply,
    Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖B i j‖ ^ 2 = (B i j * star (B i j)).re
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

private theorem sum_list_comm {J A : Type} [Fintype J] (steps : List A) (f : A → J → ℝ) :
    (∑ j, (steps.map (fun P => f P j)).sum) = (steps.map (fun P => ∑ j, f P j)).sum := by
  induction steps with
  | nil => simp
  | cons P steps ih => simp [Finset.sum_add_distrib, ih]

/-- Gao's loss bound on the actual ordered Born branch of any density
matrix. The terms on the right are each evaluated on the original input. -/
theorem sequential_born_loss_le (steps : List (Matrix I I ℂ)) (ρ : Matrix I I ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (hstar : ∀ P ∈ steps, Pᴴ = P) (hproj : ∀ P ∈ steps, P * P = P) :
    let M := orderedProjectorProduct steps
    1 - (trace (M * ρ * Mᴴ)).re ≤ 4 * (steps.map fun P => (trace ((1 - P) * ρ)).re).sum := by
  let R := CFC.sqrt ρ
  have hRs : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).1.eq
  have hR : R * Rᴴ = ρ := by
    rw [hRs]
    exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  let ψ (j : I) : EuclideanSpace ℂ I := toLp 2 fun i => R i j
  let mapP (P : Matrix I I ℂ) := (𝒯 P).toLinearMap
  let M := orderedProjectorProduct steps
  have hM : (∑ j, ‖𝒯 M (ψ j)‖ ^ 2) = (trace (M * ρ * Mᴴ)).re := by
    simpa only [hR] using trace_product_columns M R
  have hnorm : (∑ j, ‖ψ j‖ ^ 2) = 1 := by
    simpa only [hR, map_one, one_apply_eq_self, one_mul, conjTranspose_one, mul_one,
      htr, Complex.one_re] using trace_product_columns (1 : Matrix I I ℂ) R
  have hreject (P : Matrix I I ℂ) (hP : P ∈ steps) :
      (∑ j, ‖ψ j - 𝒯 P (ψ j)‖ ^ 2) = (trace ((1 - P) * ρ)).re := by
    have h := trace_product_columns (1 - P) R
    rw [hR, conjTranspose_sub, conjTranspose_one, hstar P hP,
      trace_mul_comm ((1 - P) * ρ), ← mul_assoc, show (1 - P) * (1 - P) = 1 - P by
        rw [sub_mul, one_mul, mul_sub, mul_one, hproj P hP, sub_self, sub_zero]] at h
    simpa only [ψ, map_sub, map_one, _root_.sub_apply, one_apply_eq_self] using h
  have haction j : sequentialProject (steps.map mapP) (ψ j) = 𝒯 M (ψ j) := by
    have h := sequentialProject_map_matrix steps 1 (ψ j)
    simpa only [mapP, M, orderedProjectorProduct, map_one, one_apply_eq_self] using h
  have hsum (P : Matrix I I ℂ) (hP : P ∈ steps) :
      ∀ x y : EuclideanSpace ℂ I, inner ℂ (𝒯 P x) y = inner ℂ x (𝒯 P y) := by
    have hself : (𝒯 P).adjoint = 𝒯 P := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose, hstar P hP]
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, hself]
  have h (j : I) := complex_sequential_projection_loss_le (steps.map mapP) (ψ j)
    (fun P hP x y => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hP
      exact hsum B hB x y)
    (fun P hP y => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hP
      change (𝒯 B * 𝒯 B) y = 𝒯 B y
      rw [← map_mul, hproj B hB])
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [haction, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm, hM, rejectionSum,
    List.map_map, Function.comp_apply, mapP, ContinuousLinearMap.coe_coe, sum_list_comm] at htotal
  change 1 - (trace (M * ρ * Mᴴ)).re ≤ _
  refine htotal.trans_eq (congrArg (4 * ·) ?_)
  congr 1
  exact List.map_congr_left (fun P hP => hreject P hP)

end
end
end QuantumMachineLearning.Papers.InformationBounds21
