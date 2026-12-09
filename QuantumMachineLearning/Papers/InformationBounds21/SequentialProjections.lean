module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Noncommuting sequential projections

The sequential success bound of Gao (arXiv:1410.5688v2, Theorem 1),
using the Pythagorean proof underlying the simplification of O'Donnell
and Venkateswaran (arXiv:2103.07827). The norm-squared bound for
sequential postselection supplies the noncommuting projection
component needed for the sign measurements of arXiv:2101.02464v2.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

noncomputable section
@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unnormalized state after applying the selected projections in chronological order. -/
def sequentialProject {𝕜 F : Type*} [Semiring 𝕜] [AddCommMonoid F] [Module 𝕜 F]
    (steps : List (F →ₗ[𝕜] F)) (ψ : F) : F :=
  steps.foldl (fun x P => P x) ψ

/-- The sum of the individual rejection weights, all evaluated on the initial state. -/
def rejectionSum {𝕜 F : Type*} [Semiring 𝕜] [NormedAddCommGroup F] [Module 𝕜 F]
    (steps : List (F →ₗ[𝕜] F)) (ψ : F) : ℝ :=
  (steps.map fun P => ‖ψ - P ψ‖ ^ 2).sum

/-- Self-adjoint idempotents have orthogonal accepted and rejected components. -/
theorem projection_cross_orthogonal (P : E →ₗ[ℝ] E)
    (hadj : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (hid : ∀ y, P (P y) = P y) :
    ∀ x y, inner ℝ (P x) (y - P y) = 0 := by
  intro x y
  rw [inner_sub_right, hadj x y, hadj x (P y), hid, sub_self]

/-- The decrease in norm squared is exactly the squared rejected component of one projection. -/
private theorem projection_loss (P : E →ₗ[ℝ] E)
    (hP : ∀ a b, inner ℝ (P a) (b - P b) = 0) (x : E) :
    ‖x‖ ^ 2 - ‖P x‖ ^ 2 = ‖x - P x‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) (hP x x)
  rw [add_comm (P x) (x - P x), sub_add_cancel] at h
  linarith

/-- The inner product contribution of one step is bounded using the original state's rejected
component and the actual loss at that step. -/
private theorem projection_inner_step (P : E →ₗ[ℝ] E)
    (hP : ∀ a b, inner ℝ (P a) (b - P b) = 0) (ψ x : E) :
    2 * inner ℝ ψ (x - P x) ≤ 2 * ‖ψ - P ψ‖ ^ 2 + (‖x‖ ^ 2 - ‖P x‖ ^ 2) / 2 := by
  have hx : inner ℝ ψ (x - P x) = inner ℝ (ψ - P ψ) (x - P x) := by
    rw [inner_sub_left, hP ψ x, sub_zero]
  have h := sq_nonneg ‖(2 : ℝ) • (ψ - P ψ) - (x - P x)‖
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left] at h
  norm_num at h
  rw [hx, projection_loss P hP x]
  linarith

/-- The step bound telescopes along the actual ordered sequence of projected states. -/
private theorem projection_inner_sequence (steps : List (E →ₗ[ℝ] E))
    (horth : ∀ P ∈ steps, ∀ a b, inner ℝ (P a) (b - P b) = 0) (ψ x : E) :
    2 * inner ℝ ψ (x - sequentialProject steps x) ≤
      2 * rejectionSum steps ψ + (‖x‖ ^ 2 - ‖sequentialProject steps x‖ ^ 2) / 2 := by
  induction steps generalizing x with
  | nil => simp [sequentialProject, rejectionSum]
  | cons P rest ih =>
    have hfirst := projection_inner_step P (horth P List.mem_cons_self) ψ x
    have htail := ih (fun Q hQ => horth Q (List.mem_cons_of_mem P hQ)) (P x)
    change 2 * inner ℝ ψ (x - sequentialProject rest (P x)) ≤
      2 * (‖ψ - P ψ‖ ^ 2 + rejectionSum rest ψ) +
        (‖x‖ ^ 2 - ‖sequentialProject rest (P x)‖ ^ 2) / 2
    simp only [inner_sub_right] at *
    linarith

/-- Gao's noncommuting union bound in vector form. The loss of norm squared after
sequential postselection is at most four times the sum of the initial rejection weights. -/
theorem sequential_projection_loss_le (steps : List (E →ₗ[ℝ] E))
    (horth : ∀ P ∈ steps, ∀ a b, inner ℝ (P a) (b - P b) = 0) (ψ : E) :
    ‖ψ‖ ^ 2 - ‖sequentialProject steps ψ‖ ^ 2 ≤ 4 * rejectionSum steps ψ := by
  have h := projection_inner_sequence steps horth ψ ψ
  have hn := sq_nonneg ‖ψ - sequentialProject steps ψ‖
  rw [norm_sub_sq_real] at hn
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- The bound applies to projections on the complex state space, with the same
Born weights. Realification preserves the norm and takes the real part of the inner product. -/
theorem complex_sequential_projection_loss_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (steps : List (H →ₗ[ℂ] H)) (ψ : H)
    (hadj : ∀ P ∈ steps, ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hid : ∀ P ∈ steps, ∀ y, P (P y) = P y) :
    ‖ψ‖ ^ 2 - ‖sequentialProject steps ψ‖ ^ 2 ≤ 4 * rejectionSum steps ψ := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let restrict (P : H →ₗ[ℂ] H) : H →ₗ[ℝ] H := P.restrictScalars ℝ
  have horth (P : H →ₗ[ℝ] H) (hP : P ∈ steps.map restrict) :
      ∀ a b, inner ℝ (P a) (b - P b) = 0 := by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hP
    apply projection_cross_orthogonal
    · intro x y
      change (inner ℂ (Q x) y).re = (inner ℂ x (Q y)).re
      rw [hadj Q hQ]
    · exact hid Q hQ
  have hproject : sequentialProject (steps.map restrict) ψ = sequentialProject steps ψ := by
    simp only [sequentialProject, List.foldl_map, restrict, LinearMap.restrictScalars_apply]
  have hmap : (fun P : H →ₗ[ℝ] H => ‖ψ - P ψ‖ ^ 2) ∘ restrict =
      fun P : H →ₗ[ℂ] H => ‖ψ - P ψ‖ ^ 2 := by
    funext P
    simp only [Function.comp_apply, restrict, LinearMap.restrictScalars_apply]
  have hrejection : rejectionSum (steps.map restrict) ψ = rejectionSum steps ψ := by
    simp only [rejectionSum, List.map_map, hmap]
  simpa only [hproject, hrejection] using
    sequential_projection_loss_le (steps.map restrict) horth ψ

/-- The failure probability of sequential postselection on an arbitrary finite mixture of
normalized pure states is bounded by four times the sum of the individual failure
probabilities evaluated on that mixture. -/
theorem ensemble_sequential_projection_failure_le {H J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype J] (steps : List (H →ₗ[ℂ] H)) (ψ : J → H) (w : J → ℝ)
    (hψ : ∀ j, ‖ψ j‖ = 1) (hw : ∀ j, 0 ≤ w j) (hwt : ∑ j, w j = 1)
    (hadj : ∀ P ∈ steps, ∀ x y, inner ℂ (P x) y = inner ℂ x (P y))
    (hid : ∀ P ∈ steps, ∀ y, P (P y) = P y) :
    1 - (∑ j, w j * ‖sequentialProject steps (ψ j)‖ ^ 2) ≤
      4 * ∑ j, w j * rejectionSum steps (ψ j) := by
  have h (j : J) := mul_le_mul_of_nonneg_left
    (complex_sequential_projection_loss_le steps (ψ j) hadj hid) (hw j)
  simp only [hψ, one_pow, mul_sub, mul_one, mul_left_comm (w _) 4] at h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, hwt] using hs

end
end
end QuantumMachineLearning.Papers.InformationBounds21
