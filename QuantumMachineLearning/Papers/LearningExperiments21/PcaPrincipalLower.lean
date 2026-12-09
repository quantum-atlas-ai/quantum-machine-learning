module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaHaarLower
public import Qatlib.Foundations.PureStateMath.KernelGap.RankOneGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The principal component of the two PCA hard states

The occupied block contributes one eigenvector of eigenvalue one half.
On its orthogonal complement the only possible eigenvalues are zero
and the flat block eigenvalue. Thus the source test observable is
exactly the label-dependent sign on the unique principal line.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Inner Normalized QState inner_apply normalized_iff_inner_self)
open Qatlib.Foundations.PureStateMath.KernelGap (rankOneAct)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped ComplexConjugate

noncomputable section
@[expose] public section

/-- The occupied-block vector, in the tail-register-first order of the hard state. -/
def pcaSpherePrincipal {d : ℕ} (b : Bool) (z : PcaUnitSphere d) : QState (Fin d × Bool) :=
  fun p => if p.2 = b then z.val p.1 else 0

private theorem sphere_inner_one {d : ℕ} (z : PcaUnitSphere d) :
    Inner (fun i => z.val i) (fun i => z.val i) = 1 := by
  simpa only [pcaSphereProjector, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Complex.star_def, inner_apply, mul_comm] using pcaSphereProjector_trace z

private theorem inner_smul_right_complex {I : Type*} [Fintype I] (u v : QState I) (c : ℂ) :
    Inner u (c • v) = c * Inner u v := by
  simp only [inner_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private theorem principal_active {d : ℕ} (b : Bool) (z : PcaUnitSphere d) :
    (fun i => pcaSpherePrincipal b z (i, b)) = fun i => z.val i := by
  funext i
  simp [pcaSpherePrincipal]

private theorem principal_inner {d : ℕ} (b : Bool) (z : PcaUnitSphere d) (v : QState (Fin d × Bool)) :
    Inner (pcaSpherePrincipal b z) v = Inner (fun i => z.val i) (fun i => v (i, b)) := by
  simp only [inner_apply, Fintype.sum_prod_type, Fintype.sum_bool, pcaSpherePrincipal]
  cases b <;> simp

/-- The principal vector has norm one. -/
theorem pcaSpherePrincipal_normalized {d : ℕ} (b : Bool) (z : PcaUnitSphere d) :
    Normalized (pcaSpherePrincipal b z) := by
  rw [normalized_iff_inner_self, principal_inner]
  rw [principal_active]
  exact sphere_inner_one z

private theorem block_action {d : ℕ} (M : Bool → Matrix (Fin d) (Fin d) ℂ)
    (v : QState (Fin d × Bool)) (i : Fin d) (c : Bool) :
    (Matrix.blockDiagonal M *ᵥ v) (i, c) = (M c *ᵥ (fun j => v (j, c))) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.blockDiagonal_apply]
  cases c <;> simp

private theorem hard_active_action {d : ℕ} (b : Bool) (z : PcaUnitSphere d)
    (v : QState (Fin d × Bool)) (i : Fin d) :
    (hardPcaState b (pcaSphereProjector z) *ᵥ v) (i, b) =
      (1 / 2 : ℂ) * Inner (fun j => z.val j) (fun j => v (j, b)) * z.val i := by
  rw [hardPcaState, block_action, hardPcaBlock, ite_eq_left rfl, Matrix.smul_mulVec]
  change ((1 / 2 : ℂ) • (Matrix.vecMulVec (fun j => z.val j) (fun j => star (z.val j)) *ᵥ
    (fun j => v (j, b)))) i = _
  rw [rankOneAct]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem hard_inactive_action {d : ℕ} (b : Bool) (z : PcaUnitSphere d)
    (v : QState (Fin d × Bool)) (i : Fin d) :
    (hardPcaState b (pcaSphereProjector z) *ᵥ v) (i, !b) =
      ((1 / 2 : ℂ) * (d : ℂ)⁻¹) * v (i, !b) := by
  rw [hardPcaState, block_action, hardPcaBlock, ite_eq_right (by cases b <;> decide),
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The principal vector in the source hard state has eigenvalue one half. -/
theorem pcaSpherePrincipal_eigenvector {d : ℕ} (b : Bool) (z : PcaUnitSphere d) :
    hardPcaState b (pcaSphereProjector z) *ᵥ pcaSpherePrincipal b z =
      (1 / 2 : ℂ) • pcaSpherePrincipal b z := by
  funext p
  obtain ⟨i,c⟩ := p
  by_cases hc : c = b
  · subst c
    rw [hard_active_action]
    rw [principal_active, sphere_inner_one, mul_one]
    change _ = (1 / 2 : ℂ) * pcaSpherePrincipal b z (i, b)
    simp [pcaSpherePrincipal]
  · have hc' : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    rw [hard_inactive_action]
    have h : (!b) ≠ b := by cases b <;> decide
    simp [pcaSpherePrincipal, h]

private theorem inactive_eigenvalue_ne_half {d : ℕ} (hd : 2 ≤ d) :
    (1 / 2 : ℂ) * (d : ℂ)⁻¹ ≠ 1 / 2 := by
  have hne : (d : ℂ) ≠ 1 := by exact_mod_cast (show d ≠ 1 by omega)
  intro h
  have hinv : (d : ℂ)⁻¹ = 1 := by
    apply mul_left_cancel₀ (a := (1 / 2 : ℂ)) (by norm_num)
    simpa only [mul_one] using h
  exact hne (inv_eq_one.mp hinv)

/-- The eigenspace at one half is the line of the occupied-block vector. -/
theorem pcaSpherePrincipal_eigenspace {d : ℕ} (hd : 2 ≤ d) (b : Bool) (z : PcaUnitSphere d)
    (v : QState (Fin d × Bool)) :
    hardPcaState b (pcaSphereProjector z) *ᵥ v = (1 / 2 : ℂ) • v ↔
      ∃ c : ℂ, v = c • pcaSpherePrincipal b z := by
  constructor
  · intro hv
    refine ⟨Inner (fun j => z.val j) (fun j => v (j,b)), ?_⟩
    funext p
    obtain ⟨i,c⟩ := p
    by_cases hc : c = b
    · subst c
      have h := congrFun hv (i,b)
      rw [hard_active_action, mul_assoc] at h
      apply (mul_left_cancel₀ (a := (1 / 2 : ℂ)) (by norm_num))
      simpa [pcaSpherePrincipal] using h.symm
    · have hc' : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      have h := congrFun hv (i,!b)
      rw [hard_inactive_action] at h
      change _ = (1 / 2 : ℂ) * v (i,!b) at h
      have hzero : v (i,!b) = 0 := by
        by_contra hne
        exact inactive_eigenvalue_ne_half hd (mul_right_cancel₀ hne h)
      simp only [pcaSpherePrincipal, ite_eq_right hc, Pi.smul_apply, smul_eq_mul, mul_zero, hzero]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, pcaSpherePrincipal_eigenvector, smul_smul, smul_smul, mul_comm c]

/-- Below the principal line only zero and the flat-block eigenvalue
can occur. In particular the hard family has a uniform gap of one quarter. -/
theorem pcaSpherePrincipal_spectral_gap {d : ℕ} (hd : 2 ≤ d) (b : Bool) (z : PcaUnitSphere d)
    (lam : ℝ) (v : QState (Fin d × Bool)) (hv : v ≠ 0)
    (heig : hardPcaState b (pcaSphereProjector z) *ᵥ v = (lam : ℂ) • v) (hlam : lam ≠ 1 / 2) :
    lam + 1 / 4 ≤ 1 / 2 := by
  let w (i : Fin d) := v (i,b)
  let u (i : Fin d) := z.val i
  let a := Inner u w
  have hact : ((1 / 2 : ℂ) * a) • u = (lam : ℂ) • w := by
    funext i
    have h := congrFun heig (i,b)
    simpa only [hard_active_action, Pi.smul_apply, smul_eq_mul, w, u, a] using h
  have hn : Inner u u = 1 := sphere_inner_one z
  have ha := congrArg (Inner u) hact
  rw [inner_smul_right_complex, inner_smul_right_complex, hn, mul_one] at ha
  have hhalf : (((1 / 2 : ℝ) : ℂ)) = 1 / 2 := by norm_num
  have hlamc : (lam : ℂ) ≠ 1 / 2 := by
    rw [← hhalf]
    exact_mod_cast hlam
  have ha0 : a = 0 := by
    change (1 / 2 : ℂ) * a = (lam : ℂ) * a at ha
    by_contra hne
    exact hlamc (mul_right_cancel₀ hne ha).symm
  have hcases : lam = 0 ∨ lam = (1 / 2 : ℝ) * (d : ℝ)⁻¹ := by
    by_contra! hne
    obtain ⟨hn0, hnq⟩ := hne
    have hn0c : (lam : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hq : (((1 / 2 : ℝ) * (d : ℝ)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) * (d : ℂ)⁻¹ := by
      rw [Complex.ofReal_mul, hhalf, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hnqc : (lam : ℂ) ≠ (1 / 2 : ℂ) * (d : ℂ)⁻¹ := by
      rw [← hq]
      exact_mod_cast hnq
    apply hv
    funext p
    obtain ⟨i,c⟩ := p
    by_cases hc : c = b
    · subst c
      have h := congrFun hact i
      simp only [ha0, mul_zero, zero_mul, Pi.smul_apply, smul_eq_mul, w] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hn0c
    · have hc' : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      have h := congrFun heig (i,!b)
      simp only [hard_inactive_action, Pi.smul_apply, smul_eq_mul] at h
      by_contra hvi
      exact hnqc (mul_right_cancel₀ hvi h).symm
  rcases hcases with rfl | rfl
  · norm_num
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < d := by linarith
  have hi : (d : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hpos).2
    linarith
  linarith

/-- The first-register observable evaluated on the actual principal vector. -/
def pcaSpherePrincipalPrediction {d : ℕ} (b : Bool) (z : PcaUnitSphere d) : ℝ :=
  (Inner (pcaSpherePrincipal b z) (pcaFirstZ d *ᵥ pcaSpherePrincipal b z)).re

/-- The source observable has expectation exactly plus or minus one. -/
theorem pcaSpherePrincipalPrediction_eq {d : ℕ} (b : Bool) (z : PcaUnitSphere d) :
    pcaSpherePrincipalPrediction b z = if b then -1 else 1 := by
  unfold pcaSpherePrincipalPrediction
  rw [principal_inner]
  have h : (fun i => (pcaFirstZ d *ᵥ pcaSpherePrincipal b z) (i,b)) =
      (if b then (-1 : ℂ) else 1) • (fun i => z.val i) := by
    funext i
    rw [pcaFirstZ, block_action]
    cases b <;> simp [pcaSpherePrincipal, Matrix.neg_mulVec]
  rw [h, inner_smul_right_complex, sphere_inner_one, mul_one]
  cases b <;> norm_num

/-- Theorem 8's classical lower bound on the actual principal component
of the hard states (E1)–(E2), for finite adaptive single-copy measurements. -/
theorem pca_principal_prediction_haar_sample_bound {d t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 2 ≤ d) (score : (Fin t → O) → ℝ)
    (hscore : ∀ b z, (4 : ℝ) / 5 ≤ (A.sphereTranscript (by omega) b z).expect
      (fun x => if |score x - pcaSpherePrincipalPrediction b z| ≤ 1 / 4 then 1 else 0)) :
    (d : ℝ) * Real.log (10 / 7) ≤ (((t - 1 : ℕ) : ℝ)) ^ 2 := by
  refine pca_separated_prediction_haar_sample_bound A (by omega)
    pcaSpherePrincipalPrediction ?_ ?_ score hscore
  · intro z
    norm_num [pcaSpherePrincipalPrediction_eq]
  · intro z
    norm_num [pcaSpherePrincipalPrediction_eq]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
