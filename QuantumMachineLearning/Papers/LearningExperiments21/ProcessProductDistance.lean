module

public import Qatlib.Concepts.MixedFidelity.FidelityMetric.QuantumCopies
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation of process outputs on a product of sampled inputs

Appendix F.3.b of arXiv:2112.00778v1 distinguishes product outputs whose
mean componentwise trace distance is large. This module uses the actual
Physlib product state and locked Fuchs–van de Graaf theorems. The
exponential form follows by bounding root fidelity on each factor.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Concepts.MixedFidelity.FidelityMetric
open scoped BigOperators

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem piProd_succ_relabel {m : ℕ} (ρ : Fin (m + 1) → MState I) :
    (MState.piProd ρ).relabel (Fin.consEquiv (fun _ : Fin (m + 1) => I)) =
      (ρ 0).prod (MState.piProd fun i => ρ i.succ) := by
  ext x y
  change (∏ i : Fin (m + 1), (ρ i).m ((Fin.consEquiv (fun _ : Fin (m + 1) => I)) x i)
    ((Fin.consEquiv (fun _ : Fin (m + 1) => I)) y i)) =
      (ρ 0).m x.1 y.1 * ∏ i : Fin m, (ρ i.succ).m (x.2 i) (y.2 i)
  simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- Root fidelity tensorizes for heterogeneous states in the same
finite-dimensional register. -/
theorem fidelity_piProd_fin {m : ℕ} (ρ σ : Fin m → MState I) :
    MState.fidelity (MState.piProd ρ) (MState.piProd σ) = ∏ i, MState.fidelity (ρ i) (σ i) := by
  induction m with
  | zero =>
    have h : MState.piProd ρ = MState.piProd σ := by
      ext x y
      change (∏ i : Fin 0, (ρ i).m (x i) (y i)) = ∏ i : Fin 0, (σ i).m (x i) (y i)
      simp
    simp [h, MState.fidelity_self_eq_one]
  | succ m ih =>
    rw [← fidelity_relabel _ _ (Fin.consEquiv (fun _ : Fin (m + 1) => I)),
      piProd_succ_relabel, piProd_succ_relabel, fidelity_prod, ih, Fin.prod_univ_succ]

private theorem fidelity_scalar_bound {F d : ℝ} (hF : 0 ≤ F) (hF₁ : F ≤ 1)
    (hd : 0 ≤ d) (hdist : d ≤ Real.sqrt (1 - F ^ 2)) : F ≤ Real.exp (-d ^ 2 / 2) := by
  have hF2 : F ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hF hF₁ 2
  have hsq := pow_le_pow_left₀ hd hdist 2
  rw [Real.sq_sqrt (sub_nonneg.mpr hF2)] at hsq
  have hexp : (Real.exp (-d ^ 2 / 2)) ^ 2 = Real.exp (-d ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hfinal : F ^ 2 ≤ (Real.exp (-d ^ 2 / 2)) ^ 2 := by
    rw [hexp]
    exact (by linarith only [hsq] : F ^ 2 ≤ -d ^ 2 + 1).trans (Real.add_one_le_exp _)
  exact (sq_le_sq₀ hF (Real.exp_nonneg _)).mp hfinal

private theorem product_root_fidelity_of_mean {m : ℕ} (hm : 0 < m)
    (f d : Fin m → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (havg : ε ≤ (∑ i, d i) / (m : ℝ)) (hF : ∀ i, 0 ≤ f i)
    (hfd : ∀ i, f i ≤ Real.exp (-d i ^ 2 / 2)) :
    (∏ i, f i) ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 2) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmean : ε * (m : ℝ) ≤ ∑ i, d i := (le_div_iff₀ hmpos).mp havg
  have hsq := pow_le_pow_left₀ (mul_nonneg hε hmpos.le) hmean 2
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) Finset.univ (fun _ : Fin m => 1) d
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hCS
  have hsum : (m : ℝ) * ε ^ 2 ≤ ∑ i, d i ^ 2 := by
    apply le_of_mul_le_mul_left ?_ hmpos
    nlinarith [hsq.trans hCS]
  calc
    _ ≤ ∏ i, Real.exp (-d i ^ 2 / 2) := by
      exact Finset.prod_le_prod₀ (fun i _ => hF i) (fun i _ => hfd i)
    _ = Real.exp (-(∑ i, d i ^ 2) / 2) := by
      rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem fidelity_le_exp_traceDistance (ρ σ : MState I) :
    MState.fidelity ρ σ ≤ Real.exp (-(TrDistance ρ σ ^ 2) / 2) := by
  have hd : 0 ≤ TrDistance ρ σ := by
    unfold TrDistance
    exact mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)
  exact fidelity_scalar_bound (MState.fidelity_ge_zero ρ σ) (MState.fidelity_le_one ρ σ) hd
    (trDistance_le_sqrt_one_sub_fidelity_sq ρ σ)

private theorem product_traceDistance_of_fidelity {m : ℕ} (ρ σ : Fin m → MState I) {bound : ℝ}
    (h : (∏ i, MState.fidelity (ρ i) (σ i)) ≤ bound) :
    1 - bound ≤ TrDistance (MState.piProd ρ) (MState.piProd σ) := by
  have hf : MState.fidelity (MState.piProd ρ) (MState.piProd σ) ≤ bound := by
    rw [fidelity_piProd_fin]
    exact h
  have htrace := one_sub_fidelity_le_trDistance (MState.piProd ρ) (MState.piProd σ)
  exact (sub_le_sub_left hf 1).trans htrace

/-- If the mean componentwise trace distance is at least ε in the
half-trace-norm convention, the product trace distance is at least
1 - exp(-m ε²/2). This is the exponential form of the F.3.b separation. -/
theorem process_product_traceDistance_lower {m : ℕ} (hm : 0 < m)
    (ρ σ : Fin m → MState I) {ε : ℝ} (hε : 0 ≤ ε)
    (havg : ε ≤ (∑ i, TrDistance (ρ i) (σ i)) / (m : ℝ)) :
    1 - Real.exp (-(m : ℝ) * ε ^ 2 / 2) ≤ TrDistance (MState.piProd ρ) (MState.piProd σ) := by
  apply product_traceDistance_of_fidelity ρ σ
  exact product_root_fidelity_of_mean hm
    (fun i => MState.fidelity (ρ i) (σ i)) (fun i => TrDistance (ρ i) (σ i))
    hε havg (fun i => MState.fidelity_ge_zero (ρ i) (σ i))
    (fun i => fidelity_le_exp_traceDistance (ρ i) (σ i))

private theorem one_sub_prod_le_sum {m : ℕ} (f : Fin m → ℝ)
    (hlo : ∀ i, 0 ≤ f i) (hhi : ∀ i, f i ≤ 1) :
    1 - ∏ i, f i ≤ ∑ i, (1 - f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hprod : (∏ i : Fin m, f i.succ) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => hlo i.succ) (fun i _ => hhi i.succ)
    calc
      _ = (1 - f 0) + f 0 * (1 - ∏ i : Fin m, f i.succ) := by ring
      _ ≤ (1 - f 0) + (1 - ∏ i : Fin m, f i.succ) := by
        exact add_le_add le_rfl (mul_le_of_le_one_left (sub_nonneg.mpr hprod) (hhi 0))
      _ ≤ _ := add_le_add le_rfl (ih (fun i => f i.succ) (fun i => hlo i.succ) (fun i => hhi i.succ))

/-- Small trace-distance errors on each sampled output imply a close
product candidate for the F.3.b hypothesis selection step. -/
theorem process_product_traceDistance_upper {m : ℕ} (ρ σ : Fin m → MState I) :
    TrDistance (MState.piProd ρ) (MState.piProd σ) ≤
      Real.sqrt (2 * ∑ i, TrDistance (ρ i) (σ i)) := by
  let F := MState.fidelity (MState.piProd ρ) (MState.piProd σ)
  have hF : F ≤ 1 := MState.fidelity_le_one _ _
  have hbound : 1 - F ≤ ∑ i, TrDistance (ρ i) (σ i) := by
    change 1 - MState.fidelity (MState.piProd ρ) (MState.piProd σ) ≤ _
    rw [fidelity_piProd_fin]
    exact (one_sub_prod_le_sum (fun i => MState.fidelity (ρ i) (σ i))
      (fun i => MState.fidelity_ge_zero (ρ i) (σ i))
      (fun i => MState.fidelity_le_one (ρ i) (σ i))).trans
        (Finset.sum_le_sum fun i _ => one_sub_fidelity_le_trDistance (ρ i) (σ i))
  have hsq : 1 - F ^ 2 ≤ 2 * ∑ i, TrDistance (ρ i) (σ i) := by
    calc
      _ = (1 - F) * (1 + F) := by ring
      _ ≤ (1 - F) * 2 := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hF)
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_right hbound (by norm_num)
  exact (trDistance_le_sqrt_one_sub_fidelity_sq (MState.piProd ρ) (MState.piProd σ)).trans
    (Real.sqrt_le_sqrt hsq)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
