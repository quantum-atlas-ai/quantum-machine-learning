module

public import QuantumMachineLearning.Papers.MassiveData26.BalancedHardPrior
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!

# Finite Yao lower bound and the hard prior of Lemma E.39

The finite minimax direction cited in equations (550)–(552) of
arXiv:2604.07639v2 follows by separating the convex set of mixed loss
vectors from the closed box of losses at most the forbidden threshold.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private def finiteProbabilityVectors (D : Type*) [Fintype D] : Set (D → ℝ) :=
  {w | (∀ d, 0 ≤ w d) ∧ ∑ d, w d = 1}

private theorem finiteProbabilityVectors_convex (D : Type*) [Fintype D] :
    Convex ℝ (finiteProbabilityVectors D) := by
  intro w hw z hz a b ha hb hab
  change (∀ d, 0 ≤ w d) ∧ _ at hw
  change (∀ d, 0 ≤ z d) ∧ _ at hz
  change (∀ d, 0 ≤ a * w d + b * z d) ∧ (∑ d, (a * w d + b * z d)) = 1
  refine ⟨fun d => add_nonneg (mul_nonneg ha (hw.1 d)) (mul_nonneg hb (hz.1 d)), ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw.2, hz.2, mul_one, mul_one]
  exact hab

private theorem finiteProbabilityVectors_compact (D : Type*) [Fintype D] :
    IsCompact (finiteProbabilityVectors D) := by
  have hset : finiteProbabilityVectors D =
      (⋂ d : D, {w : D → ℝ | 0 ≤ w d}) ∩ {w : D → ℝ | ∑ d, w d = 1} := by
    ext w
    simp [finiteProbabilityVectors]
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (fun _ : D => (0 : ℝ)))
    (b := fun _ => (1 : ℝ))) ?_ ?_
  · rw [hset]
    exact (isClosed_iInter fun d => isClosed_le continuous_const (continuous_apply d)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro w hw
    change (∀ d, 0 ≤ w d) ∧ _ at hw
    refine ⟨hw.1, fun d => ?_⟩
    rw [← hw.2]
    exact Finset.single_le_sum (fun e _ => hw.1 e) (Finset.mem_univ d)

private def mixedLoss {D X : Type*} [Fintype D] (loss : D → X → ℝ) :
    (D → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun w x := ∑ d, w d * loss d x
  map_add' w z := by ext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a w := by ext x; simp [Finset.mul_sum, mul_assoc]

/-- If each randomized strategy over a finite family fails the worst-case error
threshold, a single distribution makes every deterministic strategy exceed that
threshold in expectation. -/
theorem finite_yao_hard_prior {D X : Type*} [Fintype D] [Nonempty D] [Fintype X]
    (loss : D → X → ℝ) (threshold : ℝ)
    (hworst : ∀ weights : FinDist D, ∃ x, threshold < ∑ d, weights.prob d * loss d x) :
    ∃ μ : FinDist X, ∀ d, threshold < ∑ x, μ.prob x * loss d x := by
  classical
  let ceiling : X → ℝ := fun _ => threshold
  let mix := mixedLoss loss
  let feasible : Set (X → ℝ) := mix '' finiteProbabilityVectors D
  have hclosed : IsClosed (Set.Iic ceiling) := by
    have heq : Set.Iic ceiling = ⋂ x : X, {f : X → ℝ | f x ≤ threshold} := by
      ext f
      simp [ceiling, Pi.le_def]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_le (continuous_apply x) continuous_const
  have hdisj : Disjoint (Set.Iic ceiling) feasible := by
    refine Set.disjoint_left.mpr fun f hf hmem => ?_
    obtain ⟨w, hw, rfl⟩ := hmem
    obtain ⟨x, hx⟩ := hworst ⟨w, hw.1, hw.2⟩
    exact (not_lt_of_ge (hf x)) hx
  obtain ⟨f, u, v, hlo, huv, hhi⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic ceiling) hclosed ((finiteProbabilityVectors_convex D).linear_image mix)
    ((finiteProbabilityVectors_compact D).image mix.continuous_of_finiteDimensional) hdisj
  let coefficient (x : X) : ℝ := f (Pi.single x 1)
  have hf (z : X → ℝ) : f z = ∑ x, z x * coefficient x := by
    have hz : z = ∑ x, z x • Pi.single x (1 : ℝ) := by
      ext x
      simp [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hz]
    simp [coefficient, smul_eq_mul]
  have hceil := hlo ceiling (show ceiling ∈ Set.Iic ceiling from fun _ => le_rfl)
  have hnonneg (x : X) : 0 ≤ coefficient x := by
    by_contra! hneg
    let m := (u - f ceiling + 1) / (-coefficient x)
    have hm : 0 < m := div_pos (by linarith) (by linarith)
    have hprod := div_mul_cancel₀ (u - f ceiling + 1) (ne_of_gt (neg_pos.mpr hneg))
    have hmem : ceiling - m • Pi.single x (1 : ℝ) ∈ Set.Iic ceiling := by
      intro y
      change ceiling y - m * (Pi.single x 1 : X → ℝ) y ≤ ceiling y
      apply sub_le_self
      apply mul_nonneg hm.le
      by_cases h : y = x <;> simp [h]
    have hbound := hlo _ hmem
    rw [map_sub, map_smul] at hbound
    change f ceiling - m * coefficient x < u at hbound
    change m * (-coefficient x) = _ at hprod
    linarith
  have hvertex (d : D) : loss d ∈ feasible := by
    refine ⟨Pi.single d 1, ⟨fun e => ?_, by simp⟩, ?_⟩
    · by_cases h : e = d <;> simp [h]
    · ext x
      change (∑ e, (Pi.single d 1 : D → ℝ) e * loss e x) = loss d x
      simp [Pi.single_apply]
  let mass := ∑ x, coefficient x
  have hmass₀ : 0 ≤ mass := Finset.sum_nonneg fun x _ => hnonneg x
  have hmass : 0 < mass := by
    refine lt_of_le_of_ne hmass₀ ?_
    intro hz
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => hnonneg x)).mp hz.symm
    have hzero (z : X → ℝ) : f z = 0 := by
      rw [hf]
      exact Finset.sum_eq_zero fun x hx => by rw [hall x hx, mul_zero]
    have hvertex' := hhi _ (hvertex (Classical.ofNonempty : D))
    rw [hzero] at hceil hvertex'
    linarith
  refine ⟨⟨fun x => coefficient x / mass, fun x => div_nonneg (hnonneg x) hmass.le, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, div_self hmass.ne']
  · intro d
    have hd := hhi _ (hvertex d)
    have hceil_eq : f ceiling = threshold * mass := by rw [hf, Finset.mul_sum]
    have h := hceil.trans (huv.trans hd)
    rw [hceil_eq, hf] at h
    calc
      threshold < (∑ x, loss d x * coefficient x) / mass := (lt_div_iff₀ hmass).mpr h
      _ = ∑ x, (coefficient x / mass) * loss d x := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring

/-- The classical distributional step of E.39 follows from the worst-case
query bound once the allowed maps are the outputs of the budgeted trees. -/
theorem balanced_hard_prior_of_worstCase {X R : Type*} [Fintype X] [Fintype R]
    (label : X → Bool) (allowed : Set (X → Bool))
    (hconst : ∀ γ, (fun _ => γ) ∈ allowed)
    (hworst : ∀ weights : FinDist (↥allowed), ∃ x,
      (5 : ℝ) / 12 < ∑ d, weights.prob d * (if d.val x ≠ label x then 1 else 0)) :
    ∃ p : Bool → FinDist X,
      (∀ γ x, (p γ).prob x ≠ 0 → label x = γ) ∧
      ∀ (seed : FinDist R) (guess : R → X → Bool), (∀ r, guess r ∈ allowed) →
        (1 : ℝ) / 3 <
          (randomDecisionError (p false) label seed guess +
            randomDecisionError (p true) label seed guess) / 2 := by
  have hnonempty : Nonempty (↥allowed) := ⟨⟨_, hconst false⟩⟩
  obtain ⟨μ, hμ⟩ := finite_yao_hard_prior
    (fun (d : ↥allowed) x => if d.val x ≠ label x then (1 : ℝ) else 0) (5 / 12) hworst
  obtain ⟨p, hsupport, herror⟩ := balanced_hard_prior (R := R) μ label allowed hconst
    (fun d h => (hμ ⟨d, h⟩).le)
  exact ⟨p, fun γ x hx => (hsupport γ x hx).2, herror⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
