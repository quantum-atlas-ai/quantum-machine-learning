module

public import QuantumMachineLearning.Papers.ImprovedQuantumData20.HypothesisComparison
public import QuantumInfo.ForMathlib.HermitianMat.LogExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Offline threshold decision by the resolvent of a sum of effects

Appendix A of arXiv:2011.10908v1 tests whether any member of a finite
family accepts. Here a binary POVM uses the effect 1 - (1 + S)⁻¹,
where S is the sum of the selected effects. Its Born weight is at most
the sum of the individual weights and at least half of each individual
weight. This version requires the selected family before measurement.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.ImprovedQuantumData20

open scoped RealInnerProductSpace ComplexOrder

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The resolvent effect of a positive sum of proposed tests. -/
def thresholdDecisionEffect (S : HermitianMat I ℂ) : HermitianMat I ℂ :=
  1 - (1 + S)⁻¹

omit [Fintype I] in
private theorem one_add_posDef (S : HermitianMat I ℂ) (hS : 0 ≤ S) :
    (1 + S).mat.PosDef :=
  Matrix.PosDef.one.add_posSemidef (HermitianMat.zero_le_iff.mp hS)

/-- The decision effect increases with the sum of the tests. -/
theorem thresholdDecisionEffect_mono {S T : HermitianMat I ℂ} (hS : 0 ≤ S) (hST : S ≤ T) :
    thresholdDecisionEffect S ≤ thresholdDecisionEffect T :=
  sub_le_sub_left (HermitianMat.inv_antitone (one_add_posDef S hS) (add_le_add_right hST 1)) 1

private theorem thresholdDecisionEffect_cfc (S : HermitianMat I ℂ) (hS : 0 ≤ S) :
    thresholdDecisionEffect S = S.cfc (fun t => 1 - (1 + t)⁻¹) := by
  have hshift : S.cfc (fun t => 1 + t) = 1 + S := by
    rw [HermitianMat.cfc_add_apply, HermitianMat.cfc_const, HermitianMat.cfc_id', one_smul]
  have hne (i : I) : 1 + S.H.eigenvalues i ≠ 0 := by
    have hi := ((HermitianMat.zero_le_iff.mp hS).eigenvalues_nonneg i)
    linarith
  unfold thresholdDecisionEffect
  rw [← hshift, HermitianMat.inv_cfc_eq_cfc_inv _ hne, HermitianMat.cfc_sub_apply,
    HermitianMat.cfc_const, one_smul]

private theorem scalarDecision (t : ℝ) (ht : 0 ≤ t) : 1 - (1 + t)⁻¹ = t / (1 + t) := by
  field_simp [show 1 + t ≠ 0 by linarith]; ring

/-- A positive sum yields a valid binary effect. -/
theorem thresholdDecisionEffect_valid (S : HermitianMat I ℂ) (hS : 0 ≤ S) :
    0 ≤ thresholdDecisionEffect S ∧ thresholdDecisionEffect S ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [thresholdDecisionEffect_cfc S hS]
    apply HermitianMat.cfc_nonneg_of_nonneg hS
    intro x hx
    rw [scalarDecision x hx]
    exact div_nonneg hx (by linarith)
  · unfold thresholdDecisionEffect
    apply sub_le_self
    exact HermitianMat.zero_le_iff.mpr (one_add_posDef S hS).inv.posSemidef

/-- The decision effect is bounded above by the sum it tests. -/
theorem thresholdDecisionEffect_le_sum (S : HermitianMat I ℂ) (hS : 0 ≤ S) :
    thresholdDecisionEffect S ≤ S := by
  rw [thresholdDecisionEffect_cfc S hS, ← sub_nonneg]
  have h :
      S - S.cfc (fun t => 1 - (1 + t)⁻¹) =
        S.cfc (fun t => t - (1 - (1 + t)⁻¹)) := by
    rw [HermitianMat.cfc_sub_apply (f := fun t => t) (g := fun t => 1 - (1 + t)⁻¹),
      HermitianMat.cfc_id']
  rw [h]
  apply HermitianMat.cfc_nonneg_of_nonneg hS
  intro x hx
  rw [scalarDecision x hx]
  apply sub_nonneg.mpr
  exact (div_le_iff₀ (by linarith : 0 < 1 + x)).mpr (by nlinarith [mul_self_nonneg x])

/-- On a single effect, the resolvent retains at least half its weight. -/
theorem half_le_thresholdDecisionEffect (E : HermitianMat I ℂ) (hE : 0 ≤ E) (hE₁ : E ≤ 1) :
    (1 / 2 : ℝ) • E ≤ thresholdDecisionEffect E := by
  have htop : 0 ≤ E.cfc (fun t => 1 - t) := by
    rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_id', one_smul]
    exact sub_nonneg.mpr hE₁
  rw [thresholdDecisionEffect_cfc E hE, ← sub_nonneg, ← HermitianMat.cfc_const_mul_id,
    ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
  intro i
  let x := E.H.eigenvalues i
  have hx : 0 ≤ x := (HermitianMat.zero_le_iff.mp hE).eigenvalues_nonneg i
  have hx₁ : x ≤ 1 := sub_nonneg.mp ((HermitianMat.cfc_nonneg_iff E _).mp htop i)
  change 0 ≤ 1 - (1 + x)⁻¹ - (1 / 2) * x
  rw [scalarDecision x hx]
  apply sub_nonneg.mpr
  apply (le_div_iff₀ (by linarith : 0 < 1 + x)).mpr
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx₁)]

/-- Scaling the sum amplifies the lower bound on the accepted weight of an individual effect. -/
theorem scaled_le_thresholdDecisionEffect (E : HermitianMat I ℂ) (hE : 0 ≤ E) (hE₁ : E ≤ 1)
    {c : ℝ} (hc : 0 ≤ c) :
    (c / (1 + c)) • E ≤ thresholdDecisionEffect (c • E) := by
  have htop : 0 ≤ E.cfc (fun t => 1 - t) := by
    rw [HermitianMat.cfc_sub_apply, HermitianMat.cfc_const, HermitianMat.cfc_id', one_smul]
    exact sub_nonneg.mpr hE₁
  have hR : thresholdDecisionEffect (c • E) = E.cfc (fun x => 1 - (1 + c * x)⁻¹) := by
    rw [thresholdDecisionEffect_cfc _ (smul_nonneg hc hE), ← HermitianMat.cfc_const_mul_id E c,
      ← HermitianMat.cfc_comp_apply]
  rw [hR, ← sub_nonneg, ← HermitianMat.cfc_const_mul_id E (c / (1 + c)),
    ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
  intro i
  let x := E.H.eigenvalues i
  have hx : 0 ≤ x := (HermitianMat.zero_le_iff.mp hE).eigenvalues_nonneg i
  have hx₁ : x ≤ 1 := sub_nonneg.mp ((HermitianMat.cfc_nonneg_iff E _).mp htop i)
  have hcx := mul_nonneg hc hx
  change 0 ≤ 1 - (1 + c * x)⁻¹ - (c / (1 + c)) * x
  rw [scalarDecision (c * x) hcx]
  apply sub_nonneg.mpr
  have hle : 1 + c * x ≤ 1 + c := by nlinarith [mul_nonneg hc (sub_nonneg.mpr hx₁)]
  calc
    c / (1 + c) * x = (c * x) / (1 + c) := div_mul_eq_mul_div _ _ _
    _ ≤ _ := div_le_div_of_nonneg_left hcx (by linarith) hle

/-- A single actual POVM detects any high-acceptance test while bounding
its false acceptance by the sum of the original acceptance weights. -/
theorem thresholdDecision_measure {K : Type} (s : Finset K) (E : K → HermitianMat I ℂ)
    (hE : ∀ j ∈ s, 0 ≤ E j) (hE₁ : ∀ j ∈ s, E j ≤ 1) :
    ∃ M : POVM Bool I, ∀ ρ : MState I,
      ((M.measure ρ) true : ℝ) ≤ ∑ j ∈ s, hypothesisBorn ρ (E j) ∧
      ∀ j ∈ s, (1 / 2 : ℝ) * hypothesisBorn ρ (E j) ≤ ((M.measure ρ) true : ℝ) := by
  classical
  let S := ∑ j ∈ s, E j
  have hS : 0 ≤ S := Finset.sum_nonneg hE
  have hR := thresholdDecisionEffect_valid S hS
  refine ⟨hypothesisBinaryMeasurement _ hR.1 hR.2, fun ρ => ?_⟩
  simp only [hypothesisBinaryMeasurement_true]
  constructor
  · exact (hypothesisBorn_mono ρ (thresholdDecisionEffect_le_sum S hS)).trans_eq
      (hypothesisBorn_finset_sum ρ s E)
  · intro j hj
    have hjs : E j ≤ S := Finset.single_le_sum hE hj
    have h := (half_le_thresholdDecisionEffect (E j) (hE j hj) (hE₁ j hj)).trans
      (thresholdDecisionEffect_mono (hE j hj) hjs)
    simpa only [hypothesisBorn, HermitianMat.inner_smul_left] using hypothesisBorn_mono ρ h

end
end
end QuantumMachineLearning.Papers.ImprovedQuantumData20
