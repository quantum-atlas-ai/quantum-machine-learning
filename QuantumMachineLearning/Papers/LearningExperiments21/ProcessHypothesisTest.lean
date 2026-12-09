module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessProductDistance
public import QuantumMachineLearning.Papers.ImprovedQuantumData20.HypothesisCompatibility
import Mathlib.Tactic.Linarith

/-!
# The gap in the process-learning hypothesis tests

For the fixed input record in Appendix F.3.b of arXiv:2112.00778v1,
each process candidate predicts a mixed product state. A good candidate
and the candidates with large mean output error have separated acceptance
probabilities for the actual copy-block compatibility measurements.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open QuantumMachineLearning.Papers.ImprovedQuantumData20

noncomputable section
@[expose] public section

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K]

/-- For a fixed input record, actual compatibility measurements have acceptance
at least 9/10 for the close candidate and at most 3/5 for each candidate
with large average trace-distance error. Each test uses the same number
of copies of the mixed product state. -/
theorem process_product_hypothesis_gap {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ρ : Fin m → MState I) (σ : K → Fin m → MState I) (good : K)
    (hgood : ∑ i, TrDistance (ρ i) (σ good i) ≤ 1 / 512)
    {ε : ℝ} (hε : 0 ≤ ε) (hmε : 2 ≤ (m : ℝ) * ε ^ 2)
    (hnK : 128 * Real.log (20 * (Fintype.card K : ℝ)) ≤ (n : ℝ)) :
    let actual := MState.piProd ρ
    let candidates := fun k => MState.piProd (σ k)
    (9 / 10 : ℝ) ≤ hypothesisBorn (actual.npow n)
      (hypothesisCompatibility candidates good n (1 / 4)) ∧
      ∀ k, ε ≤ (∑ i, TrDistance (ρ i) (σ k i)) / (m : ℝ) →
        hypothesisBorn (actual.npow n) (hypothesisCompatibility candidates k n (1 / 4)) ≤ 3 / 5 := by
  dsimp only
  let actual := MState.piProd ρ
  let candidates := fun k => MState.piProd (σ k)
  let tail := Real.exp (-(n : ℝ) * (1 / 8 : ℝ) ^ 2 / 2)
  have hcard : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    have : Nonempty K := ⟨good⟩
    exact_mod_cast Fintype.card_pos
  have htail : tail ≤ (20 * (Fintype.card K : ℝ))⁻¹ := by
    have hpos : (0 : ℝ) < 20 * (Fintype.card K : ℝ) := by linarith
    have hlog : -(n : ℝ) * (1 / 8 : ℝ) ^ 2 / 2 ≤ -Real.log (20 * (Fintype.card K : ℝ)) := by
      norm_num
      linarith
    exact (Real.exp_le_exp.mpr hlog).trans_eq (by rw [Real.exp_neg, Real.exp_log hpos])
  have hbudget : (Fintype.card K : ℝ) * (2 * tail) ≤ 1 / 10 := by
    have hpos : (0 : ℝ) < 20 * (Fintype.card K : ℝ) := by linarith
    have hmul : tail * (20 * (Fintype.card K : ℝ)) ≤ 1 :=
      (le_div_iff₀ hpos).mp (by simpa only [one_div] using htail)
    linarith only [hmul]
  have hnear : TrDistance actual (candidates good) ≤ 1 / 16 := by
    refine (process_product_traceDistance_upper ρ (σ good)).trans ?_
    have hs : Real.sqrt (2 * (1 / 512 : ℝ)) = 1 / 16 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hgood (by norm_num))).trans_eq hs
  constructor
  · have hscore := (hypothesisScore_le_distance actual candidates good).trans hnear
    have h := hypothesisCompatibility_high actual candidates good hn
      (tolerance := 1 / 4) (u := 1 / 8) (by norm_num) (by linarith)
    exact (by linarith only [hbudget] : (9 / 10 : ℝ) ≤ 1 - Fintype.card K * (2 * tail)).trans h
  · intro k hfar
    have hd := process_product_traceDistance_lower hm ρ (σ k) hε hfar
    have hexp : Real.exp (-(m : ℝ) * ε ^ 2 / 2) ≤ 1 / 2 := by
      refine (Real.exp_le_exp.mpr (show -(m : ℝ) * ε ^ 2 / 2 ≤ -1 by linarith)).trans ?_
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
    have hs := distance_le_hypothesisScore actual candidates good k
    have h := hypothesisCompatibility_low actual candidates k hn
      (tolerance := 1 / 4) (u := 1 / 8) (by norm_num) (by
        change 1 - Real.exp (-(m : ℝ) * ε ^ 2 / 2) ≤ TrDistance actual (candidates k) at hd
        linarith)
    have htail' : tail ≤ 1 / 10 := by
      have h := mul_le_mul_of_nonneg_right hcard (show 0 ≤ tail from Real.exp_nonneg _)
      linarith only [h, hbudget]
    exact h.trans (by change (1 / 2 : ℝ) + tail ≤ 3 / 5; linarith)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
