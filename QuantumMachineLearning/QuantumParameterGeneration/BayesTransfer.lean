module

public import QuantumMachineLearning.QuantumParameterGeneration.Moments

/-!
# Common-source binary prediction risk

`qPlus` and `qMinus` are the actual joint masses of label and observation.
A prediction mean in [-1,1] specifies a randomized binary classifier.
The proxy can be any signed function, including a truncated moment sketch;
it need not be a probability law. Algebraic identities are separated from
the nonnegativity and normalization assumptions needed for probability.
These interfaces do not formalize sampling concentration or generator cost.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace Qatlib.QuantumParameterGeneration.BayesTransfer

noncomputable section
variable {Y : Type*} [Fintype Y]

def accuracy (qPlus qMinus h : Y → ℝ) : ℝ :=
  ∑ y, ((1 + h y) / 2 * qPlus y + (1 - h y) / 2 * qMinus y)

def optimalAccuracy (qPlus qMinus : Y → ℝ) : ℝ :=
  ∑ y, max (qPlus y) (qMinus y)

def excessRisk (qPlus qMinus h : Y → ℝ) : ℝ :=
  optimalAccuracy qPlus qMinus - accuracy qPlus qMinus h

private theorem max_signed (a b : ℝ) : max a b = (a + b + |a - b|) / 2 := by
  rcases le_total b a with h | h
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring

/-- Actual randomized-classifier correctness, under a normalized joint law. -/
theorem accuracy_formula (qPlus qMinus h : Y → ℝ)
    (hmass : ∑ y, (qPlus y + qMinus y) = 1) :
    accuracy qPlus qMinus h = 1 / 2 + (∑ y, h y * (qPlus y - qMinus y)) / 2 := by
  have hsplit : accuracy qPlus qMinus h =
      (∑ y, (qPlus y + qMinus y)) / 2 + (∑ y, h y * (qPlus y - qMinus y)) / 2 := by
    unfold accuracy
    calc
      _ = ∑ y, ((qPlus y + qMinus y) / 2 + h y * (qPlus y - qMinus y) / 2) :=
        Finset.sum_congr rfl (fun y _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  simpa only [hmass] using hsplit

/-- Bayes correctness is obtained by selecting the larger label joint mass. -/
theorem optimalAccuracy_formula (qPlus qMinus : Y → ℝ)
    (hmass : ∑ y, (qPlus y + qMinus y) = 1) :
    optimalAccuracy qPlus qMinus = 1 / 2 + (∑ y, |qPlus y - qMinus y|) / 2 := by
  unfold optimalAccuracy
  calc
    _ = ∑ y, ((qPlus y + qMinus y) / 2 + |qPlus y - qMinus y| / 2) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [max_signed]
      ring
    _ = (∑ y, (qPlus y + qMinus y)) / 2 + (∑ y, |qPlus y - qMinus y|) / 2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    _ = _ := by rw [hmass]

/-- Exact common-source excess risk; no normalization is needed for this identity. -/
theorem excessRisk_formula (qPlus qMinus h : Y → ℝ) :
    excessRisk qPlus qMinus h =
      (∑ y, (|qPlus y - qMinus y| - h y * (qPlus y - qMinus y))) / 2 := by
  unfold excessRisk optimalAccuracy accuracy
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ y, (|qPlus y - qMinus y| - h y * (qPlus y - qMinus y)) / 2 := by
      apply Finset.sum_congr rfl
      intro y _
      rw [max_signed]
      ring
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem weighted_le_abs (h x : ℝ) (hh : |h| ≤ 1) : h * x ≤ |x| := by
  calc
    h * x ≤ |h * x| := le_abs_self _
    _ = |h| * |x| := abs_mul _ _
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ = |x| := one_mul _

/-- Bayes correctness dominates every valid randomized classifier. -/
theorem excessRisk_nonneg (qPlus qMinus h : Y → ℝ) (hh : ∀ y, |h y| ≤ 1) :
    0 ≤ excessRisk qPlus qMinus h := by
  rw [excessRisk_formula]
  exact div_nonneg (Finset.sum_nonneg (fun y _ => sub_nonneg.mpr
    (weighted_le_abs (h y) (qPlus y - qMinus y) (hh y)))) (by norm_num)

private theorem pointwise_proxy_bound (a v h : ℝ) (hh : |h| ≤ 1) :
    |a| - h * a ≤ 2 * |a - v| + (|v| - h * v) := by
  have htri : |a| ≤ |a - v| + |v| := by
    simpa only [sub_add_cancel] using abs_add_le (a - v) v
  have hmul := weighted_le_abs h (v - a) hh
  rw [abs_sub_comm v a] at hmul
  nlinarith

/-- Arbitrary proxy and classifier: retain the proxy suboptimality term. -/
theorem excessRisk_le_approx_proxy (qPlus qMinus v h : Y → ℝ)
    (hh : ∀ y, |h y| ≤ 1) :
    excessRisk qPlus qMinus h ≤
      (∑ y, |qPlus y - qMinus y - v y|) + (∑ y, (|v y| - h y * v y)) / 2 := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun y _ =>
    pointwise_proxy_bound (qPlus y - qMinus y) (v y) (h y) (hh y))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [excessRisk_formula]
  linarith

/-- A classifier optimal for its signed proxy has L1-controlled target regret. -/
theorem excessRisk_le_proxy (qPlus qMinus v h : Y → ℝ)
    (hh : ∀ y, |h y| ≤ 1) (hopt : ∀ y, h y * v y = |v y|) :
    excessRisk qPlus qMinus h ≤ ∑ y, |qPlus y - qMinus y - v y| := by
  have h := excessRisk_le_approx_proxy qPlus qMinus v h hh
  simpa only [hopt, sub_self, Finset.sum_const_zero, zero_div, add_zero] using h

/-- Deterministic Bayes decision, choosing +1 at an exact zero. -/
def signRule (v : Y → ℝ) (y : Y) : ℝ := if 0 ≤ v y then 1 else -1

omit [Fintype Y] in
theorem signRule_abs_le_one (v : Y → ℝ) (y : Y) : |signRule v y| ≤ 1 := by
  unfold signRule
  split_ifs <;> norm_num

omit [Fintype Y] in
theorem signRule_mul (v : Y → ℝ) (y : Y) : signRule v y * v y = |v y| := by
  unfold signRule
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

/-- Concrete proxy decisions, including observations of zero proxy mass. -/
theorem signRule_excessRisk_le (qPlus qMinus v : Y → ℝ) :
    excessRisk qPlus qMinus (signRule v) ≤ ∑ y, |qPlus y - qMinus y - v y| :=
  excessRisk_le_proxy qPlus qMinus v (signRule v)
    (signRule_abs_le_one v) (signRule_mul v)

/-- The displayed Bayes optimum is attained by an actual classifier. -/
theorem optimalAccuracy_attained (qPlus qMinus : Y → ℝ) :
    accuracy qPlus qMinus (signRule (fun y => qPlus y - qMinus y)) =
      optimalAccuracy qPlus qMinus := by
  have hz : excessRisk qPlus qMinus (signRule (fun y => qPlus y - qMinus y)) = 0 := by
    rw [excessRisk_formula]
    simp only [signRule_mul, sub_self, Finset.sum_const_zero, zero_div]
  unfold excessRisk at hz
  linarith

/-- The classifier expression is a probability for a valid binary joint law. -/
theorem accuracy_bounds (qPlus qMinus h : Y → ℝ)
    (hp : ∀ y, 0 ≤ qPlus y) (hm : ∀ y, 0 ≤ qMinus y)
    (hmass : ∑ y, (qPlus y + qMinus y) = 1) (hh : ∀ y, |h y| ≤ 1) :
    0 ≤ accuracy qPlus qMinus h ∧ accuracy qPlus qMinus h ≤ 1 := by
  have hlo : 0 ≤ accuracy qPlus qMinus h := by
    apply Finset.sum_nonneg
    intro y _
    have hb := abs_le.mp (hh y)
    apply add_nonneg
    · exact mul_nonneg (by linarith [hb.1]) (hp y)
    · exact mul_nonneg (by linarith [hb.2]) (hm y)
  have hbayes : optimalAccuracy qPlus qMinus ≤ 1 := by
    calc
      optimalAccuracy qPlus qMinus ≤ ∑ y, (qPlus y + qMinus y) := by
        apply Finset.sum_le_sum
        intro y _
        exact max_le (by linarith [hm y]) (by linarith [hp y])
      _ = 1 := hmass
  have hregret := excessRisk_nonneg qPlus qMinus h hh
  unfold excessRisk at hregret
  exact ⟨hlo, by linarith⟩

end
end Qatlib.QuantumParameterGeneration.BayesTransfer
