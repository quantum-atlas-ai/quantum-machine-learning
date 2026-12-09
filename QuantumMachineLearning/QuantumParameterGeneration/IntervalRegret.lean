module

public import QuantumMachineLearning.QuantumParameterGeneration.BayesTransfer

/-!
# Exact coordinate-box certificates for common-source prediction

A signed mass known only to lie in an interval has an endpoint-exact regret
bound. The minimax randomized rule is optimal for that interval, not for an
unknown true source. These results are deterministic consumers of supplied
intervals; no sampling coverage or empirical Bernstein theorem is assumed proved.
-/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace Qatlib.QuantumParameterGeneration.BayesTransfer

noncomputable section

def pointLoss (a h : ℝ) : ℝ := (|a| - h * a) / 2

def boxLoss (l u h : ℝ) : ℝ := max (pointLoss l h) (pointLoss u h)

def intervalRule (l u : ℝ) : ℝ :=
  if 0 ≤ l then 1 else if u ≤ 0 then -1 else (u + l) / (u - l)

def intervalValue (l u : ℝ) : ℝ :=
  if 0 ≤ l then 0 else if u ≤ 0 then 0 else -l * u / (u - l)

/-- Every legal randomized decision has nonnegative pointwise regret. -/
theorem pointLoss_nonneg (a h : ℝ) (hh : |h| ≤ 1) : 0 ≤ pointLoss a h := by
  have hb := abs_le.mp hh
  unfold pointLoss
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb.2)]
  · rw [abs_of_nonpos ha]
    nlinarith [mul_nonneg (neg_nonneg.mpr ha) (by linarith : 0 ≤ 1 + h)]

/-- The endpoint maximum bounds every signed mass in the supplied interval. -/
theorem pointLoss_le_boxLoss (l u a h : ℝ)
    (hla : l ≤ a) (hau : a ≤ u) (hh : |h| ≤ 1) :
    pointLoss a h ≤ boxLoss l u h := by
  have hb := abs_le.mp hh
  rcases le_total 0 a with ha | ha
  · have hu : 0 ≤ u := le_trans ha hau
    have hc : pointLoss a h ≤ pointLoss u h := by
      simp only [pointLoss, abs_of_nonneg ha, abs_of_nonneg hu]
      nlinarith [mul_nonneg (sub_nonneg.mpr hau) (sub_nonneg.mpr hb.2)]
    exact hc.trans (le_max_right _ _)
  · have hl : l ≤ 0 := le_trans hla ha
    have hc : pointLoss a h ≤ pointLoss l h := by
      simp only [pointLoss, abs_of_nonpos ha, abs_of_nonpos hl]
      nlinarith [mul_nonneg (sub_nonneg.mpr hla) (by linarith : 0 ≤ 1 + h)]
    exact hc.trans (le_max_left _ _)

/-- A real endpoint always attains the box value, even for a degenerate interval. -/
theorem boxLoss_attained (l u h : ℝ) (hlu : l ≤ u) :
    ∃ a : ℝ, l ≤ a ∧ a ≤ u ∧ pointLoss a h = boxLoss l u h := by
  rcases le_total (pointLoss l h) (pointLoss u h) with hc | hc
  · exact ⟨u, hlu, le_rfl, (max_eq_right hc).symm⟩
  · exact ⟨l, le_rfl, hlu, (max_eq_left hc).symm⟩

/-- The minimax rule is a valid prediction mean. -/
theorem intervalRule_abs_le_one (l u : ℝ) :
    |intervalRule l u| ≤ 1 := by
  unfold intervalRule
  split_ifs with hl hu
  · norm_num
  · norm_num
  · have hl0 : l < 0 := lt_of_not_ge hl
    have hu0 : 0 < u := lt_of_not_ge hu
    have hd : 0 < u - l := by linarith
    apply abs_le.mpr
    constructor
    · apply (le_div_iff₀ hd).2
      linarith
    · apply (div_le_iff₀ hd).2
      linarith

/-- Both straddling endpoint regrets agree at the minimax rule. -/
theorem intervalRule_boxLoss (l u : ℝ) (hlu : l ≤ u) :
    boxLoss l u (intervalRule l u) = intervalValue l u := by
  unfold intervalRule intervalValue
  split_ifs with hl hu
  · have hu0 : 0 ≤ u := le_trans hl hlu
    simp [boxLoss, pointLoss, abs_of_nonneg hl, abs_of_nonneg hu0]
  · have hl0 : l ≤ 0 := le_trans hlu hu
    simp [boxLoss, pointLoss, abs_of_nonpos hl0, abs_of_nonpos hu]
  · have hl0 : l < 0 := lt_of_not_ge hl
    have hu0 : 0 < u := lt_of_not_ge hu
    have hd : u - l ≠ 0 := ne_of_gt (by linarith)
    have he1 : pointLoss l ((u + l) / (u - l)) = -l * u / (u - l) := by
      rw [pointLoss, abs_of_neg hl0]
      field_simp
      ring
    have he2 : pointLoss u ((u + l) / (u - l)) = -l * u / (u - l) := by
      rw [pointLoss, abs_of_pos hu0]
      field_simp
      ring
    simp only [boxLoss, he1, he2, max_self]

/-- No legal randomized decision improves the worst-case interval value. -/
theorem intervalValue_le_boxLoss (l u h : ℝ) (hh : |h| ≤ 1) :
    intervalValue l u ≤ boxLoss l u h := by
  unfold intervalValue
  split_ifs with hl hu
  · exact (pointLoss_nonneg l h hh).trans (le_max_left _ _)
  · exact (pointLoss_nonneg l h hh).trans (le_max_left _ _)
  · have hl0 : l < 0 := lt_of_not_ge hl
    have hu0 : 0 < u := lt_of_not_ge hu
    have hd : 0 < u - l := by linarith
    have hleft : pointLoss l h ≤ boxLoss l u h := le_max_left _ _
    have hright : pointLoss u h ≤ boxLoss l u h := le_max_right _ _
    have h1 := mul_le_mul_of_nonneg_left hleft (le_of_lt hu0)
    have h2 := mul_le_mul_of_nonneg_left hright (le_of_lt (neg_pos.mpr hl0))
    rw [pointLoss, abs_of_neg hl0] at h1
    rw [pointLoss, abs_of_pos hu0] at h2
    apply (div_le_iff₀ hd).2
    nlinarith

/-- Interval containment yields a certificate on the actual common joint law. -/
theorem excessRisk_le_box {Y : Type*} [Fintype Y]
    (qPlus qMinus lower upper h : Y → ℝ)
    (hl : ∀ y, lower y ≤ qPlus y - qMinus y)
    (hu : ∀ y, qPlus y - qMinus y ≤ upper y)
    (hh : ∀ y, |h y| ≤ 1) :
    excessRisk qPlus qMinus h ≤ ∑ y, boxLoss (lower y) (upper y) (h y) := by
  rw [excessRisk_formula, Finset.sum_div]
  exact Finset.sum_le_sum (fun y _ =>
    pointLoss_le_boxLoss (lower y) (upper y) (qPlus y - qMinus y) (h y)
      (hl y) (hu y) (hh y))

/-- The data-dependent minimax rule consumes any valid coordinate intervals. -/
theorem excessRisk_intervalRule {Y : Type*} [Fintype Y]
    (qPlus qMinus lower upper : Y → ℝ)
    (hl : ∀ y, lower y ≤ qPlus y - qMinus y)
    (hu : ∀ y, qPlus y - qMinus y ≤ upper y) :
    excessRisk qPlus qMinus (fun y => intervalRule (lower y) (upper y)) ≤
      ∑ y, intervalValue (lower y) (upper y) := by
  have hlu : ∀ y, lower y ≤ upper y := fun y => (hl y).trans (hu y)
  have hb := excessRisk_le_box qPlus qMinus lower upper
    (fun y => intervalRule (lower y) (upper y)) hl hu
    (fun y => intervalRule_abs_le_one (lower y) (upper y))
  simpa only [intervalRule_boxLoss _ _ (hlu _)] using hb


/-- The probability-law assumptions justify clipping a regret certificate at one. -/
theorem excessRisk_le_one {Y : Type*} [Fintype Y]
    (qPlus qMinus h : Y → ℝ)
    (hp : ∀ y, 0 ≤ qPlus y) (hm : ∀ y, 0 ≤ qMinus y)
    (hmass : ∑ y, (qPlus y + qMinus y) = 1) (hh : ∀ y, |h y| ≤ 1) :
    excessRisk qPlus qMinus h ≤ 1 := by
  have hlo := (accuracy_bounds qPlus qMinus h hp hm hmass hh).1
  have hopt : optimalAccuracy qPlus qMinus ≤ 1 := by
    rw [← optimalAccuracy_attained qPlus qMinus]
    exact (accuracy_bounds qPlus qMinus (signRule (fun y => qPlus y - qMinus y))
      hp hm hmass (signRule_abs_le_one _)).2
  unfold excessRisk
  linarith

/-- The actual min-with-one box bound, with all probability hypotheses exposed. -/
theorem excessRisk_le_capped_box {Y : Type*} [Fintype Y]
    (qPlus qMinus lower upper h : Y → ℝ)
    (hp : ∀ y, 0 ≤ qPlus y) (hm : ∀ y, 0 ≤ qMinus y)
    (hmass : ∑ y, (qPlus y + qMinus y) = 1)
    (hl : ∀ y, lower y ≤ qPlus y - qMinus y)
    (hu : ∀ y, qPlus y - qMinus y ≤ upper y) (hh : ∀ y, |h y| ≤ 1) :
    excessRisk qPlus qMinus h ≤ min 1 (∑ y, boxLoss (lower y) (upper y) (h y)) :=
  le_min (excessRisk_le_one qPlus qMinus h hp hm hmass hh)
    (excessRisk_le_box qPlus qMinus lower upper h hl hu hh)

/-- The capped minimax certificate applies to the same normalized joint law. -/
theorem excessRisk_intervalRule_capped {Y : Type*} [Fintype Y]
    (qPlus qMinus lower upper : Y → ℝ)
    (hp : ∀ y, 0 ≤ qPlus y) (hm : ∀ y, 0 ≤ qMinus y)
    (hmass : ∑ y, (qPlus y + qMinus y) = 1)
    (hl : ∀ y, lower y ≤ qPlus y - qMinus y)
    (hu : ∀ y, qPlus y - qMinus y ≤ upper y) :
    excessRisk qPlus qMinus (fun y => intervalRule (lower y) (upper y)) ≤
      min 1 (∑ y, intervalValue (lower y) (upper y)) :=
  le_min (excessRisk_le_one qPlus qMinus (fun y => intervalRule (lower y) (upper y))
    hp hm hmass (fun y => intervalRule_abs_le_one (lower y) (upper y)))
    (excessRisk_intervalRule qPlus qMinus lower upper hl hu)

end
end Qatlib.QuantumParameterGeneration.BayesTransfer
