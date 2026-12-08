module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.HiddenOccupancy

/-!
# Tail and risk on the actual public-address populations

The expressions are scaled by 2L: the public deterministic anchor carries L
units of mass and each active address carries one. They implement unit loss
price and the fixed negative candidate with positive ideal sign at a tie.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Class membership is exactly P(|p-1/2|≤u)≤4u² with a half-mass public anchor. -/
@[expose] public def CriticalClass {L : ℕ} (p : Fin L → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → (if 1/2 ≤ u then (L:ℝ) else 0) +
    (∑ i, if |p i-1/2| ≤ u then (1:ℝ) else 0) ≤ 8*L*u^2

/-- Population risk of the fixed negative decision. -/
@[expose] public noncomputable def negativeRisk {L : ℕ} (p : Fin L → ℝ) : ℝ :=
  (∑ i, if 1/2 ≤ p i then (1:ℝ) else 0) / (2*L)

/-- All-negative mean field before an address is overridden. -/
@[expose] public noncomputable def hiddenMean {d L : ℕ} (w : Fin L → HiddenScale d) (i : Fin L) : ℝ :=
  1/2-latentGap (w i)

public theorem gap_quarter (j : ℕ) : marginThreshold j ≤ 1/4 := by
  unfold marginThreshold
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  rw [pow_add]
  field_simp
  nlinarith

public theorem latentGap_bounds {d : ℕ} (z : HiddenScale d) : 0 < latentGap z ∧ latentGap z ≤ 3/8 := by
  cases z with
  | none => norm_num [latentGap]
  | some j => exact ⟨marginThreshold_pos _,(gap_quarter _).trans (by norm_num)⟩

public theorem hiddenMean_valid {d L : ℕ} (w : Fin L → HiddenScale d) (i : Fin L) :
    0 < hiddenMean w i ∧ hiddenMean w i < 1 := by
  unfold hiddenMean
  constructor <;> linarith [latentGap_bounds (w i)]

public theorem forced_negativeRisk {d L : ℕ} (w : Fin L → HiddenScale d) (i : Fin L) (g : ℝ) (hg : 0 < g) :
    negativeRisk (Function.update (hiddenMean w) i (1/2-g)) = 0 := by
  have hn (j : Fin L) : ¬1/2 ≤ Function.update (hiddenMean w) i (1/2-g) j := by
    by_cases e : j=i
    · simp [e]; linarith
    · rw [Function.update_of_ne e]; dsimp [hiddenMean]; linarith [(latentGap_bounds (w j)).1]
  simp only [negativeRisk,hn,ite_false,Finset.sum_const_zero,zero_div]

public theorem forced_positiveRisk {d L : ℕ} (w : Fin L → HiddenScale d) (i : Fin L) (g : ℝ) (hg : 0 < g) :
    negativeRisk (Function.update (hiddenMean w) i (1/2+g)) = 1/(2*(L:ℝ)) := by
  have he (j : Fin L) : (1/2 ≤ Function.update (hiddenMean w) i (1/2+g) j) ↔ j=i := by
    by_cases e : j=i
    · simp [e,hg.le]
    · rw [Function.update_of_ne e]; dsimp [hiddenMean]; constructor
      · intro h; linarith [(latentGap_bounds (w j)).1]
      · exact False.elim ∘ e
  simp only [negativeRisk,he]
  simp

private theorem count_le {L : ℕ} (p : Fin L → ℝ) (u : ℝ) :
    (∑ i, if |p i-1/2| ≤ u then (1:ℝ) else 0) ≤ L := by
  calc
    _ ≤ ∑ _ : Fin L, (1:ℝ) := Finset.sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

/-- Controlling the pre-override finite shell counts suffices simultaneously at all
positive real thresholds for every forced index, sign and hard scale. -/
public theorem forced_class {d L : ℕ} (w : Fin L → HiddenScale d) (i : Fin L)
    (k : Fin (d+1)) (b : ℝ) (hb : |b-1/2|=marginThreshold k)
    (hcount : ∀ r : Fin (d+1), 1+activeCount w (marginThreshold r) ≤ 4*((L:ℝ)*marginThreshold r^2)) :
    CriticalClass (Function.update (hiddenMean w) i b) := by
  let p := Function.update (hiddenMean w) i b
  have hg (j : Fin L) : |p j-1/2| = if j=i then marginThreshold k else latentGap (w j) := by
    by_cases e : j=i
    · subst j; simpa only [p,Function.update_self,ite_true] using hb
    · simp [p,e,hiddenMean,abs_of_pos (latentGap_bounds (w j)).1]
  intro u hu
  change (if 1/2 ≤ u then (L:ℝ) else 0) + (∑ j, if |p j-1/2| ≤ u then (1:ℝ) else 0) ≤ _
  have hL : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
  by_cases half : 1/2 ≤ u
  · rw [ite_eq_left half]
    have h2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) hu.le).mpr half
    nlinarith [count_le p u,mul_le_mul_of_nonneg_left h2 hL]
  rw [ite_eq_right half,zero_add]
  by_cases easy : 3/8 ≤ u
  · have h2 := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 3/8) hu.le).mpr easy
    nlinarith [count_le p u,mul_le_mul_of_nonneg_left h2 hL]
  let S := (Finset.univ.image fun r : Fin (d+1) => marginThreshold r).filter (fun v => v ≤ u)
  have inS (r : Fin (d+1)) (h : marginThreshold r ≤ u) : marginThreshold r ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩,h⟩
  by_cases hs : S.Nonempty
  · let v := S.max' hs
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (S.max'_mem hs)).1
    have hvu : v ≤ u := (Finset.mem_filter.mp (S.max'_mem hs)).2
    have hbdd (z : HiddenScale d) (hz : latentGap z ≤ u) : latentGap z ≤ marginThreshold r := by
      cases z with
      | none => exact False.elim (easy hz)
      | some j => exact hr ▸ (by exact S.le_max' _ (inS j hz) : marginThreshold j ≤ v)
    calc
      _ ≤ ∑ j : Fin L, ((if j=i then (1:ℝ) else 0)+(if latentGap (w j) ≤ marginThreshold r then 1 else 0)) := by
        apply Finset.sum_le_sum; intro j _
        by_cases e : j=i
        · simp only [e,ite_true]; split <;> split <;> norm_num
        · rw [hg,ite_eq_right e,ite_eq_right e,zero_add]
          by_cases h : latentGap (w j) ≤ u
          · simp [h,hbdd _ h]
          · simp [h]; split <;> norm_num
      _ = 1+activeCount w (marginThreshold r) := by simp [Finset.sum_add_distrib,activeCount]
      _ ≤ _ := (hcount r).trans (by
        have hru : marginThreshold r ≤ u := hr.trans_le hvu
        have h2 := (sq_le_sq₀ (marginThreshold_pos r).le hu.le).mpr hru
        nlinarith [mul_le_mul_of_nonneg_left h2 hL,mul_nonneg hL (sq_nonneg u)])
  · have no (j : Fin (d+1)) : ¬marginThreshold j ≤ u := fun h => hs ⟨_,inS j h⟩
    have never (j : Fin L) : ¬|p j-1/2| ≤ u := by
      rw [hg]; split
      · exact no k
      · cases z : w j with
        | none => exact easy
        | some v => exact no v
    simp only [never,ite_false,Finset.sum_const_zero]
    positivity

/-- Both nonzero forced signs satisfy the same unit-price critical class with
probability at least 0.99, over the unchanged product prior. -/
public theorem forced_class_failure {d L : ℕ} (i : Fin L) (k : Fin (d+1)) (b : ℝ)
    (hb : |b-1/2|=marginThreshold k) (hdeep : 64 ≤ (L:ℝ)*marginThreshold d^2) :
    (scalePrior d).probEvent (fun w : Fin L → HiddenScale d =>
      ¬CriticalClass (Function.update (hiddenMean w) i b)) ≤ 1/100 := by
  apply (event_subset (scalePrior d) L _ _ ?_).trans (all_forced_shells d L hdeep)
  intro w h
  by_contra! he
  exact h (forced_class w i k b hb he)

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
