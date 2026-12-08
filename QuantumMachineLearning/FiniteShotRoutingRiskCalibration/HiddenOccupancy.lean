module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.LowerPopulation
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.BlockConfidence
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual hidden-scale population and its common critical tail class

One public anchor has mass one half and mean zero. The remaining equally weighted
addresses draw independent latent scales. Their easy mean is one eighth, so all
queried activity away from the known anchor has common support in all worlds.
Forcing one address can inflate any empirical sublevel count by at most one.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

public abbrev HiddenScale (d : ℕ) := Option (Fin (d+1))

@[expose] public noncomputable def latentGap {d : ℕ} : HiddenScale d → ℝ
  | none => 3/8
  | some j => marginThreshold j

/-- Exact law of the independently sampled latent type of an active address. -/
@[expose] public noncomputable def scalePrior (d : ℕ) : FinDist (HiddenScale d) where
  prob z := match z with
    | none => 1-∑ j : Fin (d+1), shellMass 2 j
    | some j => shellMass 2 j
  nonneg z := by
    cases z with
    | none =>
      simpa only [Fin.sum_univ_eq_sum_range] using anchor_nonnegative 2 (by norm_num) d
    | some j =>
      change 0 ≤ (1-(1/2:ℝ)^(2:ℝ))*marginThreshold j^(2:ℝ)
      rw [Real.rpow_two,Real.rpow_two]
      positivity
  sum_one := by rw [Fintype.sum_option]; dsimp; ring

public theorem latentHardMass (d : ℕ) (r : Fin (d+1)) :
    (scalePrior d).expect (fun z => if latentGap z ≤ marginThreshold r then 1 else 0) ≤
      marginThreshold r ^ 2 := by
  have hmax : marginThreshold r ≤ 1/4 := by
    rw [marginThreshold]
    have h2 : (1:ℝ) ≤ 2^(r:ℕ) := one_le_pow₀ (by norm_num)
    simp only [pow_add, pow_two]
    field_simp
    nlinarith
  have h := shell_sublevel 2 (by norm_num) (marginThreshold r) (marginThreshold_pos r) 0 (d+1)
  simp only [Nat.zero_add,Real.rpow_two] at h
  unfold FinDist.expect
  rw [Fintype.sum_option]
  change ((1-∑ j : Fin (d+1), shellMass 2 j) * (if (3/8:ℝ) ≤ marginThreshold r then 1 else 0) +
    ∑ j : Fin (d+1), shellMass 2 j * (if marginThreshold j ≤ marginThreshold r then 1 else 0)) ≤ _
  rw [ite_eq_right (show ¬(3/8:ℝ) ≤ marginThreshold r by linarith),mul_zero,zero_add]
  have ht (j : ℕ) : shellMass 2 j * (if marginThreshold j ≤ marginThreshold r then 1 else 0) =
      if marginThreshold j ≤ marginThreshold r then shellMass 2 j else 0 := by split <;> simp
  simp only [ht]
  rw [← Fin.sum_univ_eq_sum_range (fun j => if marginThreshold j ≤ marginThreshold r then shellMass 2 j else 0)] at h
  exact h

/-- Active shell count on the original i.i.d. world before overriding one address. -/
@[expose] public noncomputable def activeCount {d L : ℕ} (w : Fin L → HiddenScale d) (u : ℝ) : ℝ :=
  ∑ i, if latentGap (w i) ≤ u then 1 else 0

public theorem event_subset {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (L : ℕ) (E F : (Fin L → X) → Prop) [DecidablePred E] [DecidablePred F] (h : ∀ w, E w → F w) :
    p.probEvent E ≤ p.probEvent F := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w (Finset.mem_filter.mp hw).2⟩
  · intro w _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (w i)

/-- On a single shell, probability that a forced address destroys its empirical tail bound. -/
public theorem forced_shell (d L : ℕ) (r : Fin (d+1)) (v : ℝ)
    (hv : v = (L:ℝ)*marginThreshold r^2) (hlarge : 64 ≤ v) :
    (scalePrior d).probEvent (fun w : Fin L → HiddenScale d => 4*v < 1 + activeCount w (marginThreshold r)) ≤
      1/(4*v) := by
  let mark := fun z : HiddenScale d => decide (latentGap z ≤ marginThreshold r)
  let μ := (scalePrior d).expect (fun z => if mark z then (1:ℝ) else 0)
  have hm : (L:ℝ)*μ ≤ v := by
    rw [hv]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simpa [μ,mark] using latentHardMass d r
  have hc (w : Fin L → HiddenScale d) : flaggedCount (mark ∘ w) = activeCount w (marginThreshold r) := by
    simp [flaggedCount,mark,activeCount]
  have hx := (physical_flag_tails (scalePrior d) mark L v).2
  have he : (scalePrior d).probEvent (fun w : Fin L → HiddenScale d => 4*v < 1 + activeCount w (marginThreshold r)) ≤ Real.exp (-v) :=
    (event_subset (scalePrior d) L _ _ (by
      intro w hw
      change (L:ℝ)*μ + v < Real.log 2 * flaggedCount (mark ∘ w)
      rw [hc]
      have hn : 0 ≤ activeCount w (marginThreshold r) := Finset.sum_nonneg fun i _ => by split <;> norm_num
      nlinarith [mul_le_mul_of_nonneg_right (le_of_lt Real.log_two_gt_d9) hn])).trans hx
  apply he.trans
  rw [Real.exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by linarith : 0 < 4*v)
  have a := Real.add_one_le_exp (v/2)
  have hsq := mul_self_le_mul_self (by linarith : 0 ≤ v/2+1) a
  rw [← Real.exp_add,add_halves] at hsq
  nlinarith [mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ v-16 by linarith)]

private theorem shellScale (d r : ℕ) (hr : r ≤ d) :
    marginThreshold (d-r)^2 = marginThreshold d^2*(4:ℝ)^r := by
  have he := marginThreshold_eq_terminal_mul d (d-r) (Nat.sub_le ..)
  rw [show d-(d-r)=r by omega] at he
  rw [he,mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num

/-- One joint high-probability event controls every margin sublevel at every forced address. -/
public theorem all_forced_shells (d L : ℕ) (hdeep : 64 ≤ (L:ℝ)*marginThreshold d^2) :
    (scalePrior d).probEvent (fun w : Fin L → HiddenScale d =>
      ∃ r : Fin (d+1), 4*((L:ℝ)*marginThreshold r^2) < 1+activeCount w (marginThreshold r)) ≤ 1/100 := by
  let E := fun (r : Fin (d+1)) (w : Fin L → HiddenScale d) =>
    4*((L:ℝ)*marginThreshold (d-r)^2) < 1+activeCount w (marginThreshold (d-r))
  have hsum := FinDist.union_bound (scalePrior d) E
  refine (event_subset (scalePrior d) L _ (fun w => ∃ j, E j w) (by
    intro w hw
    obtain ⟨r,hr⟩ := hw
    refine ⟨⟨d-r,by omega⟩,?_⟩
    simpa [E,show d-(d-r)=r.val by omega] using hr)).trans (hsum.trans ?_)
  have row (r : Fin (d+1)) : (scalePrior d).probEvent (E r) ≤ (1/256:ℝ)*(1/2:ℝ)^(r:ℕ) := by
    let v := (L:ℝ)*marginThreshold (d-r)^2
    have hpow : (1:ℝ) ≤ 4^(r:ℕ) := one_le_pow₀ (by norm_num)
    have hv : 64*(4:ℝ)^(r:ℕ) ≤ v := by
      dsimp [v]; rw [shellScale d r (by omega), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hdeep (by positivity)
    have hforce := forced_shell d L ⟨d-r,by omega⟩ v rfl (by nlinarith)
    apply hforce.trans
    rw [div_le_iff₀ (by nlinarith : 0 < 4*v)]
    have htwo : (2:ℝ)^(r:ℕ) ≤ 4^(r:ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hinv : (1/2:ℝ)^(r:ℕ) * (2:ℝ)^(r:ℕ) = 1 := by rw [← mul_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show 64*(2:ℝ)^(r:ℕ) ≤ v by linarith) (show 0 ≤ (1/2:ℝ)^(r:ℕ) by positivity)]
  apply (Finset.sum_le_sum (fun r _ => row r)).trans
  rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range]
  have hg := geom_sum_mul (1/2:ℝ) (d+1)
  nlinarith [show 0 ≤ (1/2:ℝ)^(d+1) by positivity]

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
