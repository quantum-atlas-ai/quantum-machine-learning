module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AddressedRecord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transporting the global report through stopped windows

The law q and the event of a small global report are common to every forced
scale at one address. A non-negligible event under the corresponding good law
has a quantitative common-reference price controlled by its stopped KL.
Window events are allowed to overlap.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- A stopped window with good-world probability at least one half has reference
probability at least exp(-2K)/4 if actual stopped relative entropy is at most K. -/
public theorem transported_window {Ω : Type} [Fintype Ω] (p q : FinDist Ω)
    (hp : ∀ x, 0 < p.prob x) (hq : ∀ x, 0 < q.prob x) (B : Finset Ω) (K : ℝ)
    (hm : 1/2 ≤ ∑ z ∈ B, p.prob z) (hKL : FiniteInformationDivergence.kl p q ≤ K) :
    Real.exp (-2*K)/4 ≤ ∑ z ∈ B, q.prob z := by
  let v := ∑ z ∈ B, q.prob z
  have hb : B.Nonempty := by
    by_contra! h
    rw [h] at hm
    norm_num at hm
  have hv : 0 < v := Finset.sum_pos (fun x _ => hq x) hb
  have hunit : v ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun z _ _ => q.nonneg z)).trans_eq q.sum_one
  let f (z : Ω) : ℝ := -Real.log 2 - (if z ∈ B then Real.log v else 0)
  have hmass (r : FinDist Ω) (t : ℝ) :
      (∑ z, r.prob z * (if z ∈ B then t else 0)) = (∑ z ∈ B, r.prob z)*t := by
    rw [Finset.sum_mul]
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    simp
  have hZ : (∑ z, q.prob z * Real.exp (f z)) ≤ 1 := by
    have he (z : Ω) : Real.exp (f z) = (1/2:ℝ) +
        (if z ∈ B then (1/(2*v)-1/2) else 0) := by
      by_cases hz : z ∈ B
      · simp only [f, hz, ite_true, Real.exp_sub, Real.exp_neg, Real.exp_log (by norm_num : 0 < (2:ℝ)), Real.exp_log hv]
        ring
      · simp [f,hz,Real.exp_neg,Real.exp_log (by norm_num : 0 < (2:ℝ))]
    simp_rw [he, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, FinDist.sum_one, one_mul, hmass]
    change 1/2 + v*(1/(2*v)-1/2) ≤ 1
    have hi : v*(1/(2*v))=1/2 := by field_simp
    nlinarith
  have hf : p.expect f = -Real.log 2 - (∑ z ∈ B, p.prob z)*Real.log v := by
    unfold FinDist.expect f
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, FinDist.sum_one, one_mul, hmass]
  have hvar := FinitePinsker.variational_lower p q hp hq f 0
    (by simpa only [FinDist.expect, Real.exp_zero] using hZ)
  rw [sub_zero] at hvar
  have h := hvar.trans hKL
  rw [hf] at h
  have hvlog := Real.log_nonpos hv.le hunit
  have hlog : -2*K - 2*Real.log 2 ≤ Real.log v := by
    nlinarith [mul_le_mul_of_nonpos_right hm hvlog]
  have he : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
    norm_num
  have hh := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, he, Real.exp_log hv] at hh
  exact hh

/-- At most L window events hold on a low-report leaf, and none elsewhere. -/
@[expose] public noncomputable def boundedWindowOverlap {Ω J : Type} [Fintype J]
    (W : J → Finset Ω) (A : Finset Ω) (L : ℝ) : Prop :=
  ∀ z, ((Finset.univ.filter (fun j => z ∈ W j)).card : ℝ) ≤ if z ∈ A then L else 0

/-- A membership characterization is enough to count windows, irrespective of
the decidability implementation of a concrete leaf type. -/
public theorem overlap_of_windows {Ω J : Type} [Fintype J] (W : J → Finset Ω) (A : Finset Ω) (L : ℝ)
    (h : ∀ z (s : Finset J), (∀ j, j ∈ s ↔ z ∈ W j) →
      (z ∈ A → (s.card:ℝ) ≤ L) ∧ (z ∉ A → s=∅)) : boundedWindowOverlap W A L := by
  intro z
  let s := Finset.univ.filter (fun j => z ∈ W j)
  have hm := h z s (fun j => by simp [s])
  by_cases e : z ∈ A
  · simpa only [e,ite_true] using hm.1 e
  · change (s.card:ℝ) ≤ _
    simp [e,hm.2 e]

/-- Sum window prices on one reference law. Overlap is charged only on the single common
global small-report event, independently of how the algorithm interleaves queries. -/
public theorem global_window_sum {Ω J : Type} [Fintype Ω] [Fintype J]
    (q : FinDist Ω) (p : J → FinDist Ω) (hp : ∀ j z, 0 < (p j).prob z) (hq : ∀ z, 0 < q.prob z)
    (W : J → Finset Ω) (A : Finset Ω) (K L δ : ℝ)
    (hgood : ∀ j, 1/2 ≤ ∑ z ∈ W j, (p j).prob z)
    (hKL : ∀ j, FiniteInformationDivergence.kl (p j) q ≤ K)
    (hcover : boundedWindowOverlap W A L)
    (hL : 0 ≤ L) (hA : (∑ z ∈ A, q.prob z) ≤ δ) :
    (Fintype.card J : ℝ) * (Real.exp (-2*K)/4) ≤ L*δ := by
  calc
    _ = ∑ _j : J, (Real.exp (-2*K)/4) := by simp
    _ ≤ ∑ j, ∑ z ∈ W j, q.prob z := Finset.sum_le_sum (fun j _ => transported_window _ _ (hp j) hq _ K (hgood j) (hKL j))
    _ = ∑ z, q.prob z * ((Finset.univ.filter (fun j => z ∈ W j)).card : ℝ) := by
      simp_rw [← Finset.sum_boole, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp
    _ ≤ ∑ z, q.prob z * (if z ∈ A then L else 0) :=
      Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hcover z) (q.nonneg z))
    _ = L*(∑ z ∈ A, q.prob z) := by
      simp [mul_ite, ← Finset.sum_mul, mul_comm L]
    _ ≤ _ := mul_le_mul_of_nonneg_left hA hL

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
