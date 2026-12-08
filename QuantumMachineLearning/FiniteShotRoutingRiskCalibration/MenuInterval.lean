module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.HiddenOccupancy
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.PopulationRouting
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.FullRecordRouting
import Mathlib.Tactic.Linarith

/-!
# An observable sign-set surrogate on an independent reference stream

A candidate is cleared only when its oriented empirical margin exceeds h.
Wrong decisions are flagged with probability at least 1−η even at a tie.
Correct decisions farther than 2h from the boundary are flagged with
probability at most η. Both conclusions use the actual Bernoulli reference law.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

@[expose] public noncomputable def refFlag {m : ℕ} (a : Bool) (h : ℝ) (w : Fin m → Bool) : Bool :=
  decide (orientedMargin a (FinDist.avg shotValue w) ≤ h)

@[expose] public noncomputable def refLoss (m : ℕ) (p : FinDist Bool) (a : Bool) (h : ℝ) : ℝ :=
  (FiniteInformationDivergence.records p m).expect (fun w => if refFlag a h w then 1 else 0)

private theorem ref_eq_event (m : ℕ) (p : FinDist Bool) (a : Bool) (h : ℝ) :
    refLoss m p a h = p.probEvent (fun w : Fin m → Bool => orientedMargin a (FinDist.avg shotValue w) ≤ h) := by
  unfold refLoss FinDist.expect FinDist.probEvent
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl; intro w _
  by_cases e : orientedMargin a (FinDist.avg shotValue w) ≤ h <;>
    simp [refFlag,e,FiniteInformationDivergence.records,independentSampleLaw,FinDist.probOf]

private theorem ref_complement (m : ℕ) (p : FinDist Bool) (a : Bool) (h : ℝ) :
    p.probEvent (fun w : Fin m → Bool => h < orientedMargin a (FinDist.avg shotValue w)) +
      refLoss m p a h = 1 := by
  rw [ref_eq_event]
  conv_rhs => rw [← p.sum_probOf m]
  unfold FinDist.probEvent
  simp only [Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro w _
  by_cases e : orientedMargin a (FinDist.avg shotValue w) ≤ h
  · simp [e,not_lt_of_ge e]
  · simp [e,lt_of_not_ge e]

public theorem refLoss_bounds (m : ℕ) (hm : 0 < m) (p : FinDist Bool) (a : Bool)
    (h η : ℝ) (hh : 0 < h) (hη : Real.exp (-2*(m:ℝ)*h^2) ≤ η) :
    (1-η)*(if a=trueExpert p then (0:ℝ) else 1) ≤ refLoss m p a h ∧
    refLoss m p a h ≤ (if a=trueExpert p then (0:ℝ) else 1) +
      (if |p.prob true-1/2| ≤ 2*h then 1 else 0)+η := by
  have ηnn := (Real.exp_pos _).le.trans hη
  have hcom := ref_complement m p a h
  have nh : 0 ≤ refLoss m p a h := by
    rw [ref_eq_event]; exact Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun i _ => p.nonneg (w i)
  have nc : 0 ≤ p.probEvent (fun w : Fin m → Bool => h < orientedMargin a (FinDist.avg shotValue w)) :=
    Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun i _ => p.nonneg (w i)
  by_cases ha : a=trueExpert p
  · simp only [ha,ite_true,mul_zero,zero_add]
    refine ⟨by simpa only [ha] using nh,?_⟩
    by_cases near : |p.prob true-1/2| ≤ 2*h
    · rw [ite_eq_left near]; rw [← ha]; linarith
    · rw [ite_eq_right near,zero_add,← ha,ref_eq_event]
      have hsign : orientedMargin a (p.prob true) = |p.prob true-1/2| := by
        rw [ha]
        by_cases e : 1/2 ≤ p.prob true
        · simp only [trueExpert,e,decide_true,orientedMargin,ite_true,abs_of_nonneg (sub_nonneg.mpr e)]
        · simp only [trueExpert,e,decide_false,orientedMargin,Bool.false_eq_true,ite_false,abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge e))]
          ring
      exact (event_subset p m _ _ (fun w hw => by rw [hsign]; linarith)).trans
        ((oriented_record_tail hm p a h hh).trans hη)
  · have hdir : orientedMargin a (p.prob true) ≤ 0 := by
      by_cases e : 1/2 ≤ p.prob true <;> cases a <;> simp_all [trueExpert,orientedMargin]; linarith
    have hflip (v : ℝ) : orientedMargin (!a) v = -orientedMargin a v := by cases a <;> simp [orientedMargin]
    have hclear := (event_subset p m (fun w : Fin m → Bool => h < orientedMargin a (FinDist.avg shotValue w))
      _ (fun w hw => by rw [hflip,hflip]; linarith)).trans ((oriented_record_tail hm p (!a) h hh).trans hη)
    simp only [ha,ite_false,mul_one]
    constructor
    · linarith
    · split <;> linarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
