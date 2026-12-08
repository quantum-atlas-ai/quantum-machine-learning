module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.SharedMenuRow
public import QuantumMachineLearning.FiniteShotQuantumExpertRouting.ScheduledRecord

/-!
# Embedding the parent's stopped deployment comparators in the menu

A bounded stopping rule determines its terminal action and charge from the bits
through its stopping time. Such a rule has a literal finite query plan. In
particular the triangular and linear dyadic schedules used by the known-tail
oracle can be included with their original decisions and costs.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Equality on the charged prefix preserves the terminal action and the charge. -/
@[expose] public def CausalRule (M : ℕ) (f : (Fin M → Bool) → Bool × ℕ) : Prop :=
  ∀ s t, (∀ i : Fin M, i.val < (f s).2 → s i=t i) → f t=f s

/-- A genuinely bounded and nonanticipating stopping rule can be run by the menu
tree on precisely the same prefix without reading past its real stopping time. -/
public theorem exists_menu_plan (M : ℕ) (f : (Fin M → Bool) → Bool × ℕ)
    (hc : ∀ s, (f s).2 ≤ M) (hst : CausalRule M f) :
    ∃ z : QueryPlan Unit M, ∀ s, runMenuPlan M z s=f s := by
  induction M with
  | zero =>
    let s : Fin 0 → Bool := fun _ => false
    refine ⟨(f s).1,?_⟩
    intro t
    have h := hst s t (fun i => Fin.elim0 i)
    have hn : (f s).2=0 := Nat.eq_zero_of_le_zero (hc s)
    rw [h]
    exact Prod.ext rfl hn.symm
  | succ M ih =>
    by_cases early : ∃ s, (f s).2=0
    · obtain ⟨s,hs⟩ := early
      refine ⟨Sum.inl (f s).1,?_⟩
      intro t
      rw [hst s t (fun i hi => by omega)]
      exact Prod.ext rfl hs.symm
    · have hpos (s) : 0 < (f s).2 := Nat.pos_of_ne_zero (fun h => early ⟨s,h⟩)
      let child := fun (b : Bool) (s : Fin M → Bool) =>
        ((f (Fin.cons b s)).1,(f (Fin.cons b s)).2-1)
      have hch (b : Bool) : ∃ z : QueryPlan Unit M, ∀ s, runMenuPlan M z s=child b s := by
        apply ih
        · intro s; dsimp [child]; have := hc (Fin.cons b s); omega
        · intro s t hagree
          have hfull := hst (Fin.cons b s) (Fin.cons b t) (by
            intro i hi
            refine Fin.cases ?_ (fun j => ?_) i hi
            · simp
            · simp only [Fin.cons_succ,Fin.val_succ]
              intro hj
              apply hagree
              dsimp [child]; omega)
          simp [child,hfull]
      obtain ⟨l,hl⟩ := hch false
      obtain ⟨r,hr⟩ := hch true
      refine ⟨Sum.inr ((),l,r),?_⟩
      intro s
      have he : Fin.cons (s 0) (Fin.tail s) = s := Fin.cons_self_tail s
      cases h : s 0
      · rw [h] at he
        simp only [runMenuPlan,h,Bool.false_eq_true,ite_false,hl,child,he]
        exact Prod.ext rfl (by simp; have := hpos s; omega)
      · rw [h] at he
        simp only [runMenuPlan,h,ite_true,hr,child,he]
        exact Prod.ext rfl (by simp; have := hpos s; omega)

/-- Any budget-feasible schedule in the parent manuscript has a menu plan reproducing
both its decision and its actual cost on every shared M-bit calibration prefix. -/
public theorem schedule_menu_plan (sch : ScheduledShots) (j M : ℕ)
    (hcap : ∀ bits, sch.usedShots j bits ≤ M) :
    ∃ z : QueryPlan Unit M, ∀ s : Fin M → Bool, runMenuPlan M z s =
      (sch.selectExpert j (streamFromRecord s),sch.usedShots j (streamFromRecord s)) := by
  apply exists_menu_plan
  · intro s; exact hcap _
  · intro s t hagree
    let n := sch.usedShots j (streamFromRecord s)
    have hN : n ≤ M := hcap _
    have he (k : ℕ) (hk : k<n) : streamFromRecord s k = streamFromRecord t k := by
      have hlt : k<M := hk.trans_le hN
      simpa only [streamFromRecord,hlt,dite_eq_left] using hagree ⟨k,hlt⟩ hk
    have hs := sch.decision_and_cost_eq_of_agree j _ _ he
    exact Prod.ext hs.1.symm hs.2.symm

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
