module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MenuConcentration
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.HiddenOccupancy
import Mathlib.Data.Finset.Max

/-!
# Selecting a feasible member of a finite shared-record menu

The reports, the fallback and the tie rule are functions of the observed
calibration record. Population quantities enter only the success event and the
oracle comparison. The same certificate works with correlated candidate scores.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

public structure FeasibleChoice {K : ℕ} (U F : Fin K → ℝ) (B : ℝ) where
  index : Fin K
  feasible : F index ≤ B
  optimal : ∀ j, F j ≤ B → U index ≤ U j
  tie : ∀ j, F j ≤ B → U j = U index → index ≤ j

/-- Minimize the reported risk over budget-feasible candidates. Among minimizers use
the first candidate in the original order. -/
public noncomputable def selectFeasible {K : ℕ} (U F : Fin K → ℝ) (B : ℝ)
    (fallback : Fin K) (hf : F fallback ≤ B) : FeasibleChoice U F B := by
  let E := Finset.univ.filter (fun j => F j ≤ B)
  have hE : E.Nonempty := ⟨fallback,by simp [E,hf]⟩
  let V := (E.image U).min' (hE.image _)
  have hV : V ∈ E.image U := (E.image U).min'_mem _
  let S := E.filter (fun j => U j=V)
  have hS : S.Nonempty := by
    obtain ⟨a,ha,hea⟩ := Finset.mem_image.mp hV
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hea⟩⟩
  let b := S.min' hS
  have hb := Finset.mem_filter.mp (S.min'_mem hS)
  have hfe := (Finset.mem_filter.mp hb.1).2
  refine ⟨b,hfe,?_,?_⟩
  · intro j hj
    rw [show U b=V from hb.2]
    exact (E.image U).min'_le _ (Finset.mem_image_of_mem U (by simp [E,hj]))
  · intro j hj he
    exact S.min'_le _ (Finset.mem_filter.mpr ⟨by simp [E,hj],he.trans hb.2⟩)

/-- Joint risk and cost reports on the common record. -/
@[expose] public noncomputable def menuRiskReport {Ω : Type} {K n : ℕ}
    (loss : Fin K → Ω → ℝ) (u η : ℝ) (w : Fin n → Ω) (j : Fin K) : ℝ :=
  min 1 (scoreReport (loss j) u w / (1-η))

@[expose] public noncomputable def menuCostReport {Ω : Type} {K n : ℕ}
    (cost : Fin K → Ω → ℝ) (knownZero : Fin K → Bool) (M u : ℝ) (w : Fin n → Ω) (j : Fin K) : ℝ :=
  if knownZero j then 0 else M*scoreReport (cost j) u w

@[expose] public noncomputable def selected {Ω : Type} {K n : ℕ} (loss cost : Fin K → Ω → ℝ)
    (knownZero : Fin K → Bool) (M u η B : ℝ) (hB : 0 ≤ B) (fallback : Fin K)
    (hf : knownZero fallback=true) (w : Fin n → Ω) : Fin K :=
  (selectFeasible (menuRiskReport loss u η w) (menuCostReport cost knownZero M u w) B fallback
    (by simpa only [menuCostReport,hf,ite_true] using hB)).index

/-- All conclusions use one event under the original joint calibration law, and also
compare to every comparator with the stated budget allowance or a known fallback cost. -/
public theorem simultaneous_menu {Ω : Type} [Fintype Ω] [DecidableEq Ω] (row : FinDist Ω)
    (K n : ℕ) (hn : 0 < n) (loss cost : Fin K → Ω → ℝ)
    (hl : ∀ j z, 0 ≤ loss j z ∧ loss j z ≤ 1) (hc : ∀ j z, 0 ≤ cost j z ∧ cost j z ≤ 1)
    (risk meanCost bias : Fin K → ℝ) (hr : ∀ j, risk j ≤ 1) (M u η B : ℝ)
    (hM : 0 ≤ M) (hη : η < 1) (hB : 0 ≤ B)
    (hlo : ∀ j, (1-η)*risk j ≤ row.expect (loss j))
    (hhi : ∀ j, row.expect (loss j) ≤ risk j + bias j)
    (hmean : ∀ j, meanCost j = M*row.expect (cost j))
    (knownZero : Fin K → Bool) (hz : ∀ j, knownZero j = true → meanCost j = 0)
    (fallback : Fin K) (hf : knownZero fallback=true) :
    row.probEvent (fun w : Fin n → Ω =>
      let J := selected loss cost knownZero M u η B hB fallback hf w
      let U := menuRiskReport loss u η w
      ¬(risk J ≤ U J ∧ meanCost J ≤ B ∧
        ∀ j, (knownZero j=true ∨ 2*meanCost j+4*M*u/n ≤ B ∨ M ≤ B) →
          U J ≤ min 1 ((2*(risk j+bias j)+4*u/n)/(1-η)))) ≤ 4*K*Real.exp (-u) := by
  let Bad := fun (y : Ω → ℝ) (w : Fin n → Ω) => scoreReport y u w < row.expect y ∨
    2*row.expect y+4*u/n < scoreReport y u w
  let E := fun (j : Fin K) (w : Fin n → Ω) => Bad (loss j) w ∨ Bad (cost j) w
  have hj (j : Fin K) : row.probEvent (E j) ≤ 4*Real.exp (-u) := by
    have hrisk := score_report_tail row (loss j) (hl j) n hn u
    have hcost := score_report_tail row (cost j) (hc j) n hn u
    apply (score_prob_or row n (Bad (loss j)) (Bad (cost j))).trans
    change row.probEvent (Bad (loss j)) ≤ _ at hrisk
    change row.probEvent (Bad (cost j)) ≤ _ at hcost
    linarith only [hrisk,hcost]
  apply (event_subset row n _ (fun w => ∃ j, E j w) ?_).trans ((FinDist.union_bound row E).trans ?_)
  · intro w hw
    by_contra! he
    apply hw
    let U := menuRiskReport loss u η w
    let F := menuCostReport cost knownZero M u w
    have f0 : F fallback ≤ B := by simpa only [F,menuCostReport,hf,ite_true] using hB
    let choice := selectFeasible U F B fallback f0
    have hden : 0 < 1-η := by linarith
    have bounds (j : Fin K) :
        (row.expect (loss j) ≤ scoreReport (loss j) u w ∧
         scoreReport (loss j) u w ≤ 2*row.expect (loss j)+4*u/n) ∧
        (row.expect (cost j) ≤ scoreReport (cost j) u w ∧
         scoreReport (cost j) u w ≤ 2*row.expect (cost j)+4*u/n) := by
      have h := he j
      simpa only [E,Bad,not_or,not_lt] using h
    have hR (j : Fin K) : risk j ≤ U j := le_min (hr j) ((le_div_iff₀ hden).mpr (by linarith [hlo j,(bounds j).1.1]))
    have hF (j : Fin K) : meanCost j ≤ F j := by
      by_cases z : knownZero j=true
      · simp only [F,menuCostReport,z,ite_true,hz j z,le_refl]
      · simpa only [F,menuCostReport,z,Bool.false_eq_true,ite_false,hmean j] using mul_le_mul_of_nonneg_left (bounds j).2.1 hM
    change risk choice.index ≤ U choice.index ∧ meanCost choice.index ≤ B ∧ _
    refine ⟨hR _,(hF _).trans choice.feasible,?_⟩
    intro j comp
    have fj : F j ≤ B := by
      by_cases z : knownZero j=true
      · simpa only [F,menuCostReport,z,ite_true] using hB
      · rw [show F j = M*scoreReport (cost j) u w by simp only [F,menuCostReport,z,Bool.false_eq_true,ite_false]]
        rcases comp with yes | slack | cap
        · exact False.elim (z yes)
        · have h := mul_le_mul_of_nonneg_left (bounds j).2.2 hM
          rw [hmean j] at slack
          apply h.trans
          convert slack using 1; ring
        · exact (mul_le_mul_of_nonneg_left (min_le_left ..) hM).trans (by simpa using cap)
    apply (choice.optimal j fj).trans
    apply min_le_min_left
    exact div_le_div_of_nonneg_right ((bounds j).1.2.trans (by linarith [hhi j])) hden.le
  · apply (Finset.sum_le_sum (fun j _ => hj j)).trans
    simp; ring_nf; rfl

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
