module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ReferenceCharge
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.ReferenceSchedule
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.BlockConfidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A block drawn from the joint input, retention and measurement law

The row includes its candidate orientation (in the input type), its independent
price coin and its Bernoulli reference prefix. Fixed-tail budget overflow
therefore refers to the same physical records as the one-sided flags.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- One work row records the input, its price coin, and all potentially reachable bits. -/
public abbrev AuditRow (X : Type) (n : ℕ) := X × Bool × (Fin n → Bool)

/-- The joint row law. Unread bits can be generated lazily, since the two split factors
are conditionally independent given the input and the recorded orientation. -/
@[expose] public noncomputable def auditRowLaw {X : Type} [Fintype X] (ρ : FinDist X)
    (D : X → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (p : X → FinDist Bool) (n : ℕ) :
    FinDist (AuditRow X n) where
  prob z := ρ.prob z.1 * (if z.2.1 then D z.1 else 1-D z.1) * (p z.1).probOf z.2.2
  nonneg z := by
    apply mul_nonneg (mul_nonneg (ρ.nonneg _) _)
    · exact Finset.prod_nonneg fun i _ => (p z.1).nonneg _
    · split <;> first | exact (hD _).1 | exact sub_nonneg.mpr (hD _).2
  sum_one := by
    simp only [AuditRow, Fintype.sum_prod_type, ← Finset.mul_sum, FinDist.sum_probOf,
      mul_one, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    calc
      _ = ∑ x, ρ.prob x := by apply Finset.sum_congr rfl; intro x _; ring
      _ = 1 := ρ.sum_one

/-- Unretained rows use zero preparations; a retained row pays its actual prefix cost. -/
@[expose] public noncomputable def realizedCharge {X : Type} (a : X → Bool) (sch : ScheduledShots)
    (K : ℕ) (z : AuditRow X (sch.shots K)) : ℝ :=
  if z.2.1 then rowCharge sch (a z.1) (streamFromRecord z.2.2) K else 0

/-- A row's actual reference charge is nonnegative on every possible master record. -/
public theorem rowCharge_nonnegative (sch : ScheduledShots) (a : Bool) (bits : ℕ → Bool) (k : ℕ) :
    0 ≤ rowCharge sch a bits k := by
  induction k with
  | zero => exact Nat.cast_nonneg _
  | succ j ih =>
    rw [rowCharge]
    apply add_nonneg ih
    split
    · exact le_rfl
    · unfold extraShots
      apply sub_nonneg.mpr
      exact_mod_cast sch.increasing (Nat.le_succ j)

/-- The same row law gives the price-thinned expected number of repeated preparations. -/
public theorem realizedCharge_expect {X : Type} [Fintype X] (ρ : FinDist X) (D : X → ℝ)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (p : X → FinDist Bool) (a : X → Bool)
    (sch : ScheduledShots) (K : ℕ) :
    (auditRowLaw ρ D hD p (sch.shots K)).expect (realizedCharge a sch K) =
      ∑ x, (ρ.prob x * D x) * ∑ z : Fin (sch.shots K) → Bool, (p x).probOf z *
        rowCharge sch (a x) (streamFromRecord z) K := by
  simp only [FinDist.expect, auditRowLaw, AuditRow, Fintype.sum_prod_type,
    Fintype.sum_bool, realizedCharge, Bool.false_eq_true, ite_true, ite_false, mul_zero,
    Finset.sum_const_zero, add_zero, mul_assoc, ← Finset.mul_sum]

/-- Hard-cap exhaustion on m iid physical rows is controlled by the fixed weighted margin
tail, the candidate's true misrouting risk, and the actual incremental stage charges. -/
public theorem fixedTail_block_clip {X : Type} [Fintype X] [DecidableEq X]
    (ρ : FinDist X) (D : X → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (p : X → FinDist Bool) (a : X → Bool) (sch : ScheduledShots) (K m : ℕ) (C s q : ℝ)
    (hs : 0 < s) (hq : 0 < q)
    (htail : ∀ u > 0, marginMass (fun x => ρ.prob x * D x) (fun x => bernoulliMargin (p x)) u ≤ C*u^s) :
    (auditRowLaw ρ D hD p (sch.shots K)).probEvent (fun z : Fin m → AuditRow X (sch.shots K) =>
      q < ∑ i, realizedCharge a sch K (z i)) ≤
      m * (((∑ x, ρ.prob x * D x) * sch.shots 0) + ∑ j ∈ Finset.range K,
        extraShots sch j * (priceRisk (fun x => ρ.prob x * D x) p a + prefixResidual sch C s j)) / q := by
  have h := hardCap_clip_probability (auditRowLaw ρ D hD p (sch.shots K)) (realizedCharge a sch K)
    (by
      intro z
      unfold realizedCharge
      split
      · exact rowCharge_nonnegative ..
      · exact le_rfl) m q hq
  rw [realizedCharge_expect] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ hq.le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact populationCharge_upper _ (fun x => mul_nonneg (ρ.nonneg x) (hD x).1) p a sch K C s hs htail

/-- Observable flag returned on the actual row. -/
@[expose] public noncomputable def realizedFlag {X : Type} (a : X → Bool) (sch : ScheduledShots)
    (K : ℕ) (z : AuditRow X (sch.shots K)) : Bool :=
  z.2.1 && decide (¬ agreed sch K (a z.1) (streamFromRecord z.2.2))

/-- Averaging the actual indicator under the joint row law gives exactly the
loss-weighted conditional flag mean, also when D vanishes or is fractional. -/
public theorem realizedFlag_expect {X : Type} [Fintype X] (ρ : FinDist X) (D : X → ℝ)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (p : X → FinDist Bool) (a : X → Bool)
    (sch : ScheduledShots) (K : ℕ) :
    (auditRowLaw ρ D hD p (sch.shots K)).expect
      (fun z => if realizedFlag a sch K z then (1:ℝ) else 0) =
      ∑ x, (ρ.prob x * D x) * flagProbability sch K (p x) (a x) := by
  unfold FinDist.expect flagProbability FinDist.probEvent
  simp only [auditRowLaw, AuditRow, Fintype.sum_prod_type, Fintype.sum_bool,
    realizedFlag, Bool.true_and, Bool.false_and, Bool.false_eq_true,
    decide_eq_true_eq, ite_true, ite_false, mul_zero, Finset.sum_const_zero,
    add_zero, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : agreed sch K (a x) (streamFromRecord z) <;> simp [h, mul_assoc]

/-- Clipping a block can only increase its risk upper bound. -/
@[expose] public noncomputable def auditReport {X : Type} (cost : X → ℝ) (v : X → Bool)
    (m : ℕ) (q u : ℝ) (z : Fin m → X) : ℝ :=
  if q < ∑ i, cost (z i) then 1 else
    min 1 ((4/3) * min 1 (2*(Real.log 2 * flaggedCount (v ∘ z) + u)/m))

/-- One complete block has valid risk coverage even on laws where its hard budget
is always exhausted. The risk assumption relates only to its actual uncensored flag mean. -/
public theorem blockReport_honest {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (cost : X → ℝ) (v : X → Bool) (m : ℕ) (hm : 0 < m) (q u R : ℝ)
    (hR : R ≤ 1) (hflag : (3/4)*R ≤ ρ.expect (fun x => if v x then (1:ℝ) else 0)) :
    ρ.probEvent (fun z : Fin m → X => auditReport cost v m q u z < R) ≤ Real.exp (-u) := by
  apply le_trans _ (physical_flag_tails ρ v m u).1
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    have h := (Finset.mem_filter.mp hz).2
    change auditReport cost v m q u z < R at h
    unfold auditReport at h
    split at h
    · linarith
    · have hmin : 4/3 * min 1 (2*(Real.log 2 * flaggedCount (v ∘ z) + u)/m) < R := by
        rcases lt_or_ge (4/3 * min 1 (2*(Real.log 2 * flaggedCount (v ∘ z) + u)/m)) 1 with ha | ha
        · simpa [min_eq_right ha.le] using h
        · rw [min_eq_left ha] at h; linarith
      have hraw : 2*(Real.log 2 * flaggedCount (v ∘ z) + u)/m <
          ρ.expect (fun x => if v x then (1:ℝ) else 0) := by
        by_cases hb : 2*(Real.log 2 * flaggedCount (v ∘ z) + u)/m ≤ 1
        · rw [min_eq_right hb] at hmin
          linarith
        · rw [min_eq_left (le_of_not_ge hb)] at hmin
          linarith
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, by simpa [mul_comm] using (div_lt_iff₀ (Nat.cast_pos.mpr hm)).mp hraw⟩
  · intro z _ _
    exact Finset.prod_nonneg fun i _ => ρ.nonneg (z i)

/-- The block cannot report a large upper endpoint unless it clips its budget or its
observed flag count exceeds the upper multiplicative threshold. -/
public theorem blockReport_sharp {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (cost : X → ℝ) (hc : ∀ x, 0 ≤ cost x) (v : X → Bool) (m : ℕ) (hm : 0 < m)
    (q u target : ℝ) (hq : 0 < q)
    (hscale : (4/3)*(2 * ρ.expect (fun x => if v x then (1:ℝ) else 0) + 4*u/m) ≤ target) :
    ρ.probEvent (fun z : Fin m → X => target < auditReport cost v m q u z) ≤
      m * ρ.expect cost / q + Real.exp (-u) := by
  let μ := ρ.expect (fun x => if v x then (1:ℝ) else 0)
  let over (z : Fin m → X) := q < ∑ i, cost (z i)
  let countHigh (z : Fin m → X) := (m:ℝ)*μ+u < Real.log 2 * flaggedCount (v ∘ z)
  have hsub (z : Fin m → X) (hr : target < auditReport cost v m q u z) : over z ∨ countHigh z := by
    by_contra! hn
    have hoff : ¬ q < ∑ i, cost (z i) := hn.1
    have hcnt : Real.log 2 * flaggedCount (v ∘ z) ≤ (m:ℝ)*μ+u := le_of_not_gt hn.2
    have hmean : 2*(Real.log 2 * flaggedCount (v ∘ z)+u)/m ≤ 2*μ+4*u/m := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
      field_simp [Nat.cast_ne_zero.mpr hm.ne']
      nlinarith
    have hraw : auditReport cost v m q u z ≤ (4/3)*(2*μ+4*u/m) := by
      unfold auditReport
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hoff h))]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans hmean) (by norm_num))
    exact (not_lt_of_ge (hraw.trans hscale)) hr
  have hprob : ρ.probEvent (fun z : Fin m → X => target < auditReport cost v m q u z) ≤
      ρ.probEvent over + ρ.probEvent countHigh := by
    simp only [FinDist.probEvent, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have hz : 0 ≤ ρ.probOf z := Finset.prod_nonneg fun i _ => ρ.nonneg (z i)
    by_cases hr : target < auditReport cost v m q u z
    · rcases hsub z hr with h | h <;> simp [hr, h] <;> split <;> linarith
    · simp [hr]; positivity
  exact hprob.trans (add_le_add (hardCap_clip_probability ρ cost hc m q hq)
    (physical_flag_tails ρ v m u).2)

/-- The fixed-tail upper mean ledger from the same weighted population and stage schedule. -/
@[expose] public noncomputable def blockLedger {X : Type} [Fintype X] (w : X → ℝ)
    (p : X → FinDist Bool) (a : X → Bool) (sch : ScheduledShots) (d : ℕ) (C s : ℝ) : ℝ :=
  (∑ x, w x) * sch.shots 0 + ∑ j ∈ Finset.range d,
    extraShots sch j * (priceRisk w p a + prefixResidual sch C s j)

/-- The rounded physical audit has distribution-free upper coverage for its true fresh-input
risk, at every finite budget, including blocks returning one on exhaustion. -/
public theorem actualBlock_honest {X : Type} [Fintype X] [DecidableEq X]
    (ρ : FinDist X) (D : X → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (p : X → FinDist Bool) (a : X → Bool) (d m : ℕ) (hm : 0 < m) (q u : ℝ) :
    let sch := referenceSchedule d
    let law := auditRowLaw ρ D hD p (sch.shots d)
    let R := priceRisk (fun x => ρ.prob x * D x) p a
    law.probEvent (fun z : Fin m → AuditRow X (sch.shots d) =>
      auditReport (realizedCharge a sch d) (realizedFlag a sch d) m q u z < R) ≤ Real.exp (-u) := by
  dsimp only
  let w (x : X) := ρ.prob x * D x
  have hw (x : X) : 0 ≤ w x := mul_nonneg (ρ.nonneg _) (hD _).1
  apply blockReport_honest _ _ _ m hm q u
  · calc
      _ ≤ ∑ x, ρ.prob x := by
        apply Finset.sum_le_sum
        intro x _
        split
        · exact ρ.nonneg _
        · exact (mul_le_mul_of_nonneg_left (hD _).2 (ρ.nonneg _)).trans_eq (mul_one _)
      _ = 1 := ρ.sum_one
  · rw [realizedFlag_expect]
    have hsp := reference_error_sum d
    have h := priceRisk_lower w hw p a (referenceSchedule d) d (1/4) (by linarith)
    convert h using 2
    norm_num

/-- On the same actual block, a target exceeding the explicit sharpness threshold fails
with at most its clipping price plus the upper count tail. -/
public theorem actualBlock_sharp {X : Type} [Fintype X] [DecidableEq X]
    (ρ : FinDist X) (D : X → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (p : X → FinDist Bool) (a : X → Bool) (d m : ℕ) (hm : 0 < m)
    (C s q u target : ℝ) (hs : 0 < s) (hq : 0 < q)
    (htail : ∀ t > 0, marginMass (fun x => ρ.prob x * D x) (fun x => bernoulliMargin (p x)) t ≤ C*t^s)
    (hscale : (4/3)*(2*(priceRisk (fun x => ρ.prob x * D x) p a +
      prefixResidual (referenceSchedule d) C s d) + 4*u/m) ≤ target) :
    let sch := referenceSchedule d
    let law := auditRowLaw ρ D hD p (sch.shots d)
    law.probEvent (fun z : Fin m → AuditRow X (sch.shots d) =>
      target < auditReport (realizedCharge a sch d) (realizedFlag a sch d) m q u z) ≤
        m * blockLedger (fun x => ρ.prob x * D x) p a sch d C s / q + Real.exp (-u) := by
  dsimp only
  let sch := referenceSchedule d
  let w (x : X) := ρ.prob x * D x
  let law := auditRowLaw ρ D hD p (sch.shots d)
  have hw (x : X) : 0 ≤ w x := mul_nonneg (ρ.nonneg _) (hD _).1
  have hmu := priceRisk_upper w hw p a sch d C s hs htail
  have hc := populationCharge_upper w hw p a sch d C s hs htail
  have hnonneg (z : AuditRow X (sch.shots d)) : 0 ≤ realizedCharge a sch d z := by
    unfold realizedCharge
    split
    · exact rowCharge_nonnegative ..
    · exact le_rfl
  apply (blockReport_sharp law _ hnonneg (realizedFlag a sch d) m hm q u target hq ?_).trans
  · apply add_le_add _ le_rfl
    apply div_le_div_of_nonneg_right _ hq.le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (realizedCharge_expect ρ D hD p a sch d).le.trans hc
  · dsimp only [law]
    rw [realizedFlag_expect]
    change (4/3)*(2*(∑ x, w x * flagProbability sch d (p x) (a x)) + 4*u/m) ≤ target
    apply le_trans _ hscale
    unfold prefixResidual
    change _ ≤ (4/3)*(2*(priceRisk w p a + _) + 4*u/m)
    linarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
