module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MenuOracleComparison

/-!
# The physical oracle's law under a longer shared prefix

The parent uses a terminal scheduled record. Calibration may simulate the same
decision on a different hard cap M. Once each cap bounds every charged path,
both yield exactly the same distribution of the final decision and cost.
This identifies the parent's critical regime with an included candidate.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

private theorem record_expect_prefix (p : FinDist Bool) {m n : ℕ} (h : m ≤ n) (f : (Fin m → Bool) → ℝ) :
    (FiniteInformationDivergence.records p n).expect (fun s => f (recordPrefix h s)) =
      (FiniteInformationDivergence.records p m).expect f := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  change (∑ w : Fin (m+a) → Bool, p.probOf w*f (recordPrefix h w)) = ∑ s, p.probOf s*f s
  rw [← (Fin.appendEquiv (α:=Bool) m a).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  have hrow (r : Fin a → Bool) : p.probOf (Fin.append z r)*f (recordPrefix h (Fin.append z r)) =
      p.probOf r*(p.probOf z*f z) := by
    have hpre : recordPrefix h (Fin.append z r)=z := by funext i; exact Fin.append_left z r i
    rw [hpre]
    have hprod : p.probOf (Fin.append z r)=p.probOf z*p.probOf r := by
      unfold FinDist.probOf; rw [Fin.prod_univ_add]; simp
    rw [hprod]; ring
  change (∑ r : Fin a → Bool, p.probOf (Fin.append z r)*f (recordPrefix h (Fin.append z r))) = _
  simp only [hrow,← Finset.sum_mul,p.sum_probOf,one_mul]

@[expose] public def stoppedPair (sch : ScheduledShots) (k : ℕ) {m : ℕ} (s : Fin m → Bool) : Bool × ℕ :=
  (sch.selectExpert k (streamFromRecord s),sch.usedShots k (streamFromRecord s))

private theorem short_schedule_mean (sch : ScheduledShots) (k : ℕ) (p : FinDist Bool) (f : Bool × ℕ → ℝ)
    {m n : ℕ} (h : m ≤ n) (hcap : ∀ bits, sch.usedShots k bits ≤ m) :
    (FiniteInformationDivergence.records p n).expect (fun s => f (stoppedPair sch k s)) =
      (FiniteInformationDivergence.records p m).expect (fun s => f (stoppedPair sch k s)) := by
  have hh (s : Fin n → Bool) : stoppedPair sch k s = stoppedPair sch k (recordPrefix h s) := by
    have he := sch.decision_and_cost_eq_of_agree k (streamFromRecord s)
      (streamFromRecord (recordPrefix h s)) (by
        intro i hi
        have hm := hi.trans_le (hcap _)
        have hn := hm.trans_le h
        simp [streamFromRecord,recordPrefix,hm,hn])
    exact Prod.ext he.1 he.2
  calc
    _ = (FiniteInformationDivergence.records p n).expect (fun s => f (stoppedPair sch k (recordPrefix h s))) := by
      congr 1; funext s; rw [hh s]
    _ = _ := record_expect_prefix p h (fun s : Fin m → Bool => f (stoppedPair sch k s))

public theorem stopped_mean_same (sch : ScheduledShots) (k M : ℕ) (p : FinDist Bool) (f : Bool × ℕ → ℝ)
    (hM : ∀ bits, sch.usedShots k bits ≤ M) :
    (FiniteInformationDivergence.records p M).expect (fun s => f (stoppedPair sch k s)) =
    (FiniteInformationDivergence.records p (sch.shots k)).expect (fun s => f (stoppedPair sch k s)) := by
  rcases le_total M (sch.shots k) with h | h
  · exact (short_schedule_mean sch k p f h hM).symm
  · exact short_schedule_mean sch k p f h (sch.usedShots_le_terminal k)

public theorem linear_parent_marginals (A k : ℕ) (hA : 0 < A) (M : ℕ) (p : FinDist Bool)
    (hcap : ∀ bits, (linearSchedule A k hA).usedShots k bits ≤ M) :
    let sch := linearSchedule A k hA
    (FiniteInformationDivergence.records p M).expect (fun s =>
      if sch.selectExpert k (streamFromRecord s)=trueExpert p then (0:ℝ) else 1) = linearError A k hA p ∧
    (FiniteInformationDivergence.records p M).expect (fun s =>
      (sch.usedShots k (streamFromRecord s):ℝ)) = linearCost A k hA p := by
  intro sch
  constructor
  · apply (stopped_mean_same sch k M p (fun z => if z.1=trueExpert p then 0 else 1) hcap).trans
    unfold linearError FinDist.probEvent
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro s _
    change p.probOf s*(if sch.selectExpert k (streamFromRecord s)=trueExpert p then (0:ℝ) else 1) =
      (if sch.selectExpert k (streamFromRecord s) ≠ trueExpert p then p.probOf s else 0)
    by_cases e : sch.selectExpert k (streamFromRecord s)=trueExpert p <;> simp [e]
  · exact stopped_mean_same sch k M p (fun z => (z.2:ℝ)) hcap

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
