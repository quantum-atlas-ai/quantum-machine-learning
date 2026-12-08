module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.CalibrationBlock
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihoodConcentration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confidence amplification of actual finite calibration reports

The median is a computed sorted order statistic, and its tail is evaluated
on the independent product law of the physical blocks.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

open QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- At most a quarter of one-block mass outside a closed interval implies exponential
concentration of the actual sorted median of independent reports about that interval. -/
public theorem medianReport_tail {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (f : X → ℝ) (r : ℕ) (θ e : ℝ) (he : 0 ≤ e)
    (hb : (∑ x ∈ Finset.univ.filter (fun x => e < |f x-θ|), ρ.prob x) ≤ 1/4) :
    ρ.probEvent (fun z : Fin (2*r+1) → X => e < |sortedBlockMedian r (f ∘ z)-θ|) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  let g (x : X) : ℝ := if e < |f x-θ| then 1 else 0
  have hg (x : X) : g x ∈ Set.Icc 0 1 := by unfold g; split <;> constructor <;> norm_num
  have hmean : ρ.expect g ≤ 1/4 := by
    convert hb using 1
    simp [FinDist.expect, g, Finset.sum_filter, mul_ite]
  have htests := FiniteLikelihoodConcentration.average_upper ρ g (2*r+1) 0 1 (1/4)
    (by omega) (by norm_num) (by norm_num) hg
  apply le_trans _ (htests.trans_eq _)
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      have hm := heterogeneous_sorted_median_majority_witness r (f ∘ z) θ e he (Finset.mem_filter.mp hz).2
      have hcard : ((r+1 : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun j => e < |(f ∘ z) j - θ|)).card : ℝ) := by exact_mod_cast hm
      have hs : (∑ i, g (z i)) =
          ((Finset.univ.filter (fun j => e < |(f ∘ z) j - θ|)).card : ℝ) := by
        simp [g, Finset.sum_boole]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold FinDist.avg
      rw [hs]
      apply (le_div_iff₀ (by positivity)).mpr
      push_cast at hcard ⊢
      nlinarith [mul_le_mul_of_nonneg_right hmean (show 0 ≤ 2*(r:ℝ)+1 by positivity)]
    · intro z _ _
      exact Finset.prod_nonneg fun i _ => ρ.nonneg (z i)
  · congr 1
    ring

/-- Joint law of a full iid block before censoring; reports are measurable postprocessings
of these finitely many records. -/
@[expose] public def iidBlockLaw {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X) (m : ℕ) :
    FinDist (Fin m → X) where
  prob := p.probOf
  nonneg z := Finset.prod_nonneg fun i _ => p.nonneg (z i)
  sum_one := p.sum_probOf m

/-- Two endpoint bounds for an actual one-block report yield interval coverage of the
sorted median with an explicit exponential tail. The statement uses all realized reports
and an independent product of complete blocks. -/
public theorem median_of_endpoint_errors {X : Type} [Fintype X] [DecidableEq X] (p : FinDist X)
    (m : ℕ) (f : (Fin m → X) → ℝ) (r : ℕ) (lo hi : ℝ) (horder : lo ≤ hi)
    (hprob : p.probEvent (fun z => f z < lo) + p.probEvent (fun z => hi < f z) ≤ 1/4) :
    (iidBlockLaw p m).probEvent (fun blocks : Fin (2*r+1) → Fin m → X =>
      sortedBlockMedian r (f ∘ blocks) < lo ∨ hi < sortedBlockMedian r (f ∘ blocks)) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  let θ := (lo+hi)/2
  let e := (hi-lo)/2
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hiff (x : ℝ) : e < |x-θ| ↔ x < lo ∨ hi < x := by
    dsimp [e, θ]
    rw [lt_abs]
    constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
  have hb : (∑ z ∈ Finset.univ.filter (fun z => e < |f z - θ|), (iidBlockLaw p m).prob z) ≤ 1/4 := by
    apply le_trans _ hprob
    simp only [iidBlockLaw, FinDist.probEvent, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    have hz : 0 ≤ p.probOf z := Finset.prod_nonneg fun i _ => p.nonneg (z i)
    simp only [hiff]
    by_cases hl : f z < lo <;> by_cases hh : hi < f z <;> simp [hl, hh, hz]
  apply le_trans _ (medianReport_tail (iidBlockLaw p m) f r θ e he hb)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr (Finset.mem_filter.mp hz).2⟩
  · intro z _ _
    exact Finset.prod_nonneg fun i _ => (iidBlockLaw p m).nonneg _

/-- The fixed-tail median certificate on independent complete physical blocks, using
the actual rounded integers, a hard per-block allowance, and the same true risk at both
endpoints. The two numeric premises are explicit resource bounds derived from the tail. -/
public theorem actualMedian_fixedTail {X : Type} [Fintype X] [DecidableEq X]
    (ρ : FinDist X) (D : X → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (p : X → FinDist Bool) (a : X → Bool) (d m r : ℕ) (hm : 0 < m)
    (C s q u target : ℝ) (hs : 0 < s) (hq : 0 < q)
    (htail : ∀ t > 0, marginMass
      (fun x => ρ.prob x * D x) (fun x => bernoulliMargin (p x)) t ≤ C*t^s)
    (horder : priceRisk (fun x => ρ.prob x * D x) p a ≤ target)
    (hscale : (4/3)*(2*(priceRisk (fun x => ρ.prob x * D x) p a +
      prefixResidual (referenceSchedule d) C s d) + 4*u/m) ≤ target)
    (hbudget : 2*Real.exp (-u) + m * blockLedger (fun x => ρ.prob x * D x) p a (referenceSchedule d) d C s / q ≤ 1/4) :
    let sch := referenceSchedule d
    let law := auditRowLaw ρ D hD p (sch.shots d)
    let report := auditReport (realizedCharge a sch d) (realizedFlag a sch d) m q u
    let R := priceRisk (fun x => ρ.prob x * D x) p a
    (iidBlockLaw law m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow X (sch.shots d) =>
      sortedBlockMedian r (report ∘ z) < R ∨ target < sortedBlockMedian r (report ∘ z)) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) := by
  dsimp only
  apply median_of_endpoint_errors _ _ _ r _ _ horder
  have h1 := actualBlock_honest ρ D hD p a d m hm q u
  have h2 := actualBlock_sharp ρ D hD p a d m hm C s q u target hs hq htail hscale
  dsimp only at h1 h2
  linarith

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
