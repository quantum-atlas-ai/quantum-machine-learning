module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MeasureAudit
import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.TestingResources

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- No finiteness of the input distribution is assumed by the physical median consumer. -/
example {X : Type} [MeasurableSpace X] (P : AuditPopulation X) (d m r : ℕ)
    (ε C s q : ℝ) (hε : 0 < ε) (hC : 0 ≤ C) (hs : 0 < s) (hq : 0 < q)
    (hm : 1 ≤ (m:ℝ)*ε) (hm' : (m:ℝ)*ε ≤ 2) (hd : 100000*(4:ℝ)^d ≤ q)
    (hr : P.risk ≤ ε) (ht : P.Tail C s)
    (hbias : tailFactor C s * marginThreshold d ^ s ≤ ε)
    (hbudget : 64*normalWork d C s ≤ ε*q) :
    let sch := referenceSchedule d
    let row := P.records (sch.shots d)
    let report := auditReport (realizedCharge id sch d) (realizedFlag id sch d) m q (Real.log 64)
    (iidBlockLaw row m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow Bool (sch.shots d) =>
      sortedBlockMedian r (report ∘ z) < P.risk ∨ 32*ε < sortedBlockMedian r (report ∘ z)) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) :=
  P.rate d m r ε C s q hε hC hs hq hm hm' hd hr ht hbias hbudget

/-- Even unlimited remeasurement cannot separate two coupled reports on a completely
missing exceptional calibration feature. -/
example {I S : Type} [Fintype I] [Fintype S] (features : FinDist I)
    (seeds : FinDist S) (n : ℕ) (target : I) (nullLow altLow : (Fin n → I) → S → Bool)
    (h : ∀ z, (∀ i, z i ≠ target) → ∀ s, nullLow z s = altLow z s) :
    (1-features.prob target)^n ≤ ∑ z : Fin n → I, features.probOf z *
      seeds.expect (fun s => (if nullLow z s then 0 else 1) + (if altLow z s then 1 else 0)) := by
  have hc := missing_address_inputs features seeds n (fun i => i=target) nullLow altLow h
  simp only [Finset.sum_filter] at hc
  have hf : (∑ x : I, if x=target then features.prob x else 0) = features.prob target := by
    rw [Finset.sum_eq_single target]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  convert hc using 2
  congr 1
  exact hf.symm

#print axioms AuditPopulation.rate
#print axioms AuditPopulation.block_honest
#print axioms gaussian_margin_integral
#print axioms addressed_shells_lower
#print axioms missing_address_inputs
