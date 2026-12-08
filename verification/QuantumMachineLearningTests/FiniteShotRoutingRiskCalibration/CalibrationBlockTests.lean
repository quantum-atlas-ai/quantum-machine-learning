module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.MedianReport

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Strict test at the calibration log threshold and on the actual split row distribution. -/
example {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X) (D : X → ℝ)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (p : X → FinDist Bool) (a : X → Bool)
    (d m : ℕ) (hm : 0 < m) (q : ℝ) :
    let sch := referenceSchedule d
    let law := auditRowLaw ρ D hD p (sch.shots d)
    law.probEvent (fun z : Fin m → AuditRow X (sch.shots d) =>
      auditReport (realizedCharge a sch d) (realizedFlag a sch d) m q (Real.log 64) z <
      priceRisk (fun x => ρ.prob x * D x) p a) ≤ Real.exp (-(Real.log 64)) :=
  actualBlock_honest ρ D hD p a d m hm q (Real.log 64)

/-- Apply the median guarantee to the manuscript's target 32 epsilon using only finite
ledger and loss-weighted tail premises on the fixed input law. -/
example {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X) (D : X → ℝ)
    (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (p : X → FinDist Bool) (a : X → Bool)
    (d m r : ℕ) (hm : 0 < m) (C s q ε : ℝ) (hs : 0 < s) (hq : 0 < q)
    (ht : ∀ t > 0, marginMass (fun x => ρ.prob x * D x) (fun x => bernoulliMargin (p x)) t ≤ C*t^s)
    (ho : priceRisk (fun x => ρ.prob x * D x) p a ≤ 32*ε)
    (hscale : (4/3)*(2*(priceRisk (fun x => ρ.prob x * D x) p a +
      prefixResidual (referenceSchedule d) C s d) + 4*(Real.log 64)/m) ≤ 32*ε)
    (hbudget : 2*Real.exp (-(Real.log 64)) +
      m*blockLedger (fun x => ρ.prob x * D x) p a (referenceSchedule d) d C s/q ≤ 1/4) :
    let sch := referenceSchedule d
    let law := auditRowLaw ρ D hD p (sch.shots d)
    let report := auditReport (realizedCharge a sch d) (realizedFlag a sch d) m q (Real.log 64)
    let R := priceRisk (fun x => ρ.prob x * D x) p a
    (iidBlockLaw law m).probEvent (fun z : Fin (2*r+1) → Fin m → AuditRow X (sch.shots d) =>
      sortedBlockMedian r (report ∘ z) < R ∨ 32*ε < sortedBlockMedian r (report ∘ z)) ≤
      Real.exp (-((2*r+1:ℕ):ℝ)/8) :=
  actualMedian_fixedTail ρ D hD p a d m r hm C s q (Real.log 64) (32*ε) hs hq ht ho hscale hbudget

#print axioms fixedTail_block_clip
#print axioms actualBlock_honest
#print axioms actualBlock_sharp
#print axioms actualMedian_fixedTail
