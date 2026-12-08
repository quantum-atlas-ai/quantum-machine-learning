module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.PriorProtocol
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Complete-history policies and public anchor queries

The deterministic anchor can be queried by an arbitrary source program. Its
only possible outcome is simulated before constructing the law on bounded
active-address plans. Integrating a coded plan over an arbitrary private seed
agrees with the finite law used in the testing theorem.

-/

open scoped BigOperators Classical
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

@[expose] public def QueryPlan.pad {I : Type} : (n : ℕ) → QueryPlan I n → QueryPlan I (n+1)
  | 0,b => .inl b
  | _+1,.inl b => .inl b
  | n+1,.inr (i,l,r) => .inr (i,pad n l,pad n r)

public theorem QueryPlan.tree_pad {I : Type} (n : ℕ) (z : QueryPlan I n) :
    QueryPlan.tree (n+1) (QueryPlan.pad n z) = QueryPlan.tree n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool ⊕ (I × QueryPlan I n × QueryPlan I n) at z
    rcases z with b | ⟨i,l,r⟩
    · rfl
    · simp [QueryPlan.pad,QueryPlan.tree,ih]

/-- Remove every measurement of the distinguished known-zero public anchor. -/
@[expose] public def QueryPlan.stripAnchor {I : Type} : (n : ℕ) → QueryPlan (Option I) n → QueryPlan I n
  | 0,b => b
  | _+1,.inl b => .inl b
  | n+1,.inr (none,l,_) => QueryPlan.pad n (stripAnchor n l)
  | n+1,.inr (some i,l,r) => .inr (i,stripAnchor n l,stripAnchor n r)

public theorem QueryPlan.anchor_replay {I : Type} (p c : I → ℝ) (r : Bool → ℝ) (n : ℕ)
    (z : QueryPlan (Option I) n) :
    value p c r (QueryPlan.tree n (QueryPlan.stripAnchor n z)) =
      value (fun j => j.elim 0 p) (fun j => j.elim 0 c) r (QueryPlan.tree n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Bool ⊕ (Option I × QueryPlan (Option I) n × QueryPlan (Option I) n) at z
    rcases z with b | ⟨i,l,q⟩
    · rfl
    · cases i with
      | none => simp [QueryPlan.stripAnchor,QueryPlan.tree_pad,QueryPlan.tree,AuditTree.value,ih]
      | some i => simp [QueryPlan.stripAnchor,QueryPlan.tree,AuditTree.value,ih]

/-- The plan expectation is the actual integral over the original arbitrary seed law. -/
public theorem plan_expect_integral {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (make : Ω → QueryPlan I n)
    (hm : ∀ z, MeasurableSet (make ⁻¹' {z})) (f : QueryPlan I n → ℝ) :
    (planLaw μ n make hm).expect f = ∫ ω, f (make ω) ∂μ := by
  let g := fun z : QueryPlan I n => (make ⁻¹' {z}).indicator (fun _ => f z)
  have hval (ω : Ω) : f (make ω) = ∑ z, g z ω := by
    classical
    simp [g,Set.indicator,eq_comm]
  have hi (z : QueryPlan I n) : Integrable (g z) μ := (integrable_const _).indicator (hm z)
  have hg (z : QueryPlan I n) : ∫ ω, g z ω ∂μ = μ.real (make ⁻¹' {z})*f z := by
    simpa only [g,smul_eq_mul] using integral_indicator_const (μ:=μ) (f z) (hm z)
  simp_rw [hval]
  rw [integral_finsetSum Finset.univ (fun z _ => hi z)]
  simp only [hg,FinDist.expect,planLaw]

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
