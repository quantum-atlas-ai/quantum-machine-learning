module

public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuxiliaryTree
public import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.HiddenOccupancy
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite-shot access and resampling under the common product prior

A bounded adaptive auditor may stop with either global report or request
another public address on each complete history. Private randomness and the
free input identities induce a distribution over a finite set of pure plans.
Conditioning one latent Bernoulli mean within its original independent product
law preserves all other addresses and the program seed distribution.

-/

open scoped BigOperators Classical
open MeasureTheory
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration.AuditTree

namespace QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- All pure policies of the specified shot horizon. -/
@[expose] public def QueryPlan (I : Type) : ℕ → Type
  | 0 => Bool
  | n+1 => Bool ⊕ (I × QueryPlan I n × QueryPlan I n)

public noncomputable instance {I : Type} [Fintype I] (n : ℕ) : Fintype (QueryPlan I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ n ih => letI := ih; exact inferInstanceAs (Fintype (Bool ⊕ (I × QueryPlan I n × QueryPlan I n)))

/-- Execute a plan according to each successive observed bit. -/
@[expose] public def QueryPlan.tree {I : Type} : (n : ℕ) → QueryPlan I n → AuditTree I
  | 0,b => .report b
  | _+1,.inl b => .report b
  | n+1,.inr (i,l,r) => .query i (tree n l) (tree n r)

/-- Compile the next visible-history action of a randomized procedure with its seed held
fixed. The final flag is allowed to depend on the complete address-and-outcome history. -/
@[expose] public def QueryPlan.ofHistory {I Ω : Type} (next : Ω → List (I × Bool) → Bool ⊕ I)
    (last : Ω → List (I × Bool) → Bool) (ω : Ω) : (n : ℕ) → List (I × Bool) → QueryPlan I n
  | 0,w => last ω w
  | n+1,w => match next ω w with
    | .inl b => .inl b
    | .inr i => .inr (i,ofHistory next last ω n (w++[(i,false)]),ofHistory next last ω n (w++[(i,true)]))

/-- The seed may have an arbitrary measurable probability law; its induced finite plan law
retains every observable probability at finite horizon. -/
@[expose] public noncomputable def planLaw {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (make : Ω → QueryPlan I n)
    (hm : ∀ z, MeasurableSet (make ⁻¹' {z})) : FinDist (QueryPlan I n) where
  prob z := μ.real (make ⁻¹' {z})
  nonneg _ := measureReal_nonneg
  sum_one := by simpa using sum_measureReal_preimage_singleton (μ:=μ) Finset.univ (fun z _ => hm z)

public theorem plan_cost {I : Type} (p : I → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1) (n : ℕ) (z : QueryPlan I n) :
    charge p (fun _ => 1) (QueryPlan.tree n z) ≤ n := by
  induction n with
  | zero => simp [QueryPlan.tree,charge]
  | succ n ih =>
    change Bool ⊕ (I × QueryPlan I n × QueryPlan I n) at z
    rcases z with b | ⟨i,l,r⟩
    · simp [QueryPlan.tree,charge]; positivity
    · simp [QueryPlan.tree,charge,BernoulliPolicy.bitMass]
      nlinarith [mul_le_mul_of_nonneg_left (ih l) (sub_nonneg.mpr (hp i).2.le),
        mul_le_mul_of_nonneg_left (ih r) (hp i).1.le]

/-- Exact independence at one coordinate of an originally sampled latent world. -/
private theorem prior_split {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (n : ℕ) (i : Fin (n+1)) (f : (Fin (n+1) → X) → ℝ) :
    (FiniteInformationDivergence.records ρ (n+1)).expect f =
     ∑ a, ρ.prob a * ∑ w : Fin n → X, ρ.probOf w * f (i.insertNth a w) := by
  change (∑ w : Fin (n+1) → X, ρ.probOf w * f w) = _
  rw [← (i.insertNthEquiv (fun _ => X)).sum_comp (fun w => ρ.probOf w*f w),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change (∏ j, ρ.prob (Fin.insertNth (α:=fun _ => X) i a w j))*f (Fin.insertNth (α:=fun _ => X) i a w) = _
  rw [Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,FinDist.probOf,mul_assoc]

/-- Averaging all replacements of the chosen coordinate returns exactly the original product law. -/
public theorem prior_resample {X : Type} [Fintype X] [DecidableEq X] (ρ : FinDist X)
    (n : ℕ) (i : Fin (n+1)) (f : (Fin (n+1) → X) → ℝ) :
    (FiniteInformationDivergence.records ρ (n+1)).expect f = ρ.expect (fun a =>
      (FiniteInformationDivergence.records ρ (n+1)).expect (fun w => f (Function.update w i a))) := by
  rw [prior_split ρ n i f]
  unfold FinDist.expect
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := prior_split ρ n i (fun w => f (Function.update w i a))
  simp only [Fin.update_insertNth,← Finset.sum_mul,ρ.sum_one,one_mul] at h
  exact h.symm

/-- Full probability law of independent finitely represented private randomness and
independently sampled hidden addresses. Zero-weight seeds are allowed. -/
@[expose] public noncomputable def productLaw {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) : FinDist (X × Y) where
  prob z := p.prob z.1*q.prob z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_one := by rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum,p.sum_one,q.sum_one]

public theorem product_expect {X Y : Type} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (f : X × Y → ℝ) :
    (productLaw p q).expect f = p.expect (fun x => q.expect (fun y => f (x,y))) := by
  simp only [FinDist.expect,productLaw,Fintype.sum_prod_type,Finset.mul_sum,mul_assoc]

end QuantumMachineLearning.FiniteShotRoutingRiskCalibration
