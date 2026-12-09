module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurablePauliReadout
public import QuantumMachineLearning.Papers.InformationBounds21.CountableAdaptivePaths
public import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalPauliLearning
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Topology.Instances.Matrix

/-!

# A common finite retained set for countable single-copy readouts

For a genuine countably additive POVM with countably many possible labels,
a finite family of input states admits a single truncation with arbitrarily
small discarded Born probability. The retained effects are the same ones
used in the finite POVM for Huang, Kueng, and Preskill's Appendix E.4(b).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Filter MeasureTheory Matrix
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator bitVecEquiv)
open QuantumMachineLearning.Papers.LearningExperiments21 (ConventionalPauliPolicy)
open Qatlib.Papers.NoisyLearn26.MainResults (LayerTree)
open scoped ComplexOrder ENNReal

noncomputable section
@[expose] public section

private theorem singleton_measure_hasSum {D : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (P : CountablePOVM D Ω) : HasSum (fun x : Ω => P.measure {x}) 1 := by
  let E (x : Ω) : Set Ω := {x}
  have hm (x : Ω) : MeasurableSet (E x) := measurableSet_singleton x
  have hd : Pairwise (fun x y => Disjoint (E x) (E y)) :=
    fun _ _ hxy => Set.disjoint_singleton.mpr hxy
  have hsum := P.measure.hasSum_of_disjoint_iUnion (f := E) hm hd
  have htotal : (⋃ x, E x) = Set.univ := by ext x; simp [E]
  rwa [htotal, P.total] at hsum

private theorem singleton_measure_tendsto {D : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (P : CountablePOVM D Ω) :
    Tendsto (fun S : Finset Ω => P.measure (↑S : Set Ω)) atTop (nhds 1) := by
  classical
  have hfinite (S : Finset Ω) : P.measure (↑S : Set Ω) = ∑ x ∈ S, P.measure {x} := by
    let E (x : Ω) : Set Ω := {x}
    change P.measure (↑S : Set Ω) = ∑ x ∈ S, P.measure (E x)
    rw [← P.measure.of_biUnion_finset
      (fun i _ j _ hij => Set.disjoint_singleton.mpr hij)
      (fun x _ => measurableSet_singleton x)]
    have he : (⋃ x ∈ S, E x) = (↑S : Set Ω) := by ext x; simp [E]
    rw [he]
  simp_rw [hfinite]
  exact singleton_measure_hasSum P

/-- A genuine countable outcome POVM has normalized singleton Born weights. -/
theorem countablePauli_born_hasSum {D : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (P : CountablePOVM D Ω) (ρ : Operator D) (hρ : IsDensityOperator ρ) :
    HasSum (fun x : Ω => P.toEvent.born ρ {x}) 1 := by
  let f (A : Operator D) : ℝ := (Matrix.trace (A * ρ)).re
  have hf : Continuous f :=
    Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)
  have hf1 : f 1 = 1 := by dsimp only [f]; rw [Matrix.one_mul, hρ.2, Complex.one_re]
  have hb := (hf.tendsto (1 : Operator D)).comp (singleton_measure_hasSum P)
  rw [hf1] at hb
  have he (S : Finset Ω) :
      ∑ x ∈ S, P.toEvent.born ρ {x} = f (∑ x ∈ S, P.measure {x}) := by
    simp only [f, EventPOVM.born, CountablePOVM.toEvent, Matrix.sum_mul, trace_sum, Complex.re_sum]
  simpa only [HasSum, Function.comp_def, he] using hb

/-- An adaptive policy of actual countable POVMs gives a normalized path kernel
on independent copies of the same density state. -/
def countablePauliBornKernel {D depth : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM D Ω)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) : CountableAdaptiveKernel Ω depth where
  weight i past x := ENNReal.ofReal ((policy i past).toEvent.born ρ {x})
  sum_one i past := by
    have hb := countablePauli_born_hasSum (policy i past) ρ hρ
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun x => (policy i past).toEvent.born_nonneg ρ hρ {x} (measurableSet_singleton x))
      hb.summable, hb.tsum_eq, ENNReal.ofReal_one]

/-- Replace every measured outcome space by one retained alphabet and its
complement. After recording the complement, continue with a fixed fallback
label for choosing subsequent measurements. -/
def retainedCountablePauliPolicy {n depth : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM (2 ^ n) Ω)
    (S : Finset Ω) (fallback : Ω) :
    ConventionalPauliPolicy n depth (Option {x // x ∈ S}) where
  effect i past o :=
    let P := retainedPauliPOVM (policy i (fun j => ((past j).map Subtype.val).getD fallback)) S
    (P.effect o).submatrix (bitVecEquiv n) (bitVecEquiv n)
  pos i past o :=
    let P := retainedPauliPOVM (policy i (fun j => ((past j).map Subtype.val).getD fallback)) S
    (P.effect_posSemidef o).submatrix (bitVecEquiv n)
  complete i past := by
    let P := retainedPauliPOVM (policy i (fun j => ((past j).map Subtype.val).getD fallback)) S
    change (∑ o, Matrix.reindexAlgEquiv ℂ ℂ (bitVecEquiv n).symm (P.effect o)) = 1
    rw [← map_sum, P.effect_sum, map_one]

/-- The Boolean register numbering preserves the trace of a state or effect. -/
theorem countablePauli_trace_bitVec {n : ℕ} (A : Operator (2 ^ n)) :
    (A.submatrix (bitVecEquiv n) (bitVecEquiv n)).trace = A.trace :=
  (bitVecEquiv n).sum_comp fun i => A i i

/-- Born learning tree of the finite policy, with the state written in the
same Boolean register coordinates as its POVM effects. -/
def retainedCountablePauliTree {n depth : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM (2 ^ n) Ω)
    (S : Finset Ω) (fallback : Ω) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ) :
    LayerTree (Option {x // x ∈ S}) depth :=
  (retainedCountablePauliPolicy (n := n) policy S fallback).learningTree
    (ρ.submatrix (bitVecEquiv n) (bitVecEquiv n)) (hρ.1.submatrix (bitVecEquiv n))
    ((countablePauli_trace_bitVec ρ).trans hρ.2)

/-- On a wholly retained path, finite coarsening preserves every original
conditional Born weight and therefore the exact ordered path probability. -/
theorem retainedCountablePauliPolicy_pathWeight {n depth : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM (2 ^ n) Ω)
    (S : Finset Ω) (fallback : Ω) (ρ : Operator (2 ^ n)) (hρ : IsDensityOperator ρ)
    (path : Fin depth → {x // x ∈ S}) :
    ENNReal.ofReal ((retainedCountablePauliTree (n := n) policy S fallback ρ hρ).pathProb
      (fun i => some (path i))) =
      countablePathWeight (countablePauliBornKernel policy ρ hρ) (fun i => (path i).val) := by
  rw [← countablePathWeight_ofLayerTree]
  apply Finset.prod_congr rfl
  intro i _
  let P := policy i (countablePathPrefix (fun j => (path j).val) i)
  let E := P.measure ({(path i).val} : Set Ω)
  change ENNReal.ofReal (((E.submatrix (bitVecEquiv n) (bitVecEquiv n)) *
    (ρ.submatrix (bitVecEquiv n) (bitVecEquiv n))).trace.re) =
    ENNReal.ofReal (E * ρ).trace.re
  rw [Matrix.submatrix_mul_equiv, countablePauli_trace_bitVec]

/-- A finite family of states admits one physical finite-outcome policy of
the same depth whose wholly retained paths carry at least the requested mass
on each state and have the original path probabilities. -/
theorem retainedCountablePauliPolicy_common_mass {n depth : ℕ} {Ω J : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] [Finite J]
    (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM (2 ^ n) Ω)
    (fallback : Ω) (ρ : J → Operator (2 ^ n)) (hρ : ∀ j, IsDensityOperator (ρ j))
    {a : ℝ≥0∞} (ha : a < 1) :
    ∃ S : Finset Ω, ∀ j, a < ∑ path : Fin depth → {x // x ∈ S},
      ENNReal.ofReal ((retainedCountablePauliTree (n := n) policy S fallback (ρ j) (hρ j)).pathProb (fun i => some (path i))) := by
  obtain ⟨S, hS⟩ := countablePathWeight_common_finite_alphabet
    (fun j => countablePauliBornKernel policy (ρ j) (hρ j)) ha
  exact ⟨S, fun j => by simpa only [retainedCountablePauliPolicy_pathWeight] using hS j⟩

/-- A common finite set of labels retains all but ε of the Born probability
for every member of a finite ensemble of possible input states. -/
theorem countablePauli_common_finite_tail {D : ℕ} {Ω J : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] [Finite J]
    (P : CountablePOVM D Ω) (ρ : J → Operator D) (hρ : ∀ j, IsDensityOperator (ρ j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Ω, ∀ j, (povmRecordLaw (retainedPauliPOVM P S) (ρ j) (hρ j)).prob none < ε := by
  classical
  have ht := singleton_measure_tendsto P
  have hlarge (j : J) : ∀ᶠ S : Finset Ω in atTop, 1 - ε < P.toEvent.born (ρ j) (↑S : Set Ω) := by
    let f (A : Operator D) : ℝ := (Matrix.trace (A * ρ j)).re
    have hf : Continuous f :=
      Complex.continuous_re.comp ((continuous_id.matrix_mul continuous_const).matrix_trace)
    have hf1 : f 1 = 1 := by dsimp only [f]; rw [Matrix.one_mul, (hρ j).2, Complex.one_re]
    have hb := (hf.tendsto (1 : Operator D)).comp ht
    rw [hf1] at hb
    exact hb.eventually (eventually_gt_nhds (sub_lt_self 1 hε))
  obtain ⟨S, hS⟩ := (Filter.eventually_all.2 hlarge).exists
  refine ⟨S, fun j => ?_⟩
  rw [retainedPauliPOVM_born, retainedPauliEvent,
    P.toEvent.born_complement (ρ j) (hρ j) (↑S : Set Ω) S.measurableSet]
  linarith [hS j]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
