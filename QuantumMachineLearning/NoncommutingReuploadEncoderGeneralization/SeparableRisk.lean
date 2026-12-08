module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.MeasurePopulation
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Topology.Bases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-!
# General input laws and separable training parameters

Finite prefixes of a dense sequence have the same prespecified empirical
width bound. Pointwise continuous bounded losses give continuous population
risks by dominated convergence. The strict bad event is then a countable
increasing union of finite-prefix events, without any additional confidence
price for the prefixes.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.SoftExpertFusionSharedCapacity
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory Topology
open scoped Classical ENNReal

/-- Arbitrary input law and a separably parameterized family. Boundedness and
pointwise continuity are on the actual losses. The deterministic bound K is
needed only for finite restrictions of the score class on unit records. -/
public theorem separable_population_upper {X Θ : Type} [MeasurableSpace X]
    [PseudoMetricSpace Θ] [TopologicalSpace.SeparableSpace Θ] [Nonempty Θ]
    (μ : Measure X) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0<n)
    (f : Θ → X → ℝ) (hf : ∀ θ, Measurable (f θ)) (fb : ∀ θ z, |f θ z| ≤ 1)
    (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0≤L)
    (hg : ∀ θ, Measurable (fun z => loss z (f θ z)))
    (hb : ∀ θ z, loss z (f θ z) ∈ Set.Icc 0 1)
    (hc : ∀ z, Continuous (fun θ => loss z (f θ z)))
    (lip : ∀ z a b, |loss z a - loss z b| ≤ L*|a-b|) {K : ℝ}
    (hK : ∀ (k : ℕ) (ids : Fin (k+1) → Θ) (s : Fin n → X),
      empiricalSignedComplexity (Set.range (fun i => f (ids i))) s ≤ K)
    (u : ℝ) (hu : 0<u) :
    let law := Measure.pi (fun _ : Fin n => μ)
    law.real {s | ∃ θ, 2*L*K+u < (∫ z, loss z (f θ z) ∂μ) -
      FinDist.avg (fun z => loss z (f θ z)) s} ≤ Real.exp (-2*(n:ℝ)*u^2) := by
  classical
  let law := Measure.pi (fun _ : Fin n => μ)
  let g := fun θ z => loss z (f θ z)
  let gap := fun θ (s : Fin n → X) => (∫ z, g θ z ∂μ) - FinDist.avg (g θ) s
  let cutoff := 2*L*K+u
  obtain ⟨ids, dense⟩ := TopologicalSpace.exists_dense_seq Θ
  let e := fun k : ℕ => {s : Fin n → X | ∃ i : Fin (k+1), cutoff < gap (ids i.val) s}
  have contPop : Continuous (fun θ => ∫ z, g θ z ∂μ) := by
    apply continuous_of_dominated (bound := fun _ => (1:ℝ))
    · intro θ; exact (hg θ).aestronglyMeasurable
    · intro θ
      exact ae_of_all _ (fun z => by simpa [g,Real.norm_eq_abs,abs_of_nonneg (hb θ z).1]
        using (hb θ z).2)
    · exact integrable_const _
    · exact ae_of_all _ hc
  have cont (s : Fin n → X) : Continuous (fun θ => gap θ s) := by
    apply contPop.sub
    exact (continuous_finsetSum _ (fun i _ => hc (s i))).div_const _
  have sub : {s : Fin n → X | ∃ θ, cutoff < gap θ s} ⊆ ⋃ k, e k := by
    rintro s ⟨θ,hθ⟩
    obtain ⟨j,hj⟩ := dense.exists_mem_open
      (isOpen_lt (f := fun _ : Θ => cutoff) continuous_const (cont s)) ⟨θ,hθ⟩
    exact Set.mem_iUnion.mpr ⟨j, ⟨j,Nat.lt_succ_self _⟩,hj⟩
  have mono : Monotone e := by
    intro k l h s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨⟨i,lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩,hi⟩
  let prob := Real.exp (-2*(n:ℝ)*u^2)
  have each (k : ℕ) : law.real (e k) ≤ prob := by
    let ff := fun i : Fin (k+1) => f (ids i.val)
    let B := ∫ s, empiricalSignedComplexity (Set.range ff) s ∂law
    have integ := real_integrable_bounded law _ (width_measurable ff (fun i => hf _) n)
      1 (width_bounded ff 1 (fun i => fb _) hn)
    have hav : B ≤ K := by
      calc
        _ ≤ ∫ _ : Fin n → X, K ∂law :=
          integral_mono integ (integrable_const _) (hK k (fun i => ids i.val))
        _ = _ := by simp [law]
    have h := measurable_population_upper μ hn ff (fun i => hf _) (fun i => fb _)
      loss L hL (fun i => hg _) (fun i => hb _) lip u hu
    refine (measureReal_mono ?_).trans h
    rintro s ⟨i,hi⟩
    refine ⟨i,?_⟩
    change 2*L*B+u < gap (ids i.val) s
    exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hav (by positivity)) le_rfl) hi
  have allbound : law (⋃ k, e k) ≤ ENNReal.ofReal prob := by
    rw [mono.measure_iUnion]
    apply iSup_le
    intro k
    have h := ENNReal.ofReal_le_ofReal (each k)
    simpa [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  change law.real {s : Fin n → X | ∃ θ, cutoff < gap θ s} ≤ prob
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ((measure_mono sub).trans allbound)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
