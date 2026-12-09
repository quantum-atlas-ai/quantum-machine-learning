module

public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!

# Finite rectangle approximations to measurable transcript events

At an adaptive step the next outcome is generally correlated with the history.
The approximation of an event by finitely many history and outcome rectangles
works for its finite joint law, including correlated laws.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Set MeasureTheory
open scoped ENNReal symmDiff

noncomputable section
@[expose] public section

/-- The boxes of the product measurable space form a semiring of sets. -/
private theorem measurable_transcript_rectangles_semiring (H X : Type)
    [MeasurableSpace H] [MeasurableSpace X] :
    IsSetSemiring (Set.image2 (· ×ˢ ·)
      {s : Set H | MeasurableSet s} {t : Set X | MeasurableSet t}) where
  empty_mem := by
    exact ⟨∅, MeasurableSet.empty, Set.univ, MeasurableSet.univ, Set.empty_prod⟩
  inter_mem := by
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨s ∩ a, hs.inter ha, t ∩ b, ht.inter hb, Set.prod_inter_prod.symm⟩
  sdiff_eq_sUnion' := by
    classical
    rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨a, ha, b, hb, rfl⟩
    let u := (s \ a) ×ˢ t
    let v := (s ∩ a) ×ˢ (t \ b)
    have hu : u ∈ Set.image2 (· ×ˢ ·)
        {s : Set H | MeasurableSet s} {t : Set X | MeasurableSet t} :=
      ⟨s \ a, hs.diff ha, t, ht, rfl⟩
    have hv : v ∈ Set.image2 (· ×ˢ ·)
        {s : Set H | MeasurableSet s} {t : Set X | MeasurableSet t} :=
      ⟨s ∩ a, hs.inter ha, t \ b, ht.diff hb, rfl⟩
    have hd : Disjoint u v := Set.disjoint_left.mpr fun _ hz hq => hz.1.2 hq.1.2
    refine ⟨{u, v}, ?_, ?_, ?_⟩
    · simpa only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
        Set.singleton_subset_iff] using And.intro hu hv
    · intro c hc d hd' hn
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hc hd'
      rcases hc with rfl | rfl <;> rcases hd' with rfl | rfl
      · exact (hn rfl).elim
      · exact hd
      · exact hd.symm
      · exact (hn rfl).elim
    · rw [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert, Set.sUnion_singleton]
      ext z
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_inter_iff, Set.mem_union, u, v]
      tauto

/-- Every particular measurable event of a pair can be approximated by
a finite union of measurable rectangles in any finite joint law. -/
theorem measurable_transcript_event_approx_rectangles {H X : Type}
    [MeasurableSpace H] [MeasurableSpace X] (μ : Measure (H × X)) [IsFiniteMeasure μ]
    {event : Set (H × X)} (hevent : MeasurableSet event) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ supClosure (Set.image2 (· ×ˢ ·)
      {s : Set H | MeasurableSet s} {t : Set X | MeasurableSet t}), μ (t ∆ event) < ε := by
  apply exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring
    (measurable_transcript_rectangles_semiring H X) ?_ generateFrom_prod.symm hevent hε
  refine ⟨{Set.univ}, Set.countable_singleton _, ?_, ?_⟩
  · rw [Set.singleton_subset_iff]
    exact ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, Set.univ_prod_univ⟩
  · simp

end
end
end QuantumMachineLearning.Papers.InformationBounds21
