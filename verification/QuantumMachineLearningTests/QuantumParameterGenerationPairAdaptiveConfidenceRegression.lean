import QuantumMachineLearning.QuantumParameterGeneration.PairAdaptiveConfidence
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Independent literal consumers of adaptive selection, finite coverage, and original-record RMS. -/
set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal
open MeasureTheory

example {Ω τ κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (hη : 0 ≤ η)
    (hcert : ∀ ω t k, pick ω = some (t, k) → ∀ aa bb cc : ι → ℝ,
      (∀ i, la ω t i ≤ aa i ∧ aa i ≤ ra ω t i) →
      (∀ i, lb ω t i ≤ bb i ∧ bb i ≤ rb ω t i) →
      (∀ i, lc ω t i ≤ cc i ∧ cc i ≤ rc ω t i) →
      pairKernelContrast aa bb cc (u ω t k) (v ω t k) (w ω t k) ≤ q ω t k)
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2) :
    {ω | ∃ t k, pick ω = some (t, k) ∧
      η < ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) *
        Real.sqrt ((∑ x, (pairRecordProb e a b c x -
          pairRecordProb e (u ω t k) (v ω t k) (w ω t k) x) ^ 2) /
          (Fintype.card X : ℝ))} ⊆
    {ω | ¬ ∀ t i, (la ω t i ≤ a i ∧ a i ≤ ra ω t i) ∧
      (lb ω t i ≤ b i ∧ b i ≤ rb ω t i) ∧ (lc ω t i ≤ c i ∧ c i ≤ rc ω t i)} :=
  pairAdaptiveBadReturn_subset e a b c la ra lb rb lc rc u v w q pick η hη hcert haccept

example {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (α β γ : τ → ι → ℝ≥0∞)
    (ha : ∀ t i, μ {ω | ¬ (la ω t i ≤ a i ∧ a i ≤ ra ω t i)} ≤ α t i)
    (hb : ∀ t i, μ {ω | ¬ (lb ω t i ≤ b i ∧ b i ≤ rb ω t i)} ≤ β t i)
    (hc : ∀ t i, μ {ω | ¬ (lc ω t i ≤ c i ∧ c i ≤ rc ω t i)} ≤ γ t i)
    (hbudget : (∑ t, ∑ i, (α t i + β t i + γ t i)) ≤ δ) :
    μ {ω | ∃ t k, pick ω = some (t, k) ∧
      η < ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) *
        Real.sqrt ((∑ x, (pairRecordProb e a b c x -
          pairRecordProb e (u ω t k) (v ω t k) (w ω t k) x) ^ 2) /
          (Fintype.card X : ℝ))} ≤ δ :=
  measure_pairAdaptiveBadReturn_le_box_of_failures μ e a b c la ra lb rb lc rc
    u v w pick η δ hη haccept α β γ ha hb hc hbudget

example {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (ha : ∀ t i, μ {ω | ¬ (la ω t i ≤ a i ∧ a i ≤ ra ω t i)} ≤
      (1 / 40 : ℝ≥0∞) / (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ))
    (hb : ∀ t i, μ {ω | ¬ (lb ω t i ≤ b i ∧ b i ≤ rb ω t i)} ≤
      (1 / 40 : ℝ≥0∞) / (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ))
    (hc : ∀ t i, μ {ω | ¬ (lc ω t i ≤ c i ∧ c i ≤ rc ω t i)} ≤
      (1 / 40 : ℝ≥0∞) / (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ)) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_one_fortieth μ e a b c la ra lb rb lc rc u v w
    pick η hη haccept ha hb hc

-- Q is uniform on the entire box, not an assumption about the realized true point only.
example {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (Q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (hQ : ∀ ω t k, pick ω = some (t, k) → ∀ aa bb cc : ι → ℝ,
      (∀ i, la ω t i ≤ aa i ∧ aa i ≤ ra ω t i) →
      (∀ i, lb ω t i ≤ bb i ∧ bb i ≤ rb ω t i) →
      (∀ i, lc ω t i ≤ cc i ∧ cc i ≤ rc ω t i) →
      pairKernelContrast aa bb cc (u ω t k) (v ω t k) (w ω t k) ≤ Q ω t k)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      min (Q ω t k) (pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)) ≤ η ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le_safeMin μ e a b c la ra lb rb lc rc u v w Q
    pick η δ hη hQ haccept hcoverage

-- Simultaneous policies and tolerances pay the same coverage budget.
example {P Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : P → Ω → Option (τ × κ)) (η : P → ℝ) (δ : ℝ≥0∞)
    (hη : ∀ p, 0 ≤ η p)
    (haccept : ∀ p ω t k, pick p ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ (η p) ^ 2)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤ pairCoordinateBudget τ ι δ)
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤ pairCoordinateBudget τ ι δ)
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤ pairCoordinateBudget τ ι δ) :
    μ (⋃ p, pairAdaptiveBadReturn e a b c u v w (pick p) (η p)) ≤ δ :=
  measure_pairAdaptiveBadReturn_family_le_box_uniform μ e a b c la ra lb rb lc rc
    u v w pick η δ hη haccept ha hb hc

example {Ω ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ) (u v w : Ω → ι → ℝ)
    (hu : ∀ i, Measurable (fun ω => u ω i))
    (hv : ∀ i, Measurable (fun ω => v ω i))
    (hw : ∀ i, Measurable (fun ω => w ω i)) :
    Measurable (fun ω => ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) *
      Real.sqrt ((∑ x, (pairRecordProb e a b c x -
        pairRecordProb e (u ω) (v ω) (w ω) x) ^ 2) / (Fintype.card X : ℝ))) :=
  measurable_pairNormalizedRMS e a b c u v w hu hv hw

example {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype κ]
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤ pairCoordinateBudget τ ι δ)
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤ pairCoordinateBudget τ ι δ)
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤ pairCoordinateBudget τ ι δ)
    (hpick : ∀ t k, MeasurableSet {ω | pick ω = some (t, k)})
    (hu : ∀ t k i, Measurable (fun ω => u ω t k i))
    (hv : ∀ t k i, Measurable (fun ω => v ω t k i))
    (hw : ∀ t k i, Measurable (fun ω => w ω t k i)) :
    MeasurableSet (pairAdaptiveBadReturn e a b c u v w pick η) ∧
      μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ ∧
      1 - δ ≤ μ (pairAdaptiveBadReturn e a b c u v w pick η)ᶜ :=
  pairAdaptiveConfidence_probability μ e a b c la ra lb rb lc rc u v w
    pick η δ hη haccept ha hb hc hpick hu hv hw

example {Ω τ κ ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) :
    pairAdaptiveBadReturn e a b c u v w (fun _ => none) (-1) = ∅ :=
  pairAdaptiveBadReturn_alwaysNone e a b c u v w (-1)

example {Ω κ ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → Fin 0 → κ → ι → ℝ) (pick : Ω → Option (Fin 0 × κ)) (η : ℝ) :
    pairAdaptiveBadReturn e a b c u v w pick η = ∅ :=
  pairAdaptiveBadReturn_empty_looks e a b c u v w pick η

example {Ω τ ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → Fin 0 → ι → ℝ) (pick : Ω → Option (τ × Fin 0)) (η : ℝ) :
    pairAdaptiveBadReturn e a b c u v w pick η = ∅ :=
  pairAdaptiveBadReturn_empty_candidates e a b c u v w pick η

example (δ : ℝ≥0∞) :
    (∑ _t : Fin 0, ∑ _i : Fin 3, (pairCoordinateBudget (Fin 0) (Fin 3) δ +
      pairCoordinateBudget (Fin 0) (Fin 3) δ + pairCoordinateBudget (Fin 0) (Fin 3) δ)) ≤ δ :=
  pairCoordinateBudget_sum_le (Fin 0) (Fin 3) δ

example (δ : ℝ≥0∞) :
    (∑ _t : Fin 7, ∑ _i : Fin 0, (pairCoordinateBudget (Fin 7) (Fin 0) δ +
      pairCoordinateBudget (Fin 7) (Fin 0) δ + pairCoordinateBudget (Fin 7) (Fin 0) δ)) ≤ δ :=
  pairCoordinateBudget_sum_le (Fin 7) (Fin 0) δ

-- η = 0 is permitted, including non-abstaining data-dependent rules.
example {Ω τ κ ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ) (pick : Ω → Option (τ × κ)) :
    pairAdaptiveBadReturn e a b c (fun _ _ _ => a) (fun _ _ _ => b)
      (fun _ _ _ => c) pick 0 = ∅ := by
  ext ω
  simp [pairAdaptiveBadReturn, pairNormalizedRMS]

example {P Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype P] [Fintype τ] [Fintype κ]
    [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (pick : P → Ω → Option (τ × κ)) (η : P → ℝ)
    (hpick : ∀ p t k, MeasurableSet {ω | pick p ω = some (t, k)})
    (hu : ∀ t k i, Measurable (fun ω => u ω t k i))
    (hv : ∀ t k i, Measurable (fun ω => v ω t k i))
    (hw : ∀ t k i, Measurable (fun ω => w ω t k i)) :
    MeasurableSet (⋃ p, pairAdaptiveBadReturn e a b c u v w (pick p) (η p)) :=
  measurableSet_pairAdaptiveBadReturn_family e a b c u v w pick η hpick hu hv hw

example {Ω τ κ X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ (Fin 0 → Bool × Bool) × Y) (a b c : Fin 0 → ℝ)
    (u v w : Ω → τ → κ → Fin 0 → ℝ) (pick : Ω → Option (τ × κ))
    (η : ℝ) (hη : 0 ≤ η) :
    pairAdaptiveBadReturn e a b c u v w pick η = ∅ := by
  ext ω
  simp [pairAdaptiveBadReturn, pairNormalizedRMS, pairRecordProb,
    pairProductWeight, not_lt_of_ge hη]

section DataDependent

local instance : MeasurableSpace Bool := ⊤

private def chosenPair (ω : Bool) : Option (Fin 2 × Fin 2) :=
  if ω then some (0, 0) else some (1, 1)

private noncomputable def selectedFit (ω : Bool) (_t k : Fin 2) (_i : Fin 1) : ℝ :=
  if k = (if ω then 0 else 1) then 0 else 1 / 2

-- The unused candidate is deliberately inaccurate; the selected one has a zero box certificate.
example (μ : Measure Bool) :
    μ (pairAdaptiveBadReturn (Equiv.refl ((Fin 1 → Bool × Bool) × Fin 1))
      (fun _ => 0) (fun _ => 0) (fun _ => 0) selectedFit
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) chosenPair 0) ≤ 0 := by
  refine measure_pairAdaptiveBadReturn_le_box_uniform μ (Equiv.refl _)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    selectedFit (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) chosenPair 0 0 (by norm_num)
    ?_ ?_ ?_ ?_
  · intro ω t k hp
    cases ω <;> simp [chosenPair] at hp
    · rcases hp with ⟨rfl, rfl⟩
      norm_num [selectedFit, pairBoxExpansionBound, pairExpansionBound,
        pairFitEnergy, pairBoxH, pairBoxD, pairBoxLinearLo, pairBoxLinearHi]
    · rcases hp with ⟨rfl, rfl⟩
      norm_num [selectedFit, pairBoxExpansionBound, pairExpansionBound,
        pairFitEnergy, pairBoxH, pairBoxD, pairBoxLinearLo, pairBoxLinearHi]
  · intro t i; simp [pairMomentFailure]
  · intro t i; simp [pairMomentFailure]
  · intro t i; simp [pairMomentFailure]

end DataDependent

#print axioms pairAdaptiveBadReturn_subset
#print axioms measure_pairBoxGood_compl_le
#print axioms pairCoordinateBudget_sum_le
#print axioms measure_pairAdaptiveBadReturn_le_one_fortieth
#print axioms measure_pairAdaptiveBadReturn_le_safeMin
#print axioms measure_pairAdaptiveBadReturn_family_le_box_uniform
#print axioms measurable_pairNormalizedRMS
#print axioms pairAdaptiveConfidence_probability

end Qatlib.QuantumParameterGeneration
