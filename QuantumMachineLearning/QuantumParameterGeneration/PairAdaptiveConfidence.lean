module

public import QuantumMachineLearning.QuantumParameterGeneration.PairExpansionCertificate
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal
open MeasureTheory

/-- Shared coverage of all three true moments at every predetermined look. -/
def pairBoxGood {Ω τ ι : Type*} (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) : Set Ω :=
  {ω | ∀ t i, (la ω t i ≤ a i ∧ a i ≤ ra ω t i) ∧
    (lb ω t i ≤ b i ∧ b i ≤ rb ω t i) ∧
    (lc ω t i ≤ c i ∧ c i ≤ rc ω t i)}

def pairMomentFailure {Ω τ ι : Type*} (a : ι → ℝ)
    (lo hi : Ω → τ → ι → ℝ) (t : τ) (i : ι) : Set Ω :=
  {ω | ¬ (lo ω t i ≤ a i ∧ a i ≤ hi ω t i)}

/-- Uniform over the entire rectangle, not only the unknown true point. -/
def pairUniformBoxCertificate {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) (q : ℝ) : Prop :=
  ∀ aa bb cc : ι → ℝ,
    (∀ i, la i ≤ aa i ∧ aa i ≤ ra i) →
    (∀ i, lb i ≤ bb i ∧ bb i ≤ rb i) →
    (∀ i, lc i ≤ cc i ∧ cc i ≤ rc i) →
    pairKernelContrast aa bb cc u v w ≤ q

/-- Normalized RMS on X, not on the random-data space Ω. -/
noncomputable def pairNormalizedRMS {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) : ℝ :=
  pairRecordScale ι Y *
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
      (Fintype.card X : ℝ))

theorem pairNormalizedRMS_le_of_kernel_le {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) (η : ℝ)
    (hη : 0 ≤ η) (hK : pairKernelContrast a b c u v w ≤ η ^ 2) :
    pairNormalizedRMS e a b c u v w ≤ η := by
  have h := mul_le_mul_of_nonneg_left
    (pairRecordProb_rms_le_of_kernel_le e a b c u v w (η ^ 2) hK)
    (pairRecordScale_pos ι Y).le
  simpa only [pairNormalizedRMS, Real.sqrt_sq hη,
    mul_div_cancel₀ _ (ne_of_gt (pairRecordScale_pos ι Y))] using h

def pairAdaptiveBadReturn {Ω τ κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (pick : Ω → Option (τ × κ)) (η : ℝ) : Set Ω :=
  {ω | ∃ t k, pick ω = some (t, k) ∧
    η < pairNormalizedRMS e a b c (u ω t k) (v ω t k) (w ω t k)}

/-- Any certified adaptive return can fail only outside the one common box event. -/
theorem pairAdaptiveBadReturn_subset {Ω τ κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (hη : 0 ≤ η)
    (hcert : ∀ ω t k, pick ω = some (t, k) →
      pairUniformBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2) :
    pairAdaptiveBadReturn e a b c u v w pick η ⊆ (pairBoxGood a b c la ra lb rb lc rc)ᶜ := by
  intro ω hbad hgood
  rcases hbad with ⟨t, k, hpick, herror⟩
  have hK := hcert ω t k hpick a b c
    (fun i => (hgood t i).1) (fun i => (hgood t i).2.1) (fun i => (hgood t i).2.2)
  exact (not_lt_of_ge (pairNormalizedRMS_le_of_kernel_le e a b c
    (u ω t k) (v ω t k) (w ω t k) η hη (hK.trans (haccept ω t k hpick)))) herror

/-- No measurability is needed for this outer-measure consequence. -/
theorem measure_pairAdaptiveBadReturn_le {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (hcert : ∀ ω t k, pick ω = some (t, k) →
      pairUniformBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  (measure_mono (pairAdaptiveBadReturn_subset e a b c la ra lb rb lc rc u v w q
    pick η hη hcert haccept)).trans hcoverage


theorem pairBoxGood_compl_eq {Ω τ ι : Type*} (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) :
    (pairBoxGood a b c la ra lb rb lc rc)ᶜ =
      ⋃ t, ⋃ i, pairMomentFailure a la ra t i ∪
        (pairMomentFailure b lb rb t i ∪ pairMomentFailure c lc rc t i) := by
  ext ω
  simp only [pairBoxGood, pairMomentFailure, Set.mem_compl_iff, Set.mem_setOf_eq,
    Set.mem_iUnion, Set.mem_union, not_forall, not_and_or, or_assoc]

/-- Finite union bound over looks, blocks and three coordinates; no candidate factor. -/
theorem measure_pairBoxGood_compl_le {Ω τ ι : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι]
    (μ : Measure Ω) (a b c : ι → ℝ) (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (α β γ : τ → ι → ℝ≥0∞)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤ α t i)
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤ β t i)
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤ γ t i) :
    μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ ∑ t, ∑ i, (α t i + β t i + γ t i) := by
  rw [pairBoxGood_compl_eq]
  calc
    _ ≤ ∑ t, μ (⋃ i, pairMomentFailure a la ra t i ∪
        (pairMomentFailure b lb rb t i ∪ pairMomentFailure c lc rc t i)) :=
      measure_iUnion_fintype_le μ _
    _ ≤ ∑ t, ∑ i, μ (pairMomentFailure a la ra t i ∪
        (pairMomentFailure b lb rb t i ∪ pairMomentFailure c lc rc t i)) :=
      Finset.sum_le_sum (fun t _ => measure_iUnion_fintype_le μ _)
    _ ≤ ∑ t, ∑ i, (α t i + β t i + γ t i) := by
      apply Finset.sum_le_sum
      intro t _
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ μ (pairMomentFailure a la ra t i) +
            μ (pairMomentFailure b lb rb t i ∪ pairMomentFailure c lc rc t i) :=
          measure_union_le _ _
        _ ≤ α t i + (β t i + γ t i) := add_le_add (ha t i)
          ((measure_union_le _ _).trans (add_le_add (hb t i) (hc t i)))
        _ = α t i + β t i + γ t i := (add_assoc _ _ _).symm

noncomputable def pairCoordinateBudget (τ ι : Type*) [Fintype τ] [Fintype ι]
    (δ : ℝ≥0∞) : ℝ≥0∞ :=
  δ / (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ)

/-- Empty look/block types have zero total budget; division by zero is never cancelled. -/
theorem pairCoordinateBudget_sum_le (τ ι : Type*) [Fintype τ] [Fintype ι]
    (δ : ℝ≥0∞) :
    (∑ _t : τ, ∑ _i : ι, (pairCoordinateBudget τ ι δ +
      pairCoordinateBudget τ ι δ + pairCoordinateBudget τ ι δ)) ≤ δ := by
  classical
  by_cases hτ : Fintype.card τ = 0
  · haveI : IsEmpty τ := Fintype.card_eq_zero_iff.mp hτ
    simp
  by_cases hι : Fintype.card ι = 0
  · haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
    simp
  calc
    _ = (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ) *
        pairCoordinateBudget τ ι δ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ δ := ENNReal.mul_div_le

theorem measure_pairBoxGood_compl_le_uniform {Ω τ ι : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι]
    (μ : Measure Ω) (a b c : ι → ℝ) (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (δ : ℝ≥0∞)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤ pairCoordinateBudget τ ι δ)
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤ pairCoordinateBudget τ ι δ)
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤ pairCoordinateBudget τ ι δ) :
    μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ :=
  (measure_pairBoxGood_compl_le μ a b c la ra lb rb lc rc
    (fun _ _ => pairCoordinateBudget τ ι δ)
    (fun _ _ => pairCoordinateBudget τ ι δ)
    (fun _ _ => pairCoordinateBudget τ ι δ) ha hb hc).trans
      (pairCoordinateBudget_sum_le τ ι δ)

theorem measure_pairAdaptiveBadReturn_le_of_failures {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (hcert : ∀ ω t k, pick ω = some (t, k) →
      pairUniformBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2)
    (α β γ : τ → ι → ℝ≥0∞)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤ α t i)
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤ β t i)
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤ γ t i)
    (hbudget : (∑ t, ∑ i, (α t i + β t i + γ t i)) ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le μ e a b c la ra lb rb lc rc u v w q pick η δ hη
    hcert haccept ((measure_pairBoxGood_compl_le μ a b c la ra lb rb lc rc
      α β γ ha hb hc).trans hbudget)


theorem pairUniformBoxCertificate_expansion {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) :
    pairUniformBoxCertificate la ra lb rb lc rc u v w
      (pairBoxExpansionBound la ra lb rb lc rc u v w) :=
  fun aa bb cc ha hb hc =>
    pairKernelContrast_le_boxExpansion la ra lb rb lc rc aa bb cc u v w ha hb hc

/-- Q must itself bound every point in this same box. -/
theorem pairUniformBoxCertificate_safeMin {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) (Q : ℝ)
    (hQ : pairUniformBoxCertificate la ra lb rb lc rc u v w Q) :
    pairUniformBoxCertificate la ra lb rb lc rc u v w
      (min Q (pairBoxExpansionBound la ra lb rb lc rc u v w)) := by
  intro aa bb cc ha hb hc
  exact le_min (hQ aa bb cc ha hb hc)
    (pairKernelContrast_le_boxExpansion la ra lb rb lc rc aa bb cc u v w ha hb hc)

theorem measure_pairAdaptiveBadReturn_le_box {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le μ e a b c la ra lb rb lc rc u v w
    (fun ω t k => pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
      (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)) pick η δ hη
    (fun ω t k _ => pairUniformBoxCertificate_expansion (la ω t) (ra ω t)
      (lb ω t) (rb ω t) (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k))
    haccept hcoverage

theorem measure_pairAdaptiveBadReturn_le_box_of_failures {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (α β γ : τ → ι → ℝ≥0∞)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤ α t i)
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤ β t i)
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤ γ t i)
    (hbudget : (∑ t, ∑ i, (α t i + β t i + γ t i)) ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le_box μ e a b c la ra lb rb lc rc u v w pick η δ hη
    haccept ((measure_pairBoxGood_compl_le μ a b c la ra lb rb lc rc
      α β γ ha hb hc).trans hbudget)

theorem measure_pairAdaptiveBadReturn_le_box_uniform {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤ pairCoordinateBudget τ ι δ)
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤ pairCoordinateBudget τ ι δ)
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤ pairCoordinateBudget τ ι δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le_box μ e a b c la ra lb rb lc rc u v w pick η δ hη
    haccept (measure_pairBoxGood_compl_le_uniform μ a b c la ra lb rb lc rc δ ha hb hc)

/-- The research failure budget, with no factor for candidates or return frequency. -/
theorem measure_pairAdaptiveBadReturn_le_one_fortieth {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (ha : ∀ t i, μ (pairMomentFailure a la ra t i) ≤
      (1 / 40 : ℝ≥0∞) / (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ))
    (hb : ∀ t i, μ (pairMomentFailure b lb rb t i) ≤
      (1 / 40 : ℝ≥0∞) / (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ))
    (hc : ∀ t i, μ (pairMomentFailure c lc rc t i) ≤
      (1 / 40 : ℝ≥0∞) / (3 * (Fintype.card ι : ℝ≥0∞) * Fintype.card τ)) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_box_uniform μ e a b c la ra lb rb lc rc u v w
    pick η (1 / 40) hη haccept ha hb hc

theorem measure_pairAdaptiveBadReturn_le_safeMin {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (Q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (hQ : ∀ ω t k, pick ω = some (t, k) →
      pairUniformBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (Q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      min (Q ω t k) (pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)) ≤ η ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le μ e a b c la ra lb rb lc rc u v w
    (fun ω t k => min (Q ω t k) (pairBoxExpansionBound (la ω t) (ra ω t)
      (lb ω t) (rb ω t) (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)))
    pick η δ hη
    (fun ω t k h => pairUniformBoxCertificate_safeMin (la ω t) (ra ω t)
      (lb ω t) (rb ω t) (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)
      (Q ω t k) (hQ ω t k h)) haccept hcoverage


/-- All policies and tolerances share the same deterministic covering event. -/
theorem pairAdaptiveBadReturn_family_subset {P Ω τ κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : P → Ω → Option (τ × κ)) (η : P → ℝ) (hη : ∀ p, 0 ≤ η p)
    (hcert : ∀ p ω t k, pick p ω = some (t, k) →
      pairUniformBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ p ω t k, pick p ω = some (t, k) → q ω t k ≤ (η p) ^ 2) :
    (⋃ p, pairAdaptiveBadReturn e a b c u v w (pick p) (η p)) ⊆
      (pairBoxGood a b c la ra lb rb lc rc)ᶜ :=
  Set.iUnion_subset (fun p => pairAdaptiveBadReturn_subset e a b c la ra lb rb lc rc
    u v w q (pick p) (η p) (hη p) (hcert p) (haccept p))

theorem measure_pairAdaptiveBadReturn_family_le {P Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : P → Ω → Option (τ × κ)) (η : P → ℝ) (δ : ℝ≥0∞)
    (hη : ∀ p, 0 ≤ η p)
    (hcert : ∀ p ω t k, pick p ω = some (t, k) →
      pairUniformBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ p ω t k, pick p ω = some (t, k) → q ω t k ≤ (η p) ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (⋃ p, pairAdaptiveBadReturn e a b c u v w (pick p) (η p)) ≤ δ :=
  (measure_mono (pairAdaptiveBadReturn_family_subset e a b c la ra lb rb lc rc
    u v w q pick η hη hcert haccept)).trans hcoverage

theorem measure_pairAdaptiveBadReturn_family_le_box_uniform {P Ω τ κ ι X Y : Type*}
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
  measure_pairAdaptiveBadReturn_family_le μ e a b c la ra lb rb lc rc u v w
    (fun ω t k => pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
      (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)) pick η δ hη
    (fun _ ω t k _ => pairUniformBoxCertificate_expansion (la ω t) (ra ω t)
      (lb ω t) (rb ω t) (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k))
    haccept (measure_pairBoxGood_compl_le_uniform μ a b c la ra lb rb lc rc δ ha hb hc)

theorem measurableSet_pairMomentFailure {Ω τ ι : Type*} [MeasurableSpace Ω]
    (a : ι → ℝ) (lo hi : Ω → τ → ι → ℝ) (t : τ) (i : ι)
    (hlo : Measurable (fun ω => lo ω t i)) (hhi : Measurable (fun ω => hi ω t i)) :
    MeasurableSet (pairMomentFailure a lo hi t i) :=
  ((measurableSet_le hlo measurable_const).inter
    (measurableSet_le measurable_const hhi)).compl

theorem measurableSet_pairBoxGood {Ω τ ι : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype ι]
    (a b c : ι → ℝ) (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (hla : ∀ t i, Measurable (fun ω => la ω t i))
    (hra : ∀ t i, Measurable (fun ω => ra ω t i))
    (hlb : ∀ t i, Measurable (fun ω => lb ω t i))
    (hrb : ∀ t i, Measurable (fun ω => rb ω t i))
    (hlc : ∀ t i, Measurable (fun ω => lc ω t i))
    (hrc : ∀ t i, Measurable (fun ω => rc ω t i)) :
    MeasurableSet (pairBoxGood a b c la ra lb rb lc rc) := by
  have hcomp : MeasurableSet (pairBoxGood a b c la ra lb rb lc rc)ᶜ := by
    rw [pairBoxGood_compl_eq]
    exact MeasurableSet.iUnion (fun t => MeasurableSet.iUnion (fun i =>
      (measurableSet_pairMomentFailure a la ra t i (hla t i) (hra t i)).union
        ((measurableSet_pairMomentFailure b lb rb t i (hlb t i) (hrb t i)).union
          (measurableSet_pairMomentFailure c lc rc t i (hlc t i) (hrc t i)))))
  simpa only [compl_compl] using hcomp.compl

theorem measurable_pairNormalizedRMS {Ω ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ) (u v w : Ω → ι → ℝ)
    (hu : ∀ i, Measurable (fun ω => u ω i))
    (hv : ∀ i, Measurable (fun ω => v ω i))
    (hw : ∀ i, Measurable (fun ω => w ω i)) :
    Measurable (fun ω => pairNormalizedRMS e a b c (u ω) (v ω) (w ω)) := by
  have hp : ∀ x, Measurable (fun ω => pairRecordProb e (u ω) (v ω) (w ω) x) := by
    intro x
    unfold pairRecordProb pairProductWeight pairSpinWeight
    exact (Finset.measurable_prod Finset.univ (fun i _ =>
      ((measurable_const.add ((hu i).mul_const _)).add ((hv i).mul_const _)).add
        (((hw i).mul_const _).mul_const _))).div_const _
  unfold pairNormalizedRMS
  exact measurable_const.mul ((Finset.measurable_sum Finset.univ
    (fun x _ => (measurable_const.sub (hp x)).pow_const 2)).div_const _).sqrt

theorem pairAdaptiveBadReturn_eq_iUnion {Ω τ κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (pick : Ω → Option (τ × κ)) (η : ℝ) :
    pairAdaptiveBadReturn e a b c u v w pick η =
      ⋃ t, ⋃ k, {ω | pick ω = some (t, k)} ∩
        {ω | η < pairNormalizedRMS e a b c (u ω t k) (v ω t k) (w ω t k)} := by
  ext ω
  simp [pairAdaptiveBadReturn]

theorem measurableSet_pairAdaptiveBadReturn {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype τ] [Fintype κ] [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (pick : Ω → Option (τ × κ)) (η : ℝ)
    (hpick : ∀ t k, MeasurableSet {ω | pick ω = some (t, k)})
    (hu : ∀ t k i, Measurable (fun ω => u ω t k i))
    (hv : ∀ t k i, Measurable (fun ω => v ω t k i))
    (hw : ∀ t k i, Measurable (fun ω => w ω t k i)) :
    MeasurableSet (pairAdaptiveBadReturn e a b c u v w pick η) := by
  rw [pairAdaptiveBadReturn_eq_iUnion]
  exact MeasurableSet.iUnion (fun t => MeasurableSet.iUnion (fun k =>
    (hpick t k).inter (measurableSet_lt measurable_const
      (measurable_pairNormalizedRMS e a b c (fun ω => u ω t k)
        (fun ω => v ω t k) (fun ω => w ω t k) (hu t k) (hv t k) (hw t k)))))


theorem measurableSet_pairAdaptiveBadReturn_family {P Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype P] [Fintype τ] [Fintype κ]
    [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (pick : P → Ω → Option (τ × κ)) (η : P → ℝ)
    (hpick : ∀ p t k, MeasurableSet {ω | pick p ω = some (t, k)})
    (hu : ∀ t k i, Measurable (fun ω => u ω t k i))
    (hv : ∀ t k i, Measurable (fun ω => v ω t k i))
    (hw : ∀ t k i, Measurable (fun ω => w ω t k i)) :
    MeasurableSet (⋃ p, pairAdaptiveBadReturn e a b c u v w (pick p) (η p)) :=
  MeasurableSet.iUnion (fun p =>
    measurableSet_pairAdaptiveBadReturn e a b c u v w (pick p) (η p) (hpick p) hu hv hw)

/-- Probability of no bad return, including abstention; never conditional on returning. -/
theorem pairAdaptiveConfidence_probability {Ω τ κ ι X Y : Type*}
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
      1 - δ ≤ μ (pairAdaptiveBadReturn e a b c u v w pick η)ᶜ := by
  have hm := measurableSet_pairAdaptiveBadReturn e a b c u v w pick η hpick hu hv hw
  have hbnd := measure_pairAdaptiveBadReturn_le_box_uniform μ e a b c la ra lb rb lc rc
    u v w pick η δ hη haccept ha hb hc
  refine ⟨hm, hbnd, ?_⟩
  rw [prob_compl_eq_one_sub hm]
  exact tsub_le_tsub_left hbnd 1

@[simp] theorem pairAdaptiveBadReturn_alwaysNone {Ω τ κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (η : ℝ) :
    pairAdaptiveBadReturn e a b c u v w (fun _ => none) η = ∅ := by
  ext ω
  simp [pairAdaptiveBadReturn]

@[simp] theorem pairAdaptiveBadReturn_empty_looks {Ω τ κ ι X Y : Type*}
    [IsEmpty τ] [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (pick : Ω → Option (τ × κ)) (η : ℝ) :
    pairAdaptiveBadReturn e a b c u v w pick η = ∅ := by
  ext ω
  simp [pairAdaptiveBadReturn]

@[simp] theorem pairAdaptiveBadReturn_empty_candidates {Ω τ κ ι X Y : Type*}
    [IsEmpty κ] [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (pick : Ω → Option (τ × κ)) (η : ℝ) :
    pairAdaptiveBadReturn e a b c u v w pick η = ∅ := by
  ext ω
  simp [pairAdaptiveBadReturn]

end Qatlib.QuantumParameterGeneration
