module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSamplingConfidence
public import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Physical uncertainty sets in adaptive pair confidence certificates

Local envelopes are defined on the rectangle intersected with the four physical
mass inequalities. Their boundedness is proved from the existing rectangular
formulas, not from a desired global error bound. This is a mathematical supremum
interface; it does not verify the Python vertex-enumeration implementation.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

/-- The actual physical uncertainty set for one pair. Fits need not belong to it. -/
def pairPhysicalBox (la ra lb rb lc rc : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | (la ≤ x.1 ∧ x.1 ≤ ra) ∧ (lb ≤ x.2.1 ∧ x.2.1 ≤ rb) ∧
    (lc ≤ x.2.2 ∧ x.2.2 ≤ rc) ∧ pairSpinAdmissible x.1 x.2.1 x.2.2}

noncomputable def pairPhysicalH (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  sSup ((fun x : ℝ × ℝ × ℝ => |pairLinearError x.1 x.2.1 x.2.2 u v w|) ''
    pairPhysicalBox la ra lb rb lc rc)

noncomputable def pairPhysicalD (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  sSup ((fun x : ℝ × ℝ × ℝ => pairSquaredError x.1 x.2.1 x.2.2 u v w) ''
    pairPhysicalBox la ra lb rb lc rc)

theorem pairPhysicalH_bddAbove (la ra lb rb lc rc u v w : ℝ) :
    BddAbove ((fun x : ℝ × ℝ × ℝ => |pairLinearError x.1 x.2.1 x.2.2 u v w|) ''
      pairPhysicalBox la ra lb rb lc rc) := by
  refine ⟨pairBoxH la ra lb rb lc rc u v w, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (pairBox_local_bounds la ra lb rb lc rc x.1 x.2.1 x.2.2 u v w
    hx.1 hx.2.1 hx.2.2.1).1

theorem pairPhysicalD_bddAbove (la ra lb rb lc rc u v w : ℝ) :
    BddAbove ((fun x : ℝ × ℝ × ℝ => pairSquaredError x.1 x.2.1 x.2.2 u v w) ''
      pairPhysicalBox la ra lb rb lc rc) := by
  refine ⟨pairBoxD la ra lb rb lc rc u v w, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact (pairBox_local_bounds la ra lb rb lc rc x.1 x.2.1 x.2.2 u v w
    hx.1 hx.2.1 hx.2.2.1).2

/-- Physical membership implies the exact local supremum bounds. -/
theorem pairPhysical_local_bounds (la ra lb rb lc rc a b c u v w : ℝ)
    (hmem : (a, b, c) ∈ pairPhysicalBox la ra lb rb lc rc) :
    |pairLinearError a b c u v w| ≤ pairPhysicalH la ra lb rb lc rc u v w ∧
      pairSquaredError a b c u v w ≤ pairPhysicalD la ra lb rb lc rc u v w := by
  constructor
  · exact le_csSup (pairPhysicalH_bddAbove la ra lb rb lc rc u v w)
      ⟨(a, b, c), hmem, rfl⟩
  · exact le_csSup (pairPhysicalD_bddAbove la ra lb rb lc rc u v w)
      ⟨(a, b, c), hmem, rfl⟩

theorem pairPhysical_local_nonneg (la ra lb rb lc rc u v w : ℝ)
    (hP : (pairPhysicalBox la ra lb rb lc rc).Nonempty) :
    0 ≤ pairPhysicalH la ra lb rb lc rc u v w ∧
      0 ≤ pairPhysicalD la ra lb rb lc rc u v w := by
  obtain ⟨x, hx⟩ := hP
  have h := pairPhysical_local_bounds la ra lb rb lc rc x.1 x.2.1 x.2.2 u v w hx
  exact ⟨(abs_nonneg _).trans h.1,
    (by unfold pairSquaredError; positivity : 0 ≤ pairSquaredError x.1 x.2.1 x.2.2 u v w).trans h.2⟩

/-- Restricting to physical points cannot increase either local envelope. -/
theorem pairPhysical_local_le_box (la ra lb rb lc rc u v w : ℝ)
    (hP : (pairPhysicalBox la ra lb rb lc rc).Nonempty) :
    pairPhysicalH la ra lb rb lc rc u v w ≤ pairBoxH la ra lb rb lc rc u v w ∧
      pairPhysicalD la ra lb rb lc rc u v w ≤ pairBoxD la ra lb rb lc rc u v w := by
  constructor
  · apply csSup_le (hP.image _)
    rintro y ⟨x, hx, rfl⟩
    exact (pairBox_local_bounds la ra lb rb lc rc x.1 x.2.1 x.2.2 u v w
      hx.1 hx.2.1 hx.2.2.1).1
  · apply csSup_le (hP.image _)
    rintro y ⟨x, hx, rfl⟩
    exact (pairBox_local_bounds la ra lb rb lc rc x.1 x.2.1 x.2.2 u v w
      hx.1 hx.2.1 hx.2.2.1).2

/-- Monotonicity follows from the signed expansion theorem without differentiating T. -/
theorem pairExpansionBound_mono {ι : Type*} [Fintype ι]
    (u v w H D H' D' : ι → ℝ)
    (hH0 : ∀ i, 0 ≤ H i) (hD0 : ∀ i, 0 ≤ D i)
    (hH : ∀ i, H i ≤ H' i) (hD : ∀ i, D i ≤ D' i) :
    pairExpansionBound u v w H D ≤ pairExpansionBound u v w H' D' := by
  have h := productExpansion_abs_le Finset.univ
    (fun i => pairFitEnergy (u i) (v i) (w i)) H D H' D'
    (by intro i _; unfold pairFitEnergy; positivity)
    (fun i _ => hD0 i)
    (by intro i _; simpa only [abs_of_nonneg (hH0 i)] using hH i)
    (fun i _ => hD i)
  exact (le_abs_self _).trans h

noncomputable def pairPhysicalExpansionBound {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) : ℝ :=
  pairExpansionBound u v w
    (fun i => pairPhysicalH (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))
    (fun i => pairPhysicalD (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))

theorem pairPhysicalExpansionBound_le_box {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ)
    (hP : ∀ i, (pairPhysicalBox (la i) (ra i) (lb i) (rb i) (lc i) (rc i)).Nonempty) :
    pairPhysicalExpansionBound la ra lb rb lc rc u v w ≤
      pairBoxExpansionBound la ra lb rb lc rc u v w := by
  apply pairExpansionBound_mono
  · intro i
    exact (pairPhysical_local_nonneg _ _ _ _ _ _ _ _ _ (hP i)).1
  · intro i
    exact (pairPhysical_local_nonneg _ _ _ _ _ _ _ _ _ (hP i)).2
  · intro i
    exact (pairPhysical_local_le_box _ _ _ _ _ _ _ _ _ (hP i)).1
  · intro i
    exact (pairPhysical_local_le_box _ _ _ _ _ _ _ _ _ (hP i)).2

theorem pairKernelContrast_le_physicalExpansion {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i)
    (hphysical : ∀ i, pairSpinAdmissible (a i) (b i) (c i)) :
    pairKernelContrast a b c u v w ≤
      pairPhysicalExpansionBound la ra lb rb lc rc u v w := by
  apply pairKernelContrast_le_expansion
  · intro i
    exact (pairPhysical_local_bounds _ _ _ _ _ _ _ _ _ _ _ _
      ⟨ha i, hb i, hc i, hphysical i⟩).1
  · intro i
    exact (pairPhysical_local_bounds _ _ _ _ _ _ _ _ _ _ _ _
      ⟨ha i, hb i, hc i, hphysical i⟩).2

/-- Restricted uniformity: every physical point in the same full confidence rectangle. -/
def pairPhysicalBoxCertificate {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) (q : ℝ) : Prop :=
  ∀ aa bb cc : ι → ℝ,
    (∀ i, la i ≤ aa i ∧ aa i ≤ ra i) →
    (∀ i, lb i ≤ bb i ∧ bb i ≤ rb i) →
    (∀ i, lc i ≤ cc i ∧ cc i ≤ rc i) →
    (∀ i, pairSpinAdmissible (aa i) (bb i) (cc i)) →
    pairKernelContrast aa bb cc u v w ≤ q

theorem pairPhysicalBoxCertificate_of_box {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) (q : ℝ)
    (h : pairUniformBoxCertificate la ra lb rb lc rc u v w q) :
    pairPhysicalBoxCertificate la ra lb rb lc rc u v w q :=
  fun aa bb cc ha hb hc _ => h aa bb cc ha hb hc

theorem pairPhysicalBoxCertificate_expansion {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) :
    pairPhysicalBoxCertificate la ra lb rb lc rc u v w
      (pairPhysicalExpansionBound la ra lb rb lc rc u v w) :=
  fun aa bb cc ha hb hc hphysical =>
    pairKernelContrast_le_physicalExpansion la ra lb rb lc rc aa bb cc u v w
      ha hb hc hphysical

theorem pairPhysicalBoxCertificate_min {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) (q q' : ℝ)
    (hq : pairPhysicalBoxCertificate la ra lb rb lc rc u v w q)
    (hq' : pairPhysicalBoxCertificate la ra lb rb lc rc u v w q') :
    pairPhysicalBoxCertificate la ra lb rb lc rc u v w (min q q') :=
  fun aa bb cc ha hb hc hp => le_min (hq aa bb cc ha hb hc hp) (hq' aa bb cc ha hb hc hp)

theorem pairRecordProb_rms_le_physicalExpansion {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y)
    (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i)
    (hphysical : ∀ i, pairSpinAdmissible (a i) (b i) (c i)) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤
      Real.sqrt (pairPhysicalExpansionBound la ra lb rb lc rc u v w) / pairRecordScale ι Y :=
  pairRecordProb_rms_le_of_kernel_le e a b c u v w _
    (pairKernelContrast_le_physicalExpansion la ra lb rb lc rc a b c u v w ha hb hc hphysical)

/-- All old whole-box bounds remain usable in the physical safe minimum. -/
theorem pairPhysicalBoxCertificate_safeMin {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) (Q : ℝ)
    (hQ : pairUniformBoxCertificate la ra lb rb lc rc u v w Q) :
    pairPhysicalBoxCertificate la ra lb rb lc rc u v w
      (min Q (min (pairBoxExpansionBound la ra lb rb lc rc u v w)
        (pairPhysicalExpansionBound la ra lb rb lc rc u v w))) :=
  pairPhysicalBoxCertificate_min _ _ _ _ _ _ _ _ _ _ _
    (pairPhysicalBoxCertificate_of_box _ _ _ _ _ _ _ _ _ _ hQ)
    (pairPhysicalBoxCertificate_min _ _ _ _ _ _ _ _ _ _ _
      (pairPhysicalBoxCertificate_of_box _ _ _ _ _ _ _ _ _ _
        (pairUniformBoxCertificate_expansion _ _ _ _ _ _ _ _ _))
      (pairPhysicalBoxCertificate_expansion _ _ _ _ _ _ _ _ _))

/-- On the common box event physical truth supplies nonempty physical sets. -/
theorem pairBoxGood_mem_physical {Ω τ ι : Type*} (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (hphysical : ∀ i, pairSpinAdmissible (a i) (b i) (c i))
    (ω : Ω) (hgood : ω ∈ pairBoxGood a b c la ra lb rb lc rc) :
    ∀ t i, (a i, b i, c i) ∈
      pairPhysicalBox (la ω t i) (ra ω t i) (lb ω t i) (rb ω t i) (lc ω t i) (rc ω t i) :=
  fun t i => ⟨(hgood t i).1, (hgood t i).2.1, (hgood t i).2.2, hphysical i⟩

/-- Restriction to physical truths costs no additional confidence probability. -/
theorem pairAdaptiveBadReturn_subset_physical {Ω τ κ ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (hη : 0 ≤ η)
    (hphysical : ∀ i, pairSpinAdmissible (a i) (b i) (c i))
    (hcert : ∀ ω t k, pick ω = some (t, k) →
      pairPhysicalBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2) :
    pairAdaptiveBadReturn e a b c u v w pick η ⊆ (pairBoxGood a b c la ra lb rb lc rc)ᶜ := by
  intro ω hbad hgood
  rcases hbad with ⟨t, k, hpick, herror⟩
  have hK := hcert ω t k hpick a b c
    (fun i => (hgood t i).1) (fun i => (hgood t i).2.1) (fun i => (hgood t i).2.2) hphysical
  exact (not_lt_of_ge (pairNormalizedRMS_le_of_kernel_le e a b c
    (u ω t k) (v ω t k) (w ω t k) η hη (hK.trans (haccept ω t k hpick)))) herror

/-- This is an outer-measure statement for arbitrary selectors. -/
theorem measure_pairAdaptiveBadReturn_le_physical {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (hphysical : ∀ i, pairSpinAdmissible (a i) (b i) (c i))
    (hcert : ∀ ω t k, pick ω = some (t, k) →
      pairPhysicalBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  (measure_mono (pairAdaptiveBadReturn_subset_physical e a b c la ra lb rb lc rc u v w q
    pick η hη hphysical hcert haccept)).trans hcoverage

/-- The concrete supremum certificate discharges the restricted uniformity premise. -/
theorem measure_pairAdaptiveBadReturn_le_physicalExpansion {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (hphysical : ∀ i, pairSpinAdmissible (a i) (b i) (c i))
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairPhysicalExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le_physical μ e a b c la ra lb rb lc rc u v w
    (fun ω t k => pairPhysicalExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
      (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k))
    pick η δ hη hphysical
    (fun ω t k _ => pairPhysicalBoxCertificate_expansion (la ω t) (ra ω t)
      (lb ω t) (rb ω t) (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k))
    haccept hcoverage

/-- Arbitrary policies and tolerances share the same physical-truth coverage event. -/
theorem measure_pairAdaptiveBadReturn_family_le_physical {P Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : P → Ω → Option (τ × κ)) (η : P → ℝ) (δ : ℝ≥0∞)
    (hη : ∀ p, 0 ≤ η p)
    (hphysical : ∀ i, pairSpinAdmissible (a i) (b i) (c i))
    (hcert : ∀ p ω t k, pick p ω = some (t, k) →
      pairPhysicalBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ p ω t k, pick p ω = some (t, k) → q ω t k ≤ (η p) ^ 2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (⋃ p, pairAdaptiveBadReturn e a b c u v w (pick p) (η p)) ≤ δ := by
  apply (measure_mono ?_).trans hcoverage
  intro ω hω
  rcases Set.mem_iUnion.mp hω with ⟨p, hp⟩
  exact pairAdaptiveBadReturn_subset_physical e a b c la ra lb rb lc rc u v w q
    (pick p) (η p) (hη p) hphysical (hcert p) (haccept p) hp

/-- R20 bounded independent observations imply the physical-certificate guarantee. -/
theorem measure_pairAdaptiveBadReturn_le_sampling_physical {Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hindep : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, Z k i j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (q : Ω → Option (Fin 15) → κ → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (hcert : ∀ ω t k, pick ω = some (t, k) →
      pairPhysicalBoxCertificate
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2) :
    μ (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w pick η) ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_physical μ e (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    u v w q pick η (1 / 40) hη hphysical hcert haccept
    (measure_pairScheduledBox_failure_le μ Z θ r hindep hm hb hmean hθ hr)

/-- No abstract error/certificate premise remains for this supremum-based bound. -/
theorem measure_pairAdaptiveBadReturn_le_sampling_physicalExpansion {Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hindep : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, Z k i j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairPhysicalExpansionBound
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2) :
    μ (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w pick η) ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_physicalExpansion μ e (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    u v w pick η (1 / 40) hη hphysical haccept
    (measure_pairScheduledBox_failure_le μ Z θ r hindep hm hb hmean hθ hr)

/-- The sampling probability is shared even by an arbitrary family of physical policies. -/
theorem measure_pairAdaptiveBadReturn_family_le_sampling_physical {P Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hindep : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, Z k i j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (hphysical : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (q : Ω → Option (Fin 15) → κ → ℝ)
    (pick : P → Ω → Option (Option (Fin 15) × κ)) (η : P → ℝ)
    (hη : ∀ p, 0 ≤ η p)
    (hcert : ∀ p ω t k, pick p ω = some (t, k) →
      pairPhysicalBoxCertificate
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ p ω t k, pick p ω = some (t, k) → q ω t k ≤ (η p) ^ 2) :
    μ (⋃ p, pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w (pick p) (η p)) ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_family_le_physical μ e (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    u v w q pick η (1 / 40) hη hphysical hcert haccept
    (measure_pairScheduledBox_failure_le μ Z θ r hindep hm hb hmean hθ hr)

end Qatlib.QuantumParameterGeneration
