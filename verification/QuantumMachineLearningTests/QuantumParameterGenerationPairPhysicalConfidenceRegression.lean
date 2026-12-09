import QuantumMachineLearning.QuantumParameterGeneration.PairPhysicalConfidence
import Mathlib.MeasureTheory.Measure.MeasureSpace

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

-- Membership exposes the original three intervals and all four mass constraints.
example (la ra lb rb lc rc a b c : ℝ) :
    (a, b, c) ∈ pairPhysicalBox la ra lb rb lc rc ↔
      (la ≤ a ∧ a ≤ ra) ∧ (lb ≤ b ∧ b ≤ rb) ∧ (lc ≤ c ∧ c ≤ rc) ∧
      (0 ≤ 1+a+b+c ∧ 0 ≤ 1+a-b-c ∧ 0 ≤ 1-a+b-c ∧ 0 ≤ 1-a-b+c) := Iff.rfl

-- Neither the local supremum nor the error theorem assumes a fit in the box.
example (la ra lb rb lc rc a b c u v w : ℝ)
    (ha : la ≤ a ∧ a ≤ ra) (hb : lb ≤ b ∧ b ≤ rb) (hc : lc ≤ c ∧ c ≤ rc)
    (hp : pairSpinAdmissible a b c) :
    |u*(a-u)+v*(b-v)+w*(c-w)| ≤ pairPhysicalH la ra lb rb lc rc u v w ∧
      (a-u)^2+(b-v)^2+(c-w)^2 ≤ pairPhysicalD la ra lb rb lc rc u v w :=
  pairPhysical_local_bounds la ra lb rb lc rc a b c u v w ⟨ha,hb,hc,hp⟩

example {ι : Type*} [Fintype ι] (la ra lb rb lc rc u v w : ι → ℝ)
    (hP : ∀ i, ∃ a b c, (la i ≤ a ∧ a ≤ ra i) ∧ (lb i ≤ b ∧ b ≤ rb i) ∧
      (lc i ≤ c ∧ c ≤ rc i) ∧ pairSpinAdmissible a b c) :
    pairPhysicalExpansionBound la ra lb rb lc rc u v w ≤
      pairBoxExpansionBound la ra lb rb lc rc u v w := by
  apply pairPhysicalExpansionBound_le_box
  intro i
  obtain ⟨a,b,c,ha,hb,hc,hp⟩ := hP i
  exact ⟨(a,b,c),ha,hb,hc,hp⟩

-- The output is an RMS over all original records, including nuisance symbols.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i)
    (hp : ∀ i, pairSpinAdmissible (a i) (b i) (c i)) :
    Real.sqrt ((∑ x : X, (pairRecordProb e a b c x-pairRecordProb e u v w x)^2) /
      (Fintype.card X : ℝ)) ≤
      Real.sqrt (pairPhysicalExpansionBound la ra lb rb lc rc u v w) /
        (4^(Fintype.card ι) * Fintype.card Y) :=
  pairRecordProb_rms_le_physicalExpansion e la ra lb rb lc rc a b c u v w ha hb hc hp

private theorem physicalLine_point :
    ((1/2 : ℝ), (1/2 : ℝ), (0 : ℝ)) ∈
      pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) := by
  norm_num [pairPhysicalBox, pairSpinAdmissible]

private theorem physicalLine_local (x : ℝ × ℝ × ℝ)
    (hx : x ∈ pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2)) :
    |pairLinearError x.1 x.2.1 x.2.2 (1/2) (1/2) (1/4)| ≤ 1/16 ∧
      pairSquaredError x.1 x.2.1 x.2.2 (1/2) (1/2) (1/4) ≤ 1/16 := by
  have ha : x.1 = 1/2 := le_antisymm hx.1.2 hx.1.1
  have hb : x.2.1 = 1/2 := le_antisymm hx.2.1.2 hx.2.1.1
  have hp := hx.2.2.2
  unfold pairSpinAdmissible at hp
  have hc0 : 0 ≤ x.2.2 := by rw [ha, hb] at hp; linarith [hp.2.2.2]
  have h := pairBox_local_bounds (1/2) (1/2) (1/2) (1/2) 0 (1/2)
    x.1 x.2.1 x.2.2 (1/2) (1/2) (1/4) hx.1 hx.2.1 ⟨hc0,hx.2.2.1.2⟩
  norm_num [pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD] at h
  exact h

private theorem physicalLine_envelopes :
    pairPhysicalH (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) = 1/16 ∧
    pairPhysicalD (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) = 1/16 := by
  have hP : (pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2)).Nonempty :=
    ⟨(1/2,1/2,0),physicalLine_point⟩
  have h := pairPhysical_local_bounds (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2)
    (1/2) (1/2) 0 (1/2) (1/2) (1/4) physicalLine_point
  norm_num [pairLinearError, pairSquaredError] at h
  constructor
  · apply le_antisymm _ h.1
    apply csSup_le (hP.image _)
    rintro y ⟨x,hx,rfl⟩
    exact (physicalLine_local x hx).1
  · apply le_antisymm _ h.2
    apply csSup_le (hP.image _)
    rintro y ⟨x,hx,rfl⟩
    exact (physicalLine_local x hx).2

-- The original rectangle still has c in [-(1/2),1/2]; positivity itself removes c<0.
example :
    pairPhysicalH (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) = 1/16 ∧
    pairPhysicalD (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) = 1/16 :=
  physicalLine_envelopes

private theorem physicalLine_expansion :
    pairPhysicalExpansionBound (fun _ : Fin 1 => 1/2) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2)) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) = 1/16 := by
  norm_num [pairPhysicalExpansionBound, pairExpansionBound, Fin.prod_univ_succ,
    physicalLine_envelopes.1, physicalLine_envelopes.2, pairFitEnergy]

example :
    pairBoxExpansionBound (fun _ : Fin 1 => 1/2) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2)) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) = 9/16 ∧
    pairPhysicalExpansionBound (fun _ : Fin 1 => 1/2) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2)) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) = 1/16 := by
  refine ⟨?_,physicalLine_expansion⟩
  norm_num [pairBoxExpansionBound, pairExpansionBound, Fin.prod_univ_succ,
    pairBoxH, pairBoxLinearLo, pairBoxLinearHi, pairBoxD, pairFitEnergy]

-- A tighter physical certificate is genuinely not a whole-rectangle certificate.
example :
    ¬ pairUniformBoxCertificate (fun _ : Fin 1 => 1/2) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2)) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) (1/16) := by
  intro h
  have hb := h (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2))
    (by intro i; norm_num) (by intro i; norm_num) (by intro i; norm_num)
  norm_num [pairKernelContrast, pairProductKernel, Fin.prod_univ_succ] at hb

example :
    pairPhysicalBoxCertificate (fun _ : Fin 1 => 1/2) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2)) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) (1/16) := by
  rw [← physicalLine_expansion]
  exact pairPhysicalBoxCertificate_expansion _ _ _ _ _ _ _ _ _

-- Empty physical sets are distinguished from physical coverage.
example : pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have ha : x.1 = 1/2 := le_antisymm hx.1.2 hx.1.1
  have hb : x.2.1 = 1/2 := le_antisymm hx.2.1.2 hx.2.1.1
  have hc : x.2.2 = -(1/2) := le_antisymm hx.2.2.1.2 hx.2.2.1.1
  have hp := hx.2.2.2
  norm_num [pairSpinAdmissible, ha, hb, hc] at hp

example (la ra lb rb lc rc u v w : Fin 0 → ℝ) :
    pairPhysicalExpansionBound la ra lb rb lc rc u v w = 0 := by
  norm_num [pairPhysicalExpansionBound, pairExpansionBound]

-- A nonempty original alphabet with nuisance Bool, a genuine return, and a
-- data-dependent look. The certificate is 1/16 and the tolerance is 1/4.
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (choose : Ω → Bool) :
    μ (pairAdaptiveBadReturn (Equiv.refl ((Fin 1 → Bool × Bool) × Bool))
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 0)
      (fun _ _ (_ : Unit) _ => 1/2) (fun _ _ _ _ => 1/2) (fun _ _ _ _ => 1/4)
      (fun ω => some (choose ω, ())) (1/4)) ≤ 0 := by
  apply measure_pairAdaptiveBadReturn_le_physicalExpansion μ _
    (fun _ => 1/2) (fun _ => 1/2) (fun _ => 0)
    (fun _ _ _ => 1/2) (fun _ _ _ => 1/2)
    (fun _ _ _ => 1/2) (fun _ _ _ => 1/2)
    (fun _ _ _ => -(1/2)) (fun _ _ _ => 1/2)
    _ _ _ _ _ _ (by norm_num)
  · intro i
    norm_num [pairSpinAdmissible]
  · intro ω t k _
    change pairPhysicalExpansionBound (fun _ : Fin 1 => 1/2) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2)) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) ≤ (1/4 : ℝ)^2
    rw [physicalLine_expansion]
    norm_num
  · have hg : pairBoxGood (fun _ : Fin 1 => (1/2 : ℝ)) (fun _ => 1/2) (fun _ => 0)
        (fun _ : Ω => fun _ : Bool => fun _ => 1/2) (fun _ _ _ => 1/2)
        (fun _ _ _ => 1/2) (fun _ _ _ => 1/2)
        (fun _ _ _ => -(1/2)) (fun _ _ _ => 1/2) = Set.univ := by
      ext ω
      simp [pairBoxGood]
    rw [hg]
    simp

-- Concrete T_phys, complete original-record error, actual schedule, no coverage
-- or uniform-error hypothesis supplied by this consumer.
example {Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hi : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, -1 ≤ Z k i j ω ∧ Z k i j ω ≤ 1)
    (he : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, -(1/2 : ℝ) ≤ θ k i ∧ θ k i ≤ 1/2)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (hp : ∀ i, 0 ≤ 1+θ 0 i+θ 1 i+θ 2 i ∧ 0 ≤ 1+θ 0 i-θ 1 i-θ 2 i ∧
      0 ≤ 1-θ 0 i+θ 1 i-θ 2 i ∧ 0 ≤ 1-θ 0 i-θ 1 i+θ 2 i)
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (ha : ∀ ω t k, pick ω = some (t,k) →
      pairPhysicalExpansionBound
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) ≤ η^2) :
    μ {ω | ∃ t k, pick ω = some (t,k) ∧
      η < (4^(Fintype.card ι) * (Fintype.card Y : ℝ)) *
        Real.sqrt ((∑ x : X, (pairRecordProb e (θ 0) (θ 1) (θ 2) x -
          pairRecordProb e (u ω t k) (v ω t k) (w ω t k) x)^2) /
          (Fintype.card X : ℝ))} ≤ (1/40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_sampling_physicalExpansion μ e Z θ r
    hi hm hb he hθ hr hp u v w pick η hη ha

-- A family can be uncountable: the conclusion intentionally remains outer measure.
example {P Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ)
    (u v w : Ω → τ → κ → ι → ℝ) (q : Ω → τ → κ → ℝ)
    (pick : P → Ω → Option (τ × κ)) (η : P → ℝ) (δ : ℝ≥0∞)
    (hη : ∀ p, 0 ≤ η p) (hp : ∀ i, pairSpinAdmissible (a i) (b i) (c i))
    (hq : ∀ p ω t k, pick p ω = some (t,k) →
      pairPhysicalBoxCertificate (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (ha : ∀ p ω t k, pick p ω = some (t,k) → q ω t k ≤ (η p)^2)
    (hc : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (⋃ p, pairAdaptiveBadReturn e a b c u v w (pick p) (η p)) ≤ δ :=
  measure_pairAdaptiveBadReturn_family_le_physical μ e a b c la ra lb rb lc rc
    u v w q pick η δ hη hp hq ha hc

example {ι : Type*} [Fintype ι] (la ra lb rb lc rc u v w : ι → ℝ) (Q : ℝ)
    (hQ : ∀ aa bb cc : ι → ℝ,
      (∀ i, la i ≤ aa i ∧ aa i ≤ ra i) →
      (∀ i, lb i ≤ bb i ∧ bb i ≤ rb i) →
      (∀ i, lc i ≤ cc i ∧ cc i ≤ rc i) → pairKernelContrast aa bb cc u v w ≤ Q) :
    ∀ aa bb cc : ι → ℝ,
      (∀ i, la i ≤ aa i ∧ aa i ≤ ra i) →
      (∀ i, lb i ≤ bb i ∧ bb i ≤ rb i) →
      (∀ i, lc i ≤ cc i ∧ cc i ≤ rc i) →
      (∀ i, pairSpinAdmissible (aa i) (bb i) (cc i)) →
      pairKernelContrast aa bb cc u v w ≤
        min Q (min (pairBoxExpansionBound la ra lb rb lc rc u v w)
          (pairPhysicalExpansionBound la ra lb rb lc rc u v w)) :=
  pairPhysicalBoxCertificate_safeMin la ra lb rb lc rc u v w Q hQ

#print axioms pairPhysical_local_bounds
#print axioms pairPhysicalExpansionBound_le_box
#print axioms pairKernelContrast_le_physicalExpansion
#print axioms pairRecordProb_rms_le_physicalExpansion
#print axioms pairAdaptiveBadReturn_subset_physical
#print axioms measure_pairAdaptiveBadReturn_le_sampling_physicalExpansion
#print axioms measure_pairAdaptiveBadReturn_family_le_sampling_physical
#print axioms pairPhysicalBoxCertificate_safeMin

end Qatlib.QuantumParameterGeneration
