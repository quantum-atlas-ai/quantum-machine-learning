module

public import QuantumMachineLearning.QuantumParameterGeneration.PairAdaptiveConfidence
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-- The mean of the first n original bounded moment observations. -/
noncomputable def pairSampleMean {Ω : Type*} (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ j ∈ Finset.range n, Z j ω) / n

/-- Bounded observations are centered sub-Gaussian, derived from Hoeffding's lemma. -/
theorem pairCenteredObservation_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ℝ) (θ : ℝ)
    (hm : AEMeasurable Z μ) (hb : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∫ ω, Z ω ∂μ = θ) :
    HasSubgaussianMGF (fun ω => Z ω - θ) 1 μ := by
  have h := hasSubgaussianMGF_of_mem_Icc hm hb
  rw [hmean] at h
  norm_num at h ⊢
  exact h

/-- Temporal independence is needed only for this one coordinate's observations. -/
theorem pairSampleMean_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (θ : ℝ)
    (hindep : iIndepFun Z μ)
    (hm : ∀ j, AEMeasurable (Z j) μ)
    (hb : ∀ j, ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ j, ∫ ω, Z j ω ∂μ = θ)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    μ {ω | r < |pairSampleMean Z n ω - θ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * r ^ 2 / 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnR
  have hcent : iIndepFun (fun j ω => Z j ω - θ) μ :=
    hindep.comp (fun _ x => x - θ) (fun _ => measurable_id.sub_const θ)
  have hsum : HasSubgaussianMGF
      (fun ω => ∑ j ∈ Finset.range n, (Z j ω - θ)) (n : ℝ≥0) μ := by
    simpa using HasSubgaussianMGF.sum_of_iIndepFun hcent
      (c := fun _ => (1 : ℝ≥0)) (s := Finset.range n)
      (fun j _ => pairCenteredObservation_subgaussian μ (Z j) θ (hm j) (hb j) (hmean j))
  have hmul : 0 ≤ (n : ℝ) * r := mul_nonneg hnR.le hr
  have he : -((n : ℝ) * r) ^ 2 / (2 * (n : ℝ)) = -(n : ℝ) * r ^ 2 / 2 := by
    field_simp
  have hup := hsum.measure_ge_le hmul
  have hdown := hsum.neg.measure_ge_le hmul
  simp only [NNReal.coe_natCast, Pi.neg_apply, he] at hup hdown
  have hidentity (ω : Ω) :
      (∑ j ∈ Finset.range n, (Z j ω - θ)) = (n : ℝ) * (pairSampleMean Z n ω - θ) := by
    simp only [pairSampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    field_simp
  have hsub : {ω | r < |pairSampleMean Z n ω - θ|} ⊆
      {ω | (n : ℝ) * r ≤ ∑ j ∈ Finset.range n, (Z j ω - θ)} ∪
      {ω | (n : ℝ) * r ≤ -(∑ j ∈ Finset.range n, (Z j ω - θ))} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rw [hidentity]
    change r < |pairSampleMean Z n ω - θ| at hω
    rcases lt_abs.mp hω with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_left h.le hnR.le)
    · right
      nlinarith [mul_le_mul_of_nonneg_left h.le hnR.le]
  have hreal : μ.real {ω | r < |pairSampleMean Z n ω - θ|} ≤
      2 * Real.exp (-(n : ℝ) * r ^ 2 / 2) := by
    calc
      _ ≤ μ.real ({ω | (n : ℝ) * r ≤ ∑ j ∈ Finset.range n, (Z j ω - θ)} ∪
          {ω | (n : ℝ) * r ≤ -(∑ j ∈ Finset.range n, (Z j ω - θ))}) :=
        measureReal_mono hsub
      _ ≤ μ.real {ω | (n : ℝ) * r ≤ ∑ j ∈ Finset.range n, (Z j ω - θ)} +
          μ.real {ω | (n : ℝ) * r ≤ -(∑ j ∈ Finset.range n, (Z j ω - θ))} :=
        measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(n : ℝ) * r ^ 2 / 2) := by
        change _ ≤ _ at hdown
        linarith
  rw [← ofReal_measureReal (μ := μ) (s := {ω | r < |pairSampleMean Z n ω - θ|})]
  exact ENNReal.ofReal_le_ofReal hreal

/-- An outward radius preserves the desired two-sided Hoeffding budget. -/
theorem pairHoeffdingRadius_bound (n : ℕ) (hn : 0 < n) (A r : ℝ)
    (hA : 1 ≤ A) (hr : Real.sqrt (2 * Real.log A / n) ≤ r) :
    2 * Real.exp (-(n : ℝ) * r ^ 2 / 2) ≤ 2 / A := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hx : 0 ≤ 2 * Real.log A / n :=
    div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hA)) hnR.le
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have hsq : 2 * Real.log A / n ≤ r ^ 2 := by
    nlinarith [Real.sq_sqrt hx, mul_self_le_mul_self (Real.sqrt_nonneg _) hr]
  have hexp : -(n : ℝ) * r ^ 2 / 2 ≤ -Real.log A := by
    have := (div_le_iff₀ hnR).mp hsq
    nlinarith
  calc
    _ ≤ 2 * Real.exp (-Real.log A) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)
    _ = 2 / A := by rw [Real.exp_neg, Real.exp_log hA0, div_eq_mul_inv]

/-- The actual endpoint scale, with outward floor after clipping. -/
noncomputable def pairSampleLowerGrid (m r : ℝ) : ℝ :=
  (⌊(65536 : ℝ) * max (-(1 / 2 : ℝ)) (m - r)⌋ : ℝ) / 65536

/-- The actual endpoint scale, with outward ceiling after clipping. -/
noncomputable def pairSampleUpperGrid (m r : ℝ) : ℝ :=
  (⌈(65536 : ℝ) * min (1 / 2 : ℝ) (m + r)⌉ : ℝ) / 65536

theorem pairSampleLowerGrid_le (m r : ℝ) :
    pairSampleLowerGrid m r ≤ max (-(1 / 2 : ℝ)) (m - r) := by
  unfold pairSampleLowerGrid
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 65536)).mpr
  simpa only [mul_comm] using Int.floor_le ((65536 : ℝ) * max (-(1 / 2 : ℝ)) (m - r))

theorem le_pairSampleUpperGrid (m r : ℝ) :
    min (1 / 2 : ℝ) (m + r) ≤ pairSampleUpperGrid m r := by
  unfold pairSampleUpperGrid
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 65536)).mpr
  simpa only [mul_comm] using Int.le_ceil ((65536 : ℝ) * min (1 / 2 : ℝ) (m + r))

/-- On the bounded-mean event, clipping and outward integer rounding retain the true mean. -/
theorem pairSampleGrid_covers (m r θ : ℝ) (hθ : θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hclose : |m - θ| ≤ r) :
    pairSampleLowerGrid m r ≤ θ ∧ θ ≤ pairSampleUpperGrid m r := by
  have h := abs_le.mp hclose
  exact ⟨(pairSampleLowerGrid_le m r).trans (max_le hθ.1 (by linarith)),
    (le_min hθ.2 (by linarith)).trans (le_pairSampleUpperGrid m r)⟩

/-- No pointwise coverage premise is assumed: it follows from bounded independent draws. -/
theorem measure_pairSampleGrid_failure_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (θ : ℝ)
    (hindep : iIndepFun Z μ) (hm : ∀ j, AEMeasurable (Z j) μ)
    (hb : ∀ j, ∀ᵐ ω ∂μ, Z j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ j, ∫ ω, Z j ω ∂μ = θ)
    (hθ : θ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (n : ℕ) (hn : 0 < n) (A r : ℝ) (hA : 1 ≤ A)
    (hr : Real.sqrt (2 * Real.log A / n) ≤ r) :
    μ {ω | ¬ (pairSampleLowerGrid (pairSampleMean Z n ω) r ≤ θ ∧
      θ ≤ pairSampleUpperGrid (pairSampleMean Z n ω) r)} ≤ ENNReal.ofReal (2 / A) := by
  have hsub : {ω | ¬ (pairSampleLowerGrid (pairSampleMean Z n ω) r ≤ θ ∧
      θ ≤ pairSampleUpperGrid (pairSampleMean Z n ω) r)} ⊆
      {ω | r < |pairSampleMean Z n ω - θ|} := by
    intro ω hω
    exact lt_of_not_ge (fun h => hω (pairSampleGrid_covers _ _ _ hθ h))
  exact (measure_mono hsub).trans
    ((pairSampleMean_tail μ Z θ hindep hm hb hmean n hn r
      ((Real.sqrt_nonneg _).trans hr)).trans
      (ENNReal.ofReal_le_ofReal (pairHoeffdingRadius_bound n hn A r hA hr)))

/-- Exactly the fifteen positive looks 2^5 through 2^19. -/
def pairPositiveSampleSize (t : Fin 15) : ℕ := 2 ^ (t.val + 5)

def pairLookSampleSize : Option (Fin 15) → ℕ
  | none => 0
  | some t => pairPositiveSampleSize t

theorem pairPositiveSampleSize_pos (t : Fin 15) : 0 < pairPositiveSampleSize t :=
  pow_pos (by decide) _

/-- Zero-look intervals are deterministic; positive intervals use the actual rounded means. -/
noncomputable def pairScheduledLower {Ω ι : Type*} (Z : ι → ℕ → Ω → ℝ)
    (r : Fin 15 → ℝ) (ω : Ω) : Option (Fin 15) → ι → ℝ
  | none, _ => -(1 / 2 : ℝ)
  | some t, i => pairSampleLowerGrid (pairSampleMean (Z i) (pairPositiveSampleSize t) ω) (r t)

noncomputable def pairScheduledUpper {Ω ι : Type*} (Z : ι → ℕ → Ω → ℝ)
    (r : Fin 15 → ℝ) (ω : Ω) : Option (Fin 15) → ι → ℝ
  | none, _ => (1 / 2 : ℝ)
  | some t, i => pairSampleUpperGrid (pairSampleMean (Z i) (pairPositiveSampleSize t) ω) (r t)

noncomputable def pairSamplingLogArgument (ι : Type*) [Fintype ι] : ℝ :=
  80 * 3 * (Fintype.card ι : ℝ) * 15

/-- N=0 consumes no probability budget; only fifteen positive looks are charged. -/
noncomputable def pairScheduleBudget (ι : Type*) [Fintype ι] : Option (Fin 15) → ℝ≥0∞
  | none => 0
  | some _ => pairCoordinateBudget (Fin 15) ι (1 / 40)

theorem pairSamplingLogArgument_ge_one (ι : Type*) [Fintype ι] [Nonempty ι] :
    1 ≤ pairSamplingLogArgument ι := by
  have hc : (1 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Fintype.card_pos
  unfold pairSamplingLogArgument
  nlinarith

theorem pairSamplingBudget_eq (ι : Type*) [Fintype ι] [Nonempty ι] :
    ENNReal.ofReal (2 / pairSamplingLogArgument ι) =
      pairCoordinateBudget (Fin 15) ι (1 / 40) := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have he : 2 / pairSamplingLogArgument ι =
      (1 / 40 : ℝ) / (3 * (Fintype.card ι : ℝ) * 15) := by
    unfold pairSamplingLogArgument
    field_simp
    ring
  rw [he, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 40)]
  simp [pairCoordinateBudget, ENNReal.ofReal_mul]

theorem pairScheduleBudget_sum_le (ι : Type*) [Fintype ι] :
    (∑ t : Option (Fin 15), ∑ _i : ι,
      (pairScheduleBudget ι t + pairScheduleBudget ι t + pairScheduleBudget ι t)) ≤
      (1 / 40 : ℝ≥0∞) := by
  simpa only [Fintype.sum_option, pairScheduleBudget, add_zero, zero_add,
    Finset.sum_const_zero] using
    pairCoordinateBudget_sum_le (Fin 15) ι (1 / 40)

/-- One coordinate's schedule, including the deterministic zero-look interval. -/
theorem measure_pairScheduledMoment_failure_le {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ι → ℕ → Ω → ℝ) (θ : ι → ℝ) (r : Fin 15 → ℝ)
    (hindep : ∀ i, iIndepFun (Z i) μ)
    (hm : ∀ i j, AEMeasurable (Z i j) μ)
    (hb : ∀ i j, ∀ᵐ ω ∂μ, Z i j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ i j, ∫ ω, Z i j ω ∂μ = θ i)
    (hθ : ∀ i, θ i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t) (t : Option (Fin 15)) (i : ι) :
    μ (pairMomentFailure θ (pairScheduledLower Z r) (pairScheduledUpper Z r) t i) ≤
      pairScheduleBudget ι t := by
  cases t with
  | none =>
    have he : pairMomentFailure θ (pairScheduledLower Z r) (pairScheduledUpper Z r)
        none i = ∅ := by
      ext ω
      simp only [pairMomentFailure, pairScheduledLower, pairScheduledUpper,
        Set.mem_setOf_eq, Set.mem_empty_iff_false]
      exact iff_false_intro (fun h => h (hθ i))
    simp [he, pairScheduleBudget]
  | some t =>
    letI : Nonempty ι := ⟨i⟩
    simpa only [pairMomentFailure, pairScheduledLower, pairScheduledUpper,
      pairScheduleBudget, pairSamplingBudget_eq] using
      measure_pairSampleGrid_failure_le μ (Z i) (θ i) (hindep i) (hm i) (hb i)
        (hmean i) (hθ i) (pairPositiveSampleSize t) (pairPositiveSampleSize_pos t)
        (pairSamplingLogArgument ι) (r t) (pairSamplingLogArgument_ge_one ι) (hr t)

/-- Full three-moment coverage for the original sixteen-look schedule, from sample hypotheses. -/
theorem measure_pairScheduledBox_failure_le {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hindep : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, Z k i j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t) :
    μ (pairBoxGood (θ 0) (θ 1) (θ 2)
      (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
      (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
      (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r))ᶜ ≤
      (1 / 40 : ℝ≥0∞) := by
  have h (k : Fin 3) (t : Option (Fin 15)) (i : ι) :=
    measure_pairScheduledMoment_failure_le μ (Z k) (θ k) r
      (hindep k) (hm k) (hb k) (hmean k) (hθ k) hr t i
  exact (measure_pairBoxGood_compl_le μ (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    (fun t _ => pairScheduleBudget ι t) (fun t _ => pairScheduleBudget ι t)
    (fun t _ => pairScheduleBudget ι t) (h 0) (h 1) (h 2)).trans
      (pairScheduleBudget_sum_le ι)

/-- Measurable moment maps of independent complete records preserve temporal independence. -/
theorem pairMomentObservation_independent {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] (μ : Measure Ω) (records : ℕ → Ω → R)
    (hindep : iIndepFun records μ) (f : R → ℝ) (hf : Measurable f) :
    iIndepFun (fun j ω => f (records j ω)) μ :=
  hindep.comp (fun _ => f) (fun _ => hf)

/-- Concentration for an actual measured coordinate of each original record. -/
theorem pairSampleMean_tail_of_records {Ω R : Type*} [MeasurableSpace Ω]
    [MeasurableSpace R] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (records : ℕ → Ω → R) (hindep : iIndepFun records μ)
    (hm : ∀ j, AEMeasurable (records j) μ) (f : R → ℝ) (hf : Measurable f)
    (hb : ∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) (θ : ℝ)
    (hmean : ∀ j, ∫ ω, f (records j ω) ∂μ = θ)
    (n : ℕ) (hn : 0 < n) (r : ℝ) (hr : 0 ≤ r) :
    μ {ω | r < |pairSampleMean (fun j ω => f (records j ω)) n ω - θ|} ≤
      ENNReal.ofReal (2 * Real.exp (-(n : ℝ) * r ^ 2 / 2)) :=
  pairSampleMean_tail μ _ θ (pairMomentObservation_independent μ records hindep f hf)
    (fun j => hf.comp_aemeasurable (hm j))
    (fun j => ae_of_all _ (fun ω => hb (records j ω)))
    hmean n hn r hr

/-- Sample assumptions now imply the adaptive-return guarantee on the actual original record space. -/
theorem measure_pairAdaptiveBadReturn_le_sampling {Ω κ ι X Y : Type*}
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
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (q : Ω → Option (Fin 15) → κ → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (hcert : ∀ ω t k, pick ω = some (t, k) →
      pairUniformBoxCertificate
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ ω t k, pick ω = some (t, k) → q ω t k ≤ η ^ 2) :
    μ (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w pick η) ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le μ e (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    u v w q pick η (1 / 40) hη hcert haccept
    (measure_pairScheduledBox_failure_le μ Z θ r hindep hm hb hmean hθ hr)

/-- The explicit expansion certificate has no additional uniform-bound premise. -/
theorem measure_pairAdaptiveBadReturn_le_sampling_box {Ω κ ι X Y : Type*}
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
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      pairBoxExpansionBound
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) ≤ η ^ 2) :
    μ (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w pick η) ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_box μ e (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    u v w pick η (1 / 40) hη haccept
    (measure_pairScheduledBox_failure_le μ Z θ r hindep hm hb hmean hθ hr)

/-- Arbitrarily many policies and tolerances share this one sampling event. -/
theorem measure_pairAdaptiveBadReturn_family_le_sampling {P Ω κ ι X Y : Type*}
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
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (q : Ω → Option (Fin 15) → κ → ℝ)
    (pick : P → Ω → Option (Option (Fin 15) × κ)) (η : P → ℝ)
    (hη : ∀ p, 0 ≤ η p)
    (hcert : ∀ p ω t k, pick p ω = some (t, k) →
      pairUniformBoxCertificate
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k) (q ω t k))
    (haccept : ∀ p ω t k, pick p ω = some (t, k) → q ω t k ≤ (η p) ^ 2) :
    μ (⋃ p, pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w (pick p) (η p)) ≤
      (1 / 40 : ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_family_le μ e (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    u v w q pick η (1 / 40) hη hcert haccept
    (measure_pairScheduledBox_failure_le μ Z θ r hindep hm hb hmean hθ hr)

end Qatlib.QuantumParameterGeneration
