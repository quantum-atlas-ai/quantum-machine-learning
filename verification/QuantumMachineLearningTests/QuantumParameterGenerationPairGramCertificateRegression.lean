import QuantumMachineLearning.QuantumParameterGeneration.PairGramCertificate
import Mathlib.MeasureTheory.Measure.MeasureSpace

/-! Literal consumers for the implemented Gram Q, same-block subtraction,
whole-box domain, original record normalization and adaptive sampling. -/
set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

-- Literal finite-product theorem, with the precise diagonal and cross-block expression.
example {ι : Type*} (s : Finset ι) (α β γ A C D : ι → ℝ)
    (hA : ∀ i ∈ s, 0 < A i)
    (hα : ∀ i ∈ s, |α i| ≤ A i) (hβ : ∀ i ∈ s, |β i| ≤ A i)
    (hγ : ∀ i ∈ s, |γ i| ≤ A i)
    (hαγ : ∀ i ∈ s, |α i-γ i| ≤ C i) (hγβ : ∀ i ∈ s, |γ i-β i| ≤ C i)
    (hd : ∀ i ∈ s, |α i-2*γ i+β i| ≤ D i) :
    |(∏ i ∈ s, α i)-2*(∏ i ∈ s, γ i)+(∏ i ∈ s, β i)| ≤
      (∏ i ∈ s, A i) * ((∑ i ∈ s, D i/A i) +
        (∑ i ∈ s, C i/A i)^2 - ∑ i ∈ s, (C i/A i)^2) :=
  productGram_abs_le s α β γ A C D hA hα hβ hγ hαγ hγβ hd

-- Empty and singleton cases must not require a positive block count.
example (A C D : Fin 0 → ℝ) : productGramBound Finset.univ A C D = 0 := by
  norm_num [productGramBound]

example (A C D : Fin 1 → ℝ) (hA : A 0 ≠ 0) :
    productGramBound Finset.univ A C D = D 0 := by
  simp only [productGramBound, Fin.prod_univ_one, Fin.sum_univ_one]
  field_simp [hA]
  ring

-- Cross-block terms occur twice; within-block self terms cancel exactly.
example (A C D : Fin 2 → ℝ) (hA : ∀ i, A i ≠ 0) :
    productGramBound Finset.univ A C D =
      A 0 * D 1 + A 1 * D 0 + 2 * C 0 * C 1 := by
  simp [productGramBound, Fin.prod_univ_succ, Fin.sum_univ_succ]
  field_simp [hA 0, hA 1]
  ring

example (l r u : ℝ) :
    (max |l-u| |r-u|)^2 = max ((l-u)^2) ((r-u)^2) :=
  pairGramDelta_sq l r u

-- A legal retained fit of magnitude one is outside the source range and this box.
example : pairGramRadius (-(1/2)) (1/2) 1 = 1 ∧
    pairGramDelta (-(1/2)) (1/2) 1 = 3/2 ∧ pairSpinAdmissible 1 0 0 := by
  norm_num [pairGramRadius, pairGramDelta, pairSpinAdmissible]

example : pairBoxGramBound (ι := Fin 1)
    (fun _ => -(1/2)) (fun _ => 1/2) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) = 9/4 := by
  norm_num [pairBoxGramBound, productGramBound, pairBoxGramA, pairBoxGramC,
    pairBoxGramD, pairFitEnergy, pairGramRadius, pairGramDelta]

-- One block: Q is the exact three-coordinate box error, without spurious cross terms.
example : pairBoxGramBound (ι := Fin 1)
    (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/2)
    (fun _ => -(1/2)) (fun _ => 1/2)
    (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) = 9/16 := by
  norm_num [pairBoxGramBound, productGramBound, pairBoxGramA, pairBoxGramC,
    pairBoxGramD, pairFitEnergy, pairGramRadius, pairGramDelta]

-- The corner excluded by physical clipping is still in the Gram theorem's rectangle.
example : ¬ pairSpinAdmissible (1/2) (1/2) (-(1/2)) ∧
    pairKernelContrast (ι := Fin 1) (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2))
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4) ≤ 9/16 := by
  constructor
  · norm_num [pairSpinAdmissible]
  · have h := pairKernelContrast_le_boxGram (ι := Fin 1)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/2)
      (fun _ => -(1/2)) (fun _ => 1/2)
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => -(1/2))
      (fun _ => 1/2) (fun _ => 1/2) (fun _ => 1/4)
      (by intro i; norm_num) (by intro i; norm_num) (by intro i; norm_num)
    norm_num [pairBoxGramBound, productGramBound, pairBoxGramA, pairBoxGramC,
      pairBoxGramD, pairFitEnergy, pairGramRadius, pairGramDelta] at h ⊢
    exact h

example : pairBoxGramBound (ι := Fin 2)
    (fun _ => -(1/2)) (fun _ => 1/2) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0)
    (fun _ => 1/2) (fun _ => 0) (fun _ => 0) = 3 := by
  norm_num [pairBoxGramBound, productGramBound, pairBoxGramA, pairBoxGramC,
    pairBoxGramD, pairFitEnergy, pairGramRadius, pairGramDelta,
    Fin.prod_univ_succ, Fin.sum_univ_succ]

-- Both certificates are proved here; no hypothesized Q-validity premise remains.
example {ι : Type*} [Fintype ι] (la ra lb rb lc rc u v w : ι → ℝ) :
    ∀ a b c : ι → ℝ,
      (∀ i, la i ≤ a i ∧ a i ≤ ra i) →
      (∀ i, lb i ≤ b i ∧ b i ≤ rb i) →
      (∀ i, lc i ≤ c i ∧ c i ≤ rc i) →
      pairKernelContrast a b c u v w ≤
        min (pairBoxGramBound la ra lb rb lc rc u v w)
          (pairBoxExpansionBound la ra lb rb lc rc u v w) :=
  pairUniformBoxCertificate_gramSafeMin la ra lb rb lc rc u v w

-- Literal RMS on all original records, not on the data sample space.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x-pairRecordProb e u v w x)^2) /
      (Fintype.card X : ℝ)) ≤
      Real.sqrt (min (pairBoxGramBound la ra lb rb lc rc u v w)
        (pairBoxExpansionBound la ra lb rb lc rc u v w)) /
          ((4:ℝ)^Fintype.card ι * Fintype.card Y) :=
  pairRecordProb_rms_le_gramSafeMin e la ra lb rb lc rc a b c u v w ha hb hc

-- This binds every sampling hypothesis, and uses the actual Q/T formula.
example {Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hindep : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, Z k i j ω ∈ Set.Icc (-1:ℝ) 1)
    (hmean : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (hr : ∀ t, Real.sqrt (2*Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t,k) →
      min (pairBoxGramBound
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k))
        (pairBoxExpansionBound
          (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
          (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
          (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
          (u ω t k) (v ω t k) (w ω t k)) ≤ η^2) :
    μ {ω | ∃ t k, pick ω = some (t,k) ∧
      η < ((4:ℝ)^Fintype.card ι*Fintype.card Y) *
        Real.sqrt ((∑ x, (pairRecordProb e (θ 0) (θ 1) (θ 2) x -
          pairRecordProb e (u ω t k) (v ω t k) (w ω t k) x)^2) /
            (Fintype.card X : ℝ))} ≤ (1/40:ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_sampling_gramSafeMin μ e Z θ r hindep hm hb hmean hθ hr
    u v w pick η hη haccept

private abbrev GramRecord := (Fin 1 → Bool × Bool) × Fin 64
private noncomputable def gramAdaptiveFit (ω : Bool) : Fin 1 → ℝ := fun _ => if ω then 1/2 else 0

-- A nonempty block, 256 complete records, two data-dependent fits, actual return,
-- and exact threshold equality. No always-None or empty-index escape is used.
example [MeasurableSpace Bool] (μ : Measure Bool) :
    μ (pairAdaptiveBadReturn (Equiv.refl GramRecord)
      (fun _ => 1/4) (fun _ => 0) (fun _ => 0)
      (fun ω (_t : Unit) (_k : Unit) => gramAdaptiveFit ω)
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 0)
      (fun _ => some ((),())) (1/4)) ≤ 0 := by
  apply measure_pairAdaptiveBadReturn_le_gramSafeMin μ (Equiv.refl GramRecord)
    (fun _ => 1/4) (fun _ => 0) (fun _ => 0)
    (fun _ _ _ => 1/4) (fun _ _ _ => 1/4)
    (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun ω (_t : Unit) (_k : Unit) => gramAdaptiveFit ω)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ => some ((),()))
    (1/4) 0 (by norm_num)
  · intro ω t k _
    cases ω <;> norm_num [gramAdaptiveFit, pairBoxGramBound, productGramBound,
      pairBoxGramA, pairBoxGramC, pairBoxGramD, pairFitEnergy, pairGramRadius,
      pairGramDelta, pairBoxExpansionBound, pairExpansionBound, pairBoxH,
      pairBoxLinearLo, pairBoxLinearHi, pairBoxD]
  · simp only [pairBoxGood, le_refl, and_self, implies_true, Set.ofPred_true,
      Set.compl_univ, measure_empty]

#print axioms productGram_abs_le
#print axioms pairBoxGram_local_bounds
#print axioms pairKernelContrast_abs_le_boxGram
#print axioms pairUniformBoxCertificate_gramSafeMin
#print axioms pairRecordProb_rms_le_gramSafeMin
#print axioms measure_pairAdaptiveBadReturn_le_sampling_gramSafeMin

end Qatlib.QuantumParameterGeneration
