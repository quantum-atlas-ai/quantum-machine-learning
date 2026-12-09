module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurableAdaptiveTranscript
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Init
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!

# Prefix projections for measurable adaptive transcripts

This file constructs the chronological projection from a finite-depth
transcript to any of its prefixes. The projection is measurable, and it maps
the process law at the larger depth exactly to the process law at the prefix
depth. It also identifies the cumulative likelihood product on the terminal
transcript with the product of the joint step likelihoods read through the
actual prefix projections.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section
@[expose] public section

/-- Project a transcript of depth `T` to its chronological prefix of depth
`t`, for any `t ≤ T`. -/
@[nolint unusedArguments]
public def Transcript.prefix {Ω : Type} [MeasurableSpace Ω] (t T : ℕ)
    (h : t ≤ T) : Transcript Ω T → Transcript Ω t :=
  Nat.leRec (motive := fun T _ => Transcript Ω T → Transcript Ω t)
    id
    (fun {_} _ projection p => projection p.1)
    h

/-- At equal depths, the prefix projection is the identity. -/
public theorem transcript_prefix_self {Ω : Type} [MeasurableSpace Ω] (t : ℕ)
    (p : Transcript Ω t) :
    Transcript.prefix t t (Nat.le_refl t) p = p := by
  simp only [Transcript.prefix, Nat.leRec_self, id_eq]

/-- Projecting from one deeper transcript is projection after dropping the
new outcome with `Prod.fst`. -/
public theorem transcript_prefix_succ_fst {Ω : Type} [MeasurableSpace Ω]
    {t T : ℕ} (h : t ≤ T) (p : Transcript Ω (T + 1)) :
    Transcript.prefix t (T + 1) (Nat.le_succ_of_le h) p =
      Transcript.prefix t T h p.1 := by
  simp only [Transcript.prefix, Nat.leRec_succ _ _ h]

/-- Every chronological prefix projection is measurable. -/
public theorem transcript_prefix_measurable {Ω : Type} [MeasurableSpace Ω]
    (t T : ℕ) (h : t ≤ T) :
    Measurable (Transcript.prefix (Ω := Ω) t T h) := by
  induction h using Nat.leRec with
  | refl =>
      rw [Transcript.prefix, Nat.leRec_self]
      exact measurable_id
  | @le_succ_of_le k h ih =>
      have hprefix : Transcript.prefix (Ω := Ω) t (k + 1) (Nat.le_succ_of_le h) =
          Transcript.prefix t k h ∘ Prod.fst :=
        funext (transcript_prefix_succ_fst h)
      rw [hprefix]
      exact ih.comp measurable_fst

/-- The law of a finite adaptive transcript projects exactly to the law of
any chronological prefix. -/
public theorem adaptiveProcess_law_prefix {Ω : Type} [MeasurableSpace Ω]
    (P : AdaptiveProcess Ω) (t T : ℕ) (h : t ≤ T) :
    Measure.map (Transcript.prefix t T h) (P.law T) = P.law t := by
  induction h using Nat.leRec with
  | refl =>
      rw [Transcript.prefix, Nat.leRec_self, Measure.map_id]
  | @le_succ_of_le k h ih =>
      let _ : IsProbabilityMeasure (P.law k) :=
        adaptiveProcess_law_isProbabilityMeasure P k
      have hprefix : Measurable (Transcript.prefix (Ω := Ω) t k h) :=
        transcript_prefix_measurable t k h
      have hfirst : Measure.map Prod.fst (P.law (k + 1)) = P.law k := by
        exact Measure.fst_compProd (P.law k) (P.kernel k)
      have hfunction : Transcript.prefix (Ω := Ω) t (k + 1) (Nat.le_succ_of_le h) =
          Transcript.prefix t k h ∘ Prod.fst :=
        funext (transcript_prefix_succ_fst h)
      calc
        Measure.map (Transcript.prefix t (k + 1) (Nat.le_succ_of_le h))
            (P.law (k + 1))
            = Measure.map (Transcript.prefix t k h)
                (Measure.map Prod.fst (P.law (k + 1))) := by
              rw [hfunction]
              change Measure.map (Transcript.prefix t k h ∘ Prod.fst)
                  (P.law k ⊗ₘ P.kernel k) =
                Measure.map (Transcript.prefix t k h)
                  (Measure.map Prod.fst (P.law k ⊗ₘ P.kernel k))
              exact (Measure.map_map hprefix measurable_fst).symm
        _ = Measure.map (Transcript.prefix t k h) (P.law k) := by
              rw [hfirst]
        _ = P.law t := ih

/-- The joint one-step likelihood used by the recursive transcript product. -/
public def AdaptiveProcess.stepLikelihood {Ω : Type} [MeasurableSpace Ω]
    (alternative reference : AdaptiveProcess Ω) (t : ℕ)
    (p : Transcript Ω (t + 1)) : ℝ≥0∞ :=
  (reference.law t ⊗ₘ alternative.kernel t).rnDeriv
    (reference.law t ⊗ₘ reference.kernel t) p

/-- The one-step likelihood at a specified step, read from the corresponding
prefix projection of the terminal transcript. -/
public def AdaptiveProcess.terminalLikelihoodStep {Ω : Type} [MeasurableSpace Ω]
    (alternative reference : AdaptiveProcess Ω) {T : ℕ} (i : Fin T)
    (p : Transcript Ω T) : ℝ≥0∞ :=
  alternative.stepLikelihood reference i
    (Transcript.prefix ((i : ℕ) + 1) T (by omega) p)

/-- The recursive likelihood product on a terminal transcript is the product
of the joint step likelihoods indexed by the actual prefix projections. -/
public theorem adaptiveProcess_likelihoodProduct_eq_terminal_prod
    {Ω : Type} [MeasurableSpace Ω] (alternative reference : AdaptiveProcess Ω) :
    ∀ T, alternative.likelihoodProduct reference T =
      fun p => ∏ i : Fin T, alternative.terminalLikelihoodStep reference i p
  | 0 => by
      funext p
      simp only [AdaptiveProcess.likelihoodProduct, Finset.univ_eq_empty,
        Finset.prod_empty]
  | T + 1 => by
      funext p
      have hstep (i : Fin T) :
          alternative.terminalLikelihoodStep reference (Fin.castSucc i) p =
            alternative.terminalLikelihoodStep reference i p.1 := by
        dsimp only [AdaptiveProcess.terminalLikelihoodStep]
        exact congrArg (alternative.stepLikelihood reference i.val)
          (transcript_prefix_succ_fst (Nat.succ_le_of_lt i.isLt) p)
      have htail :
          ∏ i : Fin T,
              alternative.terminalLikelihoodStep reference (Fin.castSucc i) p =
            alternative.likelihoodProduct reference T p.1 := by
        calc
          _ = ∏ i : Fin T, alternative.terminalLikelihoodStep reference i p.1 :=
            Finset.prod_congr rfl fun i _ => hstep i
          _ = _ := (congrFun
            (adaptiveProcess_likelihoodProduct_eq_terminal_prod alternative reference T)
            (p : Transcript Ω T × Ω).1).symm
      have hlastStep :
          alternative.terminalLikelihoodStep reference (Fin.last T) p =
            alternative.stepLikelihood reference T p := by
        simp only [AdaptiveProcess.terminalLikelihoodStep, Fin.val_last, transcript_prefix_self]
      rw [Fin.prod_univ_castSucc, hlastStep, htail]
      rfl

end
end
end QuantumMachineLearning.Papers.InformationBounds21
