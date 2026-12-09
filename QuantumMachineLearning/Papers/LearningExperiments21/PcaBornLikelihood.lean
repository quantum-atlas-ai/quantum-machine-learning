module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaHardStates
public import QuantumMachineLearning.Papers.LearningExperiments21.PcaMomentTransfer
public import Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Born likelihoods for the two hard PCA states

Equations (E6)–(E11) of arXiv:2112.00778v1. A positive POVM effect is
compressed to the two control blocks. Its branch trace gives the mixing
coefficient, and the trace-one compression gives the overlap factor.
This works directly with effects of any rank and with zero-probability edges.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.NoisyLearn26.MainResults (LayerTree tvDist)
open Qatlib.Papers.QMatching02.MainResults.OptimalityCriterion (trace_mul_nonneg)
open scoped ComplexOrder

noncomputable section
@[expose] public section

variable {d : ℕ}

/-- The diagonal control block of a POVM effect. -/
def pcaEffectBlock (b : Bool) (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  E.submatrix (fun i => (i, b)) (fun i => (i, b))

private theorem trace_mul_pca_blockDiagonal
    (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ)
    (A : Bool → Matrix (Fin d) (Fin d) ℂ) :
    trace (E * blockDiagonal A) = ∑ b, trace (pcaEffectBlock b E * A b) := by
  have hdiag (i : Fin d) (b : Bool) :
      (E * blockDiagonal A) (i, b) (i, b) = (pcaEffectBlock b E * A b) i i := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp [Matrix.blockDiagonal_apply, pcaEffectBlock, mul_ite]
  simp only [trace, diag_apply, Fintype.sum_prod_type, hdiag]
  exact Finset.sum_comm

private theorem pcaEffectBlock_trace_sum (b : Bool)
    (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) :
    E.trace.re = (pcaEffectBlock b E).trace.re + (pcaEffectBlock (!b) E).trace.re := by
  have h := trace_mul_pca_blockDiagonal E (fun _ => 1)
  change (E * blockDiagonal (1 : Bool → Matrix (Fin d) (Fin d) ℂ)).trace = _ at h
  rw [blockDiagonal_one, mul_one] at h
  simp only [mul_one, Fintype.sum_bool] at h
  cases b <;> simp_all only [Bool.not_false, Bool.not_true, Complex.add_re, add_comm]

private theorem pos_trace_re_nonneg {I : Type} [Fintype I] [DecidableEq I]
    {E : Matrix I I ℂ} (hE : E.PosSemidef) : 0 ≤ E.trace.re := by
  simpa only [mul_one] using trace_mul_nonneg hE Matrix.PosSemidef.one

private theorem pos_eq_zero_of_trace_re {I : Type} [Fintype I] {E : Matrix I I ℂ}
    (hE : E.PosSemidef) (hz : E.trace.re = 0) : E = 0 := by
  apply hE.trace_eq_zero_iff.mp
  refine Complex.ext hz ?_
  have h : star E.trace = E.trace := by rw [← trace_conjTranspose, hE.isHermitian.eq]
  have hi := congrArg Complex.im h
  change -E.trace.im = E.trace.im at hi
  simp only [Complex.zero_im]
  linarith

/-- The null hypothesis is maximally mixed on the same two-block space. -/
def pcaNullState (d : ℕ) : Matrix (Fin d × Bool) (Fin d × Bool) ℂ :=
  (((2 * (d : ℝ))⁻¹ : ℝ) : ℂ) • 1

theorem pcaNullState_pos (d : ℕ) : (pcaNullState d).PosSemidef :=
  Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity))

theorem pcaNullState_trace {d : ℕ} (hd : 0 < d) : (pcaNullState d).trace = 1 := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : (2 * (d : ℝ))⁻¹ * ((d : ℝ) * 2) = 1 := by field_simp [h]
  simpa only [pcaNullState, trace_smul, trace_one, smul_eq_mul, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_one] using congrArg Complex.ofReal he

/-- The fraction of the null-state outcome mass coming from the active block. -/
def pcaBlockWeight (b : Bool) (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) : ℝ :=
  (pcaEffectBlock b E).trace.re / E.trace.re

/-- The normalized effect on the active block, using the maximally mixed state
as the conditional state for a branch of zero weight. -/
def normalizedPcaEffect (b : Bool) (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  if (pcaEffectBlock b E).trace.re = 0 then (((d : ℝ)⁻¹ : ℝ) : ℂ) • 1
  else (((pcaEffectBlock b E).trace.re⁻¹ : ℝ) : ℂ) • pcaEffectBlock b E

/-- The scaled overlap of the conditional tail effect with the hidden state. -/
def pcaOutcomeOverlap (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ)
    (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) : ℝ :=
  (d : ℝ) * (trace (normalizedPcaEffect b E * P)).re

theorem pcaBlockWeight_unitInterval (b : Bool)
    (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) (hE : E.PosSemidef) :
    pcaBlockWeight b E ∈ Set.Icc (0 : ℝ) 1 := by
  have hb := pos_trace_re_nonneg (hE.submatrix (fun i : Fin d => (i, b)))
  have hother := pos_trace_re_nonneg (hE.submatrix (fun i : Fin d => (i, !b)))
  have ht := pcaEffectBlock_trace_sum b E
  have hlocal : 0 ≤ (pcaEffectBlock b E).trace.re := hb
  have hother' : 0 ≤ (pcaEffectBlock (!b) E).trace.re := hother
  refine ⟨div_nonneg hlocal (pos_trace_re_nonneg hE), ?_⟩
  by_cases h : E.trace.re = 0
  · simp [pcaBlockWeight, h]
  · rw [pcaBlockWeight, div_le_one (lt_of_le_of_ne (pos_trace_re_nonneg hE) (Ne.symm h))]
    linarith

/-- The conditional tail-register state is a density matrix in every branch. -/
theorem normalizedPcaEffect_density (hd : 0 < d) (b : Bool)
    (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) (hE : E.PosSemidef) :
    (normalizedPcaEffect b E).PosSemidef ∧ (normalizedPcaEffect b E).trace = 1 := by
  unfold normalizedPcaEffect
  by_cases hpos : (pcaEffectBlock b E).trace.re = 0
  · rw [ite_eq_left hpos]
    refine ⟨Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)), ?_⟩
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Complex.ofReal_one]
  rw [ite_eq_right hpos]
  have hb : (pcaEffectBlock b E).PosSemidef := hE.submatrix _
  have htrace : (pcaEffectBlock b E).trace = ((pcaEffectBlock b E).trace.re : ℂ) := by
    have hh : star (pcaEffectBlock b E).trace = (pcaEffectBlock b E).trace := by
      rw [← trace_conjTranspose, hb.isHermitian.eq]
    refine Complex.ext (Complex.ofReal_re _).symm ?_
    have him := congrArg Complex.im hh
    change -(pcaEffectBlock b E).trace.im = (pcaEffectBlock b E).trace.im at him
    simp only [Complex.ofReal_im]
    linarith
  refine ⟨hb.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (pos_trace_re_nonneg hb))), ?_⟩
  rw [trace_smul, htrace, smul_eq_mul, Complex.ofReal_re, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hpos, Complex.ofReal_one]

/-- The one-step factor in (E11) for an arbitrary positive POVM outcome. -/
theorem pca_outcome_likelihood {d : ℕ} (hd : 0 < d) (b : Bool) (P : Matrix (Fin d) (Fin d) ℂ)
    (E : Matrix (Fin d × Bool) (Fin d × Bool) ℂ) (hE : E.PosSemidef) :
    (trace (E * hardPcaState b P)).re =
      (trace (E * pcaNullState d)).re *
        (pcaBlockWeight b E * pcaOutcomeOverlap b P E + (1 - pcaBlockWeight b E)) := by
  let B := pcaEffectBlock b E
  let O := pcaEffectBlock (!b) E
  have ht : E.trace.re = B.trace.re + O.trace.re := pcaEffectBlock_trace_sum b E
  have hb : B.PosSemidef := hE.submatrix _
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hnull : (trace (E * pcaNullState d)).re = (2 * (d : ℝ))⁻¹ * E.trace.re := by
    simp [pcaNullState, trace_smul, smul_eq_mul, Complex.mul_re]
  have halt : (trace (E * hardPcaState b P)).re =
      (1 / 2 : ℝ) * ((trace (B * P)).re + (d : ℝ)⁻¹ * O.trace.re) := by
    unfold hardPcaState
    rw [trace_mul_pca_blockDiagonal]
    cases b <;>
      simp [hardPcaBlock, B, O, trace_smul,
        smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.add_re,
        Complex.mul_re] <;> ring
  by_cases he : E.trace.re = 0
  · simp [pos_eq_zero_of_trace_re hE he]
  rw [hnull, halt]
  by_cases hz : B.trace.re = 0
  · have hB := pos_eq_zero_of_trace_re hb hz
    have hw : pcaBlockWeight b E = 0 := by
      change B.trace.re / E.trace.re = 0
      rw [hz, zero_div]
    rw [hw, ht]
    simp [hB]
    ring
  · have hlocal : pcaOutcomeOverlap b P E = (d : ℝ) * (B.trace.re⁻¹ * (trace (B * P)).re) := by
      have hz' : (pcaEffectBlock b E).trace.re ≠ 0 := hz
      simp [pcaOutcomeOverlap, normalizedPcaEffect, B, hz', trace_smul, smul_eq_mul, Complex.mul_re]
    rw [hlocal]
    change (1 / 2 : ℝ) * ((trace (B * P)).re + (d : ℝ)⁻¹ * O.trace.re) =
      (2 * (d : ℝ))⁻¹ * E.trace.re *
        (B.trace.re / E.trace.re * ((d : ℝ) * (B.trace.re⁻¹ * (trace (B * P)).re)) +
          (1 - B.trace.re / E.trace.re))
    have htotal : B.trace.re + O.trace.re ≠ 0 := ht ▸ he
    rw [ht]
    field_simp [htotal, hd', hz]
    ring

/-- Adaptive, finite-outcome single-copy POVMs acting on the PCA blocks. -/
structure PcaMeasurementPolicy (d t : ℕ) (O : Type*) [Fintype O] where
  effect : (i : Fin t) → (Fin i.val → O) → O → Matrix (Fin d × Bool) (Fin d × Bool) ℂ
  pos : ∀ i history o, (effect i history o).PosSemidef
  complete : ∀ i history, (∑ o, effect i history o) = 1

/-- The finite learning tree of the actual Born outcomes. -/
def PcaMeasurementPolicy.learningTree {t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (ρ : Matrix (Fin d × Bool) (Fin d × Bool) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : LayerTree O t where
  kernel i history o := (trace (A.effect i history o * ρ)).re
  kernel_nonneg i history o := trace_mul_nonneg (A.pos i history o) hρ
  kernel_sum_one i history := by
    rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, A.complete, one_mul, htr,
      Complex.one_re]

/-- The actual probability law of complete adaptive transcripts. -/
def PcaMeasurementPolicy.transcript {t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (ρ : Matrix (Fin d × Bool) (Fin d × Bool) ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) : FinDist (Fin t → O) :=
  layerTreeLaw (A.learningTree ρ hρ htr)

/-- The effect used for the recorded outcome along a given transcript. -/
def PcaMeasurementPolicy.pathEffect {t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (x : Fin t → O) (i : Fin t) :
    Matrix (Fin d × Bool) (Fin d × Bool) ℂ :=
  A.effect i (LayerTree.pathPrefix x i) (x i)

/-- The null transcript law of the same measurement policy. -/
def PcaMeasurementPolicy.nullTranscript {t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) : FinDist (Fin t → O) :=
  A.transcript (pcaNullState d) (pcaNullState_pos d) (pcaNullState_trace hd)

/-- The alternative transcript law for the hidden active block. -/
def PcaMeasurementPolicy.alternativeTranscript {t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (b : Bool)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.PosSemidef) (htr : P.trace = 1) : FinDist (Fin t → O) :=
  A.transcript (hardPcaState b P) (hardPcaState_pos b P hP) (hardPcaState_trace b P hd htr)

/-- Equations (E7) and (E11) on any leaf of the actual adaptive tree. -/
theorem pca_transcript_likelihood {t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (b : Bool)
    (P : Matrix (Fin d) (Fin d) ℂ) (hP : P.PosSemidef) (htr : P.trace = 1) (x : Fin t → O) :
    (A.alternativeTranscript hd b P hP htr).prob x = (A.nullTranscript hd).prob x *
      pcaLeafRatio (fun i => pcaBlockWeight b (A.pathEffect x i))
        (fun _ i => pcaOutcomeOverlap b P (A.pathEffect x i)) () := by
  change (∏ i, (trace (A.pathEffect x i * hardPcaState b P)).re) =
    (∏ i, (trace (A.pathEffect x i * pcaNullState d)).re) *
      ∏ i, (pcaBlockWeight b (A.pathEffect x i) * pcaOutcomeOverlap b P (A.pathEffect x i) +
        (1 - pcaBlockWeight b (A.pathEffect x i)))
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => pca_outcome_likelihood hd b P (A.pathEffect x i) (A.pos ..)

/-- The variation bound for genuine adaptive transcripts follows from the
finite hidden state's mixed overlap moments, with the Born factor derived above. -/
theorem pca_transcript_tv_of_overlap_moments {t : ℕ} {O Z : Type*} [Fintype O] [Fintype Z]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (b : Bool) (prior : FinDist Z)
    (P : Z → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ z, (P z).PosSemidef) (htr : ∀ z, (P z).trace = 1)
    (c : ℝ) (hc : c ≤ 1)
    (hmom : ∀ (x : Fin t → O) (S : Finset (Fin t)),
        c ≤ prior.expect (fun z => ∏ i ∈ S, pcaOutcomeOverlap b (P z) (A.pathEffect x i))) :
    tvDist (A.nullTranscript hd).prob
      (pcaMixtureLaw prior (fun z => A.alternativeTranscript hd b (P z) (hP z) (htr z))).prob ≤ 1 - c := by
  apply pcaMixtureLaw_tv_of_moments prior (A.nullTranscript hd) _
    (fun x i => pcaBlockWeight b (A.pathEffect x i))
    (fun x z i => pcaOutcomeOverlap b (P z) (A.pathEffect x i)) c hc
  · exact fun x i => pcaBlockWeight_unitInterval b (A.pathEffect x i) (A.pos ..)
  · exact hmom
  · intro x z
    exact pca_transcript_likelihood A hd b (P z) (hP z) (htr z) x

/-- The scaled moment denominator in (E18), omitting its factor one. -/
def pcaHaarOverlapFloor (d j : ℕ) : ℝ :=
  ∏ i : Fin (j - 1), (1 + ((i.val + 1 : ℕ) : ℝ) / (d : ℝ))⁻¹

/-- The common lower likelihood ratio of (E20)–(E23). -/
def pcaHaarLeafFloor (d t : ℕ) : ℝ :=
  (1 + ((t - 1 : ℕ) : ℝ) / d)⁻¹ ^ (t - 1)

private theorem pcaHaarLeafFloor_le_overlap {d j t : ℕ} (hd : 0 < d) (hj : j ≤ t) :
    pcaHaarLeafFloor d t ≤ pcaHaarOverlapFloor d j := by
  let a : ℝ := 1 + ((t - 1 : ℕ) : ℝ) / d
  have hbase : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha : 0 < a := zero_lt_one.trans_le hbase
  have ha' : a⁻¹ ≤ 1 := (inv_le_one₀ ha).mpr hbase
  change a⁻¹ ^ (t - 1) ≤ _
  calc
    _ ≤ a⁻¹ ^ (j - 1) := pow_le_pow_of_le_one (inv_nonneg.mpr ha.le) ha' (Nat.sub_le_sub_right hj 1)
    _ = ∏ _ : Fin (j - 1), a⁻¹ := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => inv_nonneg.mpr ha.le)
      intro i _
      have hi : i.val + 1 ≤ t - 1 := i.isLt.trans_le (Nat.sub_le_sub_right hj 1)
      have hp : 0 < 1 + ((i.val + 1 : ℕ) : ℝ) / (d : ℝ) := by positivity
      have hi' : ((i.val + 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hi
      exact (inv_le_inv₀ ha hp).mpr
        (add_le_add (le_refl (1 : ℝ)) (div_le_div_of_nonneg_right hi' (by positivity : 0 ≤ (d : ℝ))))

/-- For a finite ensemble with the Haar overlap lower bound, E.1.d's
two-hypothesis transcript separation implies the square-root sample bound.
The raw moment guarantee remains an explicit hypothesis. -/
theorem pca_sample_bound_of_haar_moments {t : ℕ} {O Z : Type*} [Fintype O] [Fintype Z]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (prior : FinDist Z)
    (P : Z → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ z, (P z).PosSemidef) (htr : ∀ z, (P z).trace = 1)
    (hmom : ∀ (b : Bool) (x : Fin t → O) (S : Finset (Fin t)),
        pcaHaarOverlapFloor d S.card ≤
          prior.expect (fun z => ∏ i ∈ S, pcaOutcomeOverlap b (P z) (A.pathEffect x i)))
    (hsep : (3 : ℝ) / 5 ≤ tvDist
      (pcaMixtureLaw prior (fun z => A.alternativeTranscript hd false (P z) (hP z) (htr z))).prob
      (pcaMixtureLaw prior (fun z => A.alternativeTranscript hd true (P z) (hP z) (htr z))).prob) :
    (d : ℝ) * Real.log (10 / 7) ≤ (((t - 1 : ℕ) : ℝ)) ^ 2 := by
  let a : ℝ := 1 + ((t - 1 : ℕ) : ℝ) / d
  have ha' : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha : 0 < a := zero_lt_one.trans_le ha'
  let c := pcaHaarLeafFloor d t
  have hc : c ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr ha.le) ((inv_le_one₀ ha).mpr ha')
  let alt (b : Bool) := pcaMixtureLaw prior (fun z => A.alternativeTranscript hd b (P z) (hP z) (htr z))
  let nul := A.nullTranscript hd
  have hx (b : Bool) : tvDist nul.prob (alt b).prob ≤ 1 - c :=
    pca_transcript_tv_of_overlap_moments A hd b prior P hP htr c hc
      (fun x S => (pcaHaarLeafFloor_le_overlap hd (by simpa using Finset.card_le_univ S)).trans (hmom b x S))
  have htriangle : tvDist (alt false).prob (alt true).prob ≤
      tvDist nul.prob (alt false).prob + tvDist nul.prob (alt true).prob := by
    unfold tvDist
    rw [← add_div, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact Finset.sum_le_sum fun x _ => by
      have he : (alt false).prob x - (alt true).prob x =
          - (nul.prob x - (alt false).prob x) + (nul.prob x - (alt true).prob x) := by ring
      rw [he]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  have hlow : (3 : ℝ) / 5 ≤ tvDist (alt false).prob (alt true).prob := hsep
  have hsmall : c ≤ 7 / 10 := by linarith [hlow.trans (htriangle.trans (add_le_add (hx false) (hx true)))]
  change a⁻¹ ^ (t - 1) ≤ 7 / 10 at hsmall
  rw [inv_pow, ← show (10 / 7 : ℝ)⁻¹ = 7 / 10 by norm_num] at hsmall
  have hpower := (inv_le_inv₀ (pow_pos ha _) (by norm_num : 0 < (10 / 7 : ℝ))).mp hsmall
  have hlog := (Real.log_le_log_iff (by norm_num : 0 < (10 / 7 : ℝ)) (pow_pos ha _)).mpr hpower
  rw [Real.log_pow] at hlog
  have hlogA : Real.log a ≤ ((t - 1 : ℕ) : ℝ) / d := by
    have h := Real.log_le_sub_one_of_pos ha
    dsimp only [a] at h
    linarith
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h := hlog.trans (mul_le_mul_of_nonneg_left hlogA (by positivity : 0 ≤ ((t - 1 : ℕ) : ℝ)))
  rw [← mul_div_assoc, ← pow_two] at h
  exact (mul_comm _ _).le.trans ((le_div_iff₀ hd').mp h)

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
