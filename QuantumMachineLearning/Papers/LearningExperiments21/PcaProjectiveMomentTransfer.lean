module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaBornLikelihood
public import QuantumMachineLearning.Papers.LearningExperiments21.PcaPermutationMoments
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!

# PCA sample lower bound from symmetric operator moments

A finite hidden-state ensemble with the specified projective tensor
moments suffices for the lower bound. The permutation inequality is
applied to the actual normalized effect of each measurement on the
adaptive transcript. The moment identity itself is an input.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open scoped ComplexOrder
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.NoisyLearn26.MainResults (tvDist)

noncomputable section
@[expose] public section

/-- Mixed projective tensor moments through order `t`, scaled by
the dimension once per copy as in (E18). -/
def PcaProjectiveMomentMatch {d : ℕ} {Z : Type*} [Fintype Z]
    (prior : FinDist Z) (P : Z → Matrix (Fin d) (Fin d) ℂ) (t : ℕ) : Prop :=
  ∀ j ≤ t,
    (∑ z, (prior.prob z : ℂ) • pcaTensorProduct (fun _ : Fin j => (d : ℂ) • P z)) =
      (pcaHaarOverlapFloor d j : ℂ) • ∑ σ : Equiv.Perm (Fin j), pcaPermutationOperator σ

private theorem pca_tensor_trace_mul {I : Type*} [Fintype I] {j : ℕ}
    (A B : Fin j → Matrix I I ℂ) :
    (pcaTensorProduct A * pcaTensorProduct B).trace = ∏ i, (A i * B i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pcaTensorProduct, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  have h (x : Fin j → I) :
      (∑ y : Fin j → I, ∏ i, A i (x i) (y i) * B i (y i) (x i)) =
        ∏ i, ∑ y : I, A i (x i) y * B i y (x i) :=
    (Fintype.prod_sum (fun i y => A i (x i) y * B i y (x i))).symm
  simp_rw [h]
  exact (Fintype.prod_sum (fun i x => ∑ y, A i x y * B i y x)).symm

private theorem real_trace_mul_of_hermitian {I : Type*} [Fintype I]
    {A B : Matrix I I ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = ((A * B).trace.re : ℂ) := by
  have h : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      Matrix.trace_mul_comm]
  refine Complex.ext rfl ?_
  have him := congrArg Complex.im h
  change -(A * B).trace.im = (A * B).trace.im at him
  change (A * B).trace.im = 0
  linarith

/-- Contract the tensor-moment identity against any product of
trace-one positive effects, including mixed effects. -/
theorem pca_overlap_lower_of_projective_moment {d j t : ℕ} {Z : Type*} [Fintype Z]
    (prior : FinDist Z) (P : Z → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ z, (P z).PosSemidef)
    (A : Fin j → Matrix (Fin d) (Fin d) ℂ) (hA : ∀ i, (A i).PosSemidef)
    (htr : ∀ i, (A i).trace = 1)
    (hmom : PcaProjectiveMomentMatch prior P t) (hj : j ≤ t) :
    pcaHaarOverlapFloor d j ≤
      prior.expect (fun z => ∏ i, (d : ℝ) * (A i * P z).trace.re) := by
  let B (z : Z) : Fin j → Matrix (Fin d) (Fin d) ℂ := fun _ => (d : ℂ) • P z
  let c := pcaHaarOverlapFloor d j
  have hcomplex : (∑ z, (prior.prob z : ℂ) * ∏ i, (A i * B z i).trace) =
      (c : ℂ) * pcaSymmetricTraceSum A := by
    simp_rw [← pca_tensor_trace_mul]
    calc
      _ = (pcaTensorProduct A * ∑ z, (prior.prob z : ℂ) • pcaTensorProduct (B z)).trace := by
        simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      _ = _ := by
        rw [show (∑ z, (prior.prob z : ℂ) • pcaTensorProduct (B z)) =
          (c : ℂ) • ∑ σ : Equiv.Perm (Fin j), pcaPermutationOperator σ from hmom j hj]
        simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum,
          Matrix.trace_sum, pca_symmetric_trace_sum_eq]
        congr 1
        exact Finset.sum_congr rfl (fun σ _ => Matrix.trace_mul_comm _ _)
  have hreal (z : Z) (i : Fin j) : (A i * B z i).trace =
      (((d : ℝ) * (A i * P z).trace.re : ℝ) : ℂ) := by
    rw [show B z i = (d : ℂ) • P z from rfl, Matrix.mul_smul, Matrix.trace_smul,
      real_trace_mul_of_hermitian (hA i).isHermitian (hP z).isHermitian,
      Complex.ofReal_mul, Complex.ofReal_natCast, smul_eq_mul, Complex.ofReal_re]
  simp_rw [hreal, ← Complex.ofReal_prod, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at hcomplex
  have he := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at he
  have hc : 0 ≤ c := by
    unfold c pcaHaarOverlapFloor
    exact Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity)
  change c ≤ _
  rw [FinDist.expect, he]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pca_symmetric_trace_sum_density_lower A hA htr) hc

/-- The classical PCA sample lower bound for a finite ensemble matching
the symmetric operator moments through the experiment's copy budget. -/
theorem pca_sample_bound_of_projective_moment_match {d t : ℕ} {O Z : Type*}
    [Fintype O] [Fintype Z] (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (prior : FinDist Z)
    (P : Z → Matrix (Fin d) (Fin d) ℂ) (hP : ∀ z, (P z).PosSemidef) (htr : ∀ z, (P z).trace = 1)
    (hmom : PcaProjectiveMomentMatch prior P t)
    (hsep : (3 : ℝ) / 5 ≤ tvDist
      (pcaMixtureLaw prior (fun z => A.alternativeTranscript hd false (P z) (hP z) (htr z))).prob
      (pcaMixtureLaw prior (fun z => A.alternativeTranscript hd true (P z) (hP z) (htr z))).prob) :
    (d : ℝ) * Real.log (10 / 7) ≤ (((t - 1 : ℕ) : ℝ)) ^ 2 := by
  refine pca_sample_bound_of_haar_moments A hd prior P hP htr ?_ hsep
  intro b x S
  let e : Fin S.card ≃ S := ((Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))).symm
  let E (i : Fin S.card) := normalizedPcaEffect b (A.pathEffect x (e i).val)
  have hE (i : Fin S.card) := normalizedPcaEffect_density hd b (A.pathEffect x (e i).val) (A.pos ..)
  have h := pca_overlap_lower_of_projective_moment prior P hP E (fun i => (hE i).1)
    (fun i => (hE i).2) hmom (by simpa using Finset.card_le_univ S)
  have hprod (z : Z) :
      (∏ i : Fin S.card, (d : ℝ) * (E i * P z).trace.re) =
        ∏ i ∈ S, pcaOutcomeOverlap b (P z) (A.pathEffect x i) := by
    rw [← Finset.prod_coe_sort S]
    exact Equiv.prod_comp e (fun i => pcaOutcomeOverlap b (P z) (A.pathEffect x i.val))
  simpa only [hprod] using h

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
