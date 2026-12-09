module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaHaarCubature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!

# The PCA sample lower bound on actual pure-state hard inputs

A finite Haar moment representative supplies the hidden pure state in
both hard hypotheses. Uniform success on the original sphere inputs
gives the required separation of the two transcript mixtures.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.NoisyLearn26.MainResults (tvDist)

open scoped ComplexConjugate

noncomputable section
@[expose] public section

/-- The actual transcript law when the first register has hidden label
`b` and the non-flat block is supplied by the pure vector `z`. -/
def PcaMeasurementPolicy.sphereTranscript {d t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (b : Bool) (z : PcaUnitSphere d) :
    FinDist (Fin t → O) :=
  A.alternativeTranscript hd b (pcaSphereProjector z) (pcaSphereProjector_pos z)
    (pcaSphereProjector_trace z)

private theorem mixture_expect {X Z : Type*} [Fintype X] [Fintype Z]
    (prior : FinDist Z) (p : Z → FinDist X) (f : X → ℝ) :
    (pcaMixtureLaw prior p).expect f = prior.expect (fun z => (p z).expect f) := by
  simp only [pcaMixtureLaw, FinDist.expect, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun z _ => Finset.sum_congr rfl (fun x _ => by ring))

private theorem expect_le_const {X : Type*} [Fintype X] (p : FinDist X)
    (f : X → ℝ) (a : ℝ) (hf : ∀ x, f x ≤ a) : p.expect f ≤ a := by
  rw [FinDist.expect, ← one_mul a, ← p.sum_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (p.nonneg i)

private theorem const_le_expect {X : Type*} [Fintype X] (p : FinDist X)
    (f : X → ℝ) (a : ℝ) (hf : ∀ x, a ≤ f x) : a ≤ p.expect f := by
  rw [FinDist.expect, ← one_mul a, ← p.sum_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (p.nonneg i)

private theorem expect_sub_le_tv {X : Type*} [Fintype X] (p q : FinDist X)
    (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    q.expect f - p.expect f ≤ tvDist p.prob q.prob := by
  have hs : tvDist p.prob q.prob = tvDist q.prob p.prob := by
    simp only [tvDist, abs_sub_comm]
  rw [FinDist.expect, FinDist.expect, ← Finset.sum_sub_distrib, hs, tvDist_eq_positive_deficit]
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul]
  by_cases h : 0 ≤ q.prob x - p.prob x
  · rw [max_eq_right h]
    exact mul_le_of_le_one_right h (hf x).2
  · rw [max_eq_left (le_of_not_ge h)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hf x).1

/-- Any experiment with adaptive single-copy measurements that identifies
the active block with probability at least four fifths on every pure-state
hard input obeys (E29). The final randomized decision is specified by
its probability of returning `true` at each transcript. -/
theorem pca_haar_sample_bound {d t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (answer : (Fin t → O) → ℝ)
    (hanswer : ∀ x, answer x ∈ Set.Icc 0 1)
    (hfalse : ∀ z, (A.sphereTranscript hd false z).expect answer ≤ 1 / 5)
    (htrue : ∀ z, 4 / 5 ≤ (A.sphereTranscript hd true z).expect answer) :
    (d : ℝ) * Real.log (10 / 7) ≤ (((t - 1 : ℕ) : ℝ)) ^ 2 := by
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨Z, hZ, prior, node, hmom⟩ := pca_exists_haar_moment_prior d t
  let _ := hZ
  let P (z : Z) := pcaSphereProjector (node z)
  let p (b : Bool) := pcaMixtureLaw prior (fun z => A.sphereTranscript hd b (node z))
  have hleft : (p false).expect answer ≤ 1 / 5 := by
    dsimp only [p]
    rw [mixture_expect]
    exact expect_le_const prior _ _ (fun z => hfalse (node z))
  have hright : 4 / 5 ≤ (p true).expect answer := by
    dsimp only [p]
    rw [mixture_expect]
    exact const_le_expect prior _ _ (fun z => htrue (node z))
  have hsep : (3 : ℝ) / 5 ≤ tvDist (p false).prob (p true).prob := by
    have hdiff := expect_sub_le_tv (p false) (p true) answer hanswer
    linarith
  exact pca_sample_bound_of_projective_moment_match A hd prior P
    (fun z => pcaSphereProjector_pos (node z)) (fun z => pcaSphereProjector_trace (node z)) hmom hsep

private theorem sphere_projector_square {d : ℕ} (z : PcaUnitSphere d) :
    pcaSphereProjector z * pcaSphereProjector z = pcaSphereProjector z := by
  have h : (∑ i, star (z.val i) * z.val i) = 1 := by
    simpa only [pcaSphereProjector, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, mul_comm] using pcaSphereProjector_trace z
  ext i j
  simp only [pcaSphereProjector, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  calc
    _ = (z.val i * star (z.val j)) * ∑ k, star (z.val k) * z.val k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [h, mul_one]

/-- The normalized two-copy first-register Z prediction used in the
near-term PCA task, evaluated on the hard pure-state family. -/
def pcaSphereSquaredPrediction {d : ℕ} (b : Bool) (z : PcaUnitSphere d) : ℝ :=
  let ρ := hardPcaState b (pcaSphereProjector z)
  (Matrix.trace (pcaFirstZ d * (ρ * ρ))).re / (Matrix.trace (ρ * ρ)).re

private theorem expect_mono_of_pointwise {X : Type*} [Fintype X] (p : FinDist X)
    {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nonneg i)

private theorem expect_complement {X : Type*} [Fintype X] (p : FinDist X) (f : X → ℝ) :
    p.expect (fun x => 1 - f x) = 1 - p.expect f := by
  simp only [FinDist.expect, mul_sub, mul_one, Finset.sum_sub_distrib, p.sum_one]

/-- A uniformly accurate prediction of separated values on the hard states
reduces to identifying the occupied block by the sign of the estimate. -/
theorem pca_separated_prediction_haar_sample_bound {d t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 0 < d) (target : Bool → PcaUnitSphere d → ℝ)
    (hleft : ∀ z, (1 : ℝ) / 4 < target false z)
    (hright : ∀ z, target true z < -(1 : ℝ) / 4)
    (score : (Fin t → O) → ℝ)
    (hscore : ∀ b z, (4 : ℝ) / 5 ≤ (A.sphereTranscript hd b z).expect
      (fun x => if |score x - target b z| ≤ 1 / 4 then 1 else 0)) :
    (d : ℝ) * Real.log (10 / 7) ≤ (((t - 1 : ℕ) : ℝ)) ^ 2 := by
  let answer (x : Fin t → O) : ℝ := if score x < 0 then 1 else 0
  have hfalse (z : PcaUnitSphere d) : (A.sphereTranscript hd false z).expect answer ≤ 1 / 5 := by
    let good (x : Fin t → O) : ℝ := if |score x - target false z| ≤ 1 / 4 then 1 else 0
    have hp (x : Fin t → O) : answer x ≤ 1 - good x := by
      by_cases hx : |score x - target false z| ≤ 1 / 4
      · have hs : ¬ score x < 0 := by linarith [hleft z, (abs_le.mp hx).1]
        simp only [answer, good, ite_eq_right hs, ite_eq_left hx, sub_self, le_refl]
      · simp only [good, ite_eq_right hx, sub_zero, answer]
        split <;> norm_num
    have h := expect_mono_of_pointwise (A.sphereTranscript hd false z) hp
    rw [expect_complement] at h
    linarith [hscore false z]
  have htrue (z : PcaUnitSphere d) : 4 / 5 ≤ (A.sphereTranscript hd true z).expect answer := by
    let good (x : Fin t → O) : ℝ := if |score x - target true z| ≤ 1 / 4 then 1 else 0
    have hp (x : Fin t → O) : good x ≤ answer x := by
      by_cases hx : |score x - target true z| ≤ 1 / 4
      · have hs : score x < 0 := by linarith [hright z, (abs_le.mp hx).2]
        simp only [answer, good, ite_eq_left hx, ite_eq_left hs, le_refl]
      · simp only [good, ite_eq_right hx, answer]
        split <;> norm_num
    exact (hscore true z).trans (expect_mono_of_pointwise (A.sphereTranscript hd true z) hp)
  refine pca_haar_sample_bound A hd answer ?_ hfalse htrue
  intro x
  unfold answer
  split <;> norm_num [Set.mem_Icc]

/-- A classical estimate of the original near-term PCA prediction at
error at most one quarter and failure probability at most one fifth
on the hard inputs needs the sample budget of (E29). -/
theorem pca_squared_prediction_haar_sample_bound {d t : ℕ} {O : Type*} [Fintype O]
    (A : PcaMeasurementPolicy d t O) (hd : 2 ≤ d) (score : (Fin t → O) → ℝ)
    (hscore : ∀ b z, (4 : ℝ) / 5 ≤ (A.sphereTranscript (by omega) b z).expect
      (fun x => if |score x - pcaSphereSquaredPrediction b z| ≤ 1 / 4 then 1 else 0)) :
    (d : ℝ) * Real.log (10 / 7) ≤ (((t - 1 : ℕ) : ℝ)) ^ 2 := by
  have hpos : 0 < d := by omega
  let a : ℝ := ((d : ℝ) - 1) / ((d : ℝ) + 1)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : (1 : ℝ) / 4 < a := by
    apply (lt_div_iff₀ (by linarith : 0 < (d : ℝ) + 1)).2
    linarith
  have hval (b : Bool) (z : PcaUnitSphere d) :
      pcaSphereSquaredPrediction b z = (if b then -1 else 1) * a := by
    simpa only [pcaSphereSquaredPrediction, a, mul_div_assoc] using
      hardPcaState_squared_prediction b (pcaSphereProjector z) hpos
        (sphere_projector_square z) (pcaSphereProjector_trace z)
  refine pca_separated_prediction_haar_sample_bound A hpos pcaSphereSquaredPrediction ?_ ?_ score hscore
  · intro z
    simpa [hval] using ha
  · intro z
    rw [hval]
    change (-1 : ℝ) * a < -1 / 4
    linarith

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
