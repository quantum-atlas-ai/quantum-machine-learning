module

public import Qatlib.Concepts.ShadowModels.ShadowChannel.FiniteEnsembleMeasurement
public import Qatlib.Papers.ClassShadows20.ShadowChannel.CliffordQuadraticVariance
public import Qatlib.Foundations.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.ChannelTheory.Naimark.ChannelStructureMeasurement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Ring

/-!
# Interferometric shadows for many overlaps

Lemma F.16 of arXiv:2604.07639v2 encodes the real overlap of a query vector
with the prepared state as the expectation of a difference of orthogonal
rank-one projectors. A single family of Born records estimates the entire
list of overlaps. The ensemble hypotheses are the second and third moment
identities used by the Clifford shadow estimator.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply inner_self_eq_one)
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.ShadowModels.ShadowChannel.HuangKuengPreskill2020
open Qatlib.Papers.ClassShadows20.ShadowChannel
open scoped Classical BigOperators

noncomputable section
@[expose] public section

/-- The real amplitude of either branch of the balanced control. -/
def interferometricScale : ℂ := ↑((Real.sqrt 2)⁻¹)

private theorem interferometricScale_mul : interferometricScale * interferometricScale = (2 : ℂ)⁻¹ := by
  unfold interferometricScale
  rw [← Complex.ofReal_mul, ← _root_.mul_inv_rev, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- The two branches of a single control qubit, with a common factor `1 / √2`. -/
def interferometricKet {d : ℕ} (a b : QState (Fin d)) : QState (Fin (d + d)) :=
  fun i => interferometricScale * Sum.elim a b (finSumFinEquiv.symm i)

/-- One controlled call to a state-preparation unitary, with the zero branch
left unchanged. The register is the sum of two copies of the base register. -/
def interferometricControlled {d : ℕ} (V : Operator d) : Operator (d + d) :=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv (Matrix.fromBlocks 1 0 0 V)

/-- The controlled call is unitary whenever the supplied preparation is unitary. -/
theorem interferometric_controlled_unitary {d : ℕ} {V : Operator d}
    (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    interferometricControlled V ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ := by
  let A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := Matrix.fromBlocks 1 0 0 V
  have hV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hA : Aᴴ * A = 1 := by
    simp [A, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hV']
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, interferometricControlled]
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv A)ᴴ *
    Matrix.reindex finSumFinEquiv finSumFinEquiv A = 1
  rw [Matrix.conjTranspose_reindex]
  change Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv Aᴴ *
    Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv A = 1
  rw [← map_mul, hA, map_one]

/-- Acting on a balanced control and a common reference prepares exactly the
interferometric state with one controlled state-preparation call. -/
theorem interferometric_controlled_prepare {d : ℕ} (V : Operator d) (ref : QState (Fin d)) :
    interferometricControlled V *ᵥ interferometricKet ref ref = interferometricKet ref (V *ᵥ ref) := by
  let e : Fin d ⊕ Fin d ≃ Fin (d + d) := finSumFinEquiv
  let A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ := Matrix.fromBlocks 1 0 0 V
  change A.submatrix e.symm e.symm *ᵥ interferometricKet ref ref = _
  rw [Matrix.submatrix_mulVec_equiv, show A = Matrix.fromBlocks 1 0 0 V from rfl, Matrix.fromBlocks_mulVec,
    Equiv.symm_symm]
  have hL : (interferometricKet ref ref ∘ e) ∘ Sum.inl = interferometricScale • ref := by
    funext i
    change interferometricScale * Sum.elim ref ref (e.symm (e (Sum.inl i))) = interferometricScale * ref i
    rw [e.symm_apply_apply, Sum.elim_inl]
  have hR : (interferometricKet ref ref ∘ e) ∘ Sum.inr = interferometricScale • ref := by
    funext i
    change interferometricScale * Sum.elim ref ref (e.symm (e (Sum.inr i))) = interferometricScale * ref i
    rw [e.symm_apply_apply, Sum.elim_inr]
  rw [hL, hR]
  funext j
  simp only [Function.comp_apply, interferometricKet]
  change _ = interferometricScale * Sum.elim ref (V *ᵥ ref) (e.symm j)
  cases e.symm j <;> simp [Matrix.mulVec_smul]

/-- The inner product of two branch states is the mean of the branch overlaps. -/
theorem interferometric_inner {d : ℕ} (a b c e : QState (Fin d)) :
    Inner (interferometricKet a b) (interferometricKet c e) = (Inner a c + Inner b e) / 2 := by
  simp only [inner_apply]
  rw [← Equiv.sum_comp (finSumFinEquiv : Fin d ⊕ Fin d ≃ Fin (d + d)), Fintype.sum_sum_type]
  simp only [interferometricKet, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, map_mul]
  have hstar : (starRingEnd ℂ) interferometricScale = interferometricScale := by
    simp [interferometricScale, Complex.conj_ofReal]
  rw [hstar]
  simp_rw [show ∀ x y : ℂ, (interferometricScale * x) * (interferometricScale * y) =
    (2 : ℂ)⁻¹ * (x * y) from fun x y => by
      rw [show (interferometricScale * x) * (interferometricScale * y) =
          interferometricScale * interferometricScale * (x * y) by ring,
        interferometricScale_mul]]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- Two normalized branches give a normalized interferometric state. -/
theorem interferometric_normalized {d : ℕ} {a b : QState (Fin d)}
    (ha : Normalized a) (hb : Normalized b) : Normalized (interferometricKet a b) := by
  rw [normalized_iff_inner_self, interferometric_inner, inner_self_eq_one ha, inner_self_eq_one hb]
  norm_num

private theorem inner_neg_branch_left {d : ℕ} (x w : QState (Fin d)) :
    Inner (-x) w = -Inner x w := by
  simp [inner_apply]

private theorem trace_pair_projectors {I : Type} [Fintype I] (u v : QState I) :
    Matrix.trace (outerProduct u * outerProduct v) = (Complex.normSq (Inner u v) : ℂ) := by
  change Matrix.trace (vecMulVec u (star u) * vecMulVec v (star v)) = _
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul]
  change Inner u v * (u ⬝ᵥ star v) = _
  have h : u ⬝ᵥ star v = (starRingEnd ℂ) (Inner u v) := by
    simp [inner_apply, dotProduct, mul_comm]
  rw [h, Complex.mul_conj]

private theorem square_projector {I : Type} [Fintype I] {x : QState I} (h : Normalized x) :
    outerProduct x * outerProduct x = outerProduct x := by
  change vecMulVec x (star x) * vecMulVec x (star x) = vecMulVec x (star x)
  rw [vecMulVec_mul_vecMulVec]
  change vecMulVec x ((Inner x x) • star x) = _
  rw [inner_self_eq_one h, one_smul]

/-- The readout in (722) is the projector onto the positive branch combination
minus the projector onto the negative combination. -/
def interferometricObservable {d : ℕ} (ref x : QState (Fin d)) : Operator (d + d) :=
  outerProduct (interferometricKet ref x) - outerProduct (interferometricKet ref (-x))

/-- A reference branch and a prepared branch define the state measured by the
finite-ensemble shadow instrument. -/
def interferometricDensity {d : ℕ} (ref w : QState (Fin d)) : Operator (d + d) :=
  outerProduct (interferometricKet ref w)

/-- The interferometric input is a density operator for normalized branches. -/
theorem interferometric_density {d : ℕ} {ref w : QState (Fin d)}
    (href : Normalized ref) (hw : Normalized w) : IsDensityOperator (interferometricDensity ref w) :=
  isDensityOperator_outerProduct (interferometric_normalized href hw)

/-- The two projectors are orthogonal and each has trace one, so the observable
is Hermitian and traceless and its squared Hilbert–Schmidt norm is two. -/
theorem interferometric_observable_moments {d : ℕ} {ref x : QState (Fin d)}
    (href : Normalized ref) (hx : Normalized x) :
    (interferometricObservable ref x).IsHermitian ∧
      Matrix.trace (interferometricObservable ref x) = 0 ∧
      Matrix.trace (interferometricObservable ref x * interferometricObservable ref x) = 2 := by
  have hnx : Normalized (-x) := by
    simpa only [Normalized, Pi.neg_apply, norm_neg] using hx
  let u := interferometricKet ref x
  let v := interferometricKet ref (-x)
  have hu : Normalized u := interferometric_normalized href hx
  have hv : Normalized v := interferometric_normalized href hnx
  have huv : Inner v u = 0 := by
    change Inner (interferometricKet ref (-x)) (interferometricKet ref x) = 0
    rw [interferometric_inner, inner_neg_branch_left, inner_self_eq_one href, inner_self_eq_one hx]
    norm_num
  have hvu : Inner u v = 0 := by
    change Inner (interferometricKet ref x) (interferometricKet ref (-x)) = 0
    rw [interferometric_inner, inner_self_eq_one href]
    rw [show Inner x (-x) = -Inner x x by simp [inner_apply, Finset.sum_neg_distrib]]
    rw [inner_self_eq_one hx]
    norm_num
  have htU := (outerProduct_density hu).2
  have htV := (outerProduct_density hv).2
  change (outerProduct u - outerProduct v).IsHermitian ∧
    Matrix.trace (outerProduct u - outerProduct v) = 0 ∧
    Matrix.trace ((outerProduct u - outerProduct v) * (outerProduct u - outerProduct v)) = 2
  refine ⟨(outerProduct_isHermitian u).sub (outerProduct_isHermitian v), ?_, ?_⟩
  · rw [trace_sub, htU, htV, sub_self]
  · simp only [sub_mul, mul_sub, trace_sub, square_projector hu, square_projector hv,
      trace_pair_projectors u v, trace_pair_projectors v u, htU, htV, huv, hvu, Complex.normSq_zero,
      Complex.ofReal_zero]
    norm_num

/-- Equation (723) of Lemma F.16, including the real part and its normalization. -/
theorem interferometric_trace_eq_overlap {d : ℕ} {ref x w : QState (Fin d)}
    (href : Normalized ref) :
    (Matrix.trace (interferometricObservable ref x * interferometricDensity ref w)).re =
      (Inner x w).re := by
  rw [interferometricObservable, interferometricDensity, sub_mul, trace_sub,
    trace_pair_projectors, trace_pair_projectors, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
    interferometric_inner, interferometric_inner, inner_self_eq_one href, inner_neg_branch_left]
  norm_num [Complex.normSq_div, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im]
  ring

@[nolint unusedArguments]
private theorem ensemble_expect_eq_clifford_sum {D : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (p : FinDist I) (U : I → Operator D) (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (f : I × Fin D → ℝ) :
    (ensembleRecordLaw p U hU ρ hρ).expect f =
      ∑ b : Fin D, ∑ i : I, p.prob i * cliffordBornWeight ρ (U i) b * f (i, b) := by
  have h (i : I) (b : Fin D) : (ensembleRecordLaw p U hU ρ hρ).prob (i, b) =
      p.prob i * cliffordBornWeight ρ (U i) b := by
    rw [(finite_ensemble_actual_kraus_born I D p U hU).2 ρ hρ (i, b),
      ensembleProjector, ← basisProjector_eq_projector, cliffordBornWeight]
    rw [basis_born_trace_cycle, trace_mul_comm ρ]
  simp only [FinDist.expect, Fintype.sum_prod_type, h]
  rw [Finset.sum_comm]

/-- The Clifford shadow score for one test vector and one shared measurement record. -/
def interferometricShadowScore {d : ℕ} {I : Type} (U : I → Operator (d + d))
    (ref x : QState (Fin d)) (record : I × Fin (d + d)) : ℝ :=
  cliffordShadowScore (interferometricObservable ref x) (U record.1) record.2

/-- Evaluating a shadow score uses the two overlaps of the test branches with
the basis state pulled back by the measured unitary. -/
theorem interferometric_score_eq_two_overlaps {d : ℕ} {I : Type} (U : I → Operator (d + d))
    {ref x : QState (Fin d)} (href : Normalized ref) (hx : Normalized x)
    (record : I × Fin (d + d)) :
    let v := (U record.1)ᴴ *ᵥ Qatlib.Foundations.PureStateMath.Ket record.2
    interferometricShadowScore U ref x record =
      ((d + d : ℕ) + 1 : ℝ) * (Complex.normSq (Inner (interferometricKet ref x) v) -
        Complex.normSq (Inner (interferometricKet ref (-x)) v)) := by
  let v := (U record.1)ᴴ *ᵥ Qatlib.Foundations.PureStateMath.Ket record.2
  have hP : basisProjector record.2 = outerProduct (Qatlib.Foundations.PureStateMath.Ket record.2) := by
    ext i j
    by_cases hi : i = record.2 <;> by_cases hj : j = record.2 <;>
      simp [basisProjector, outerProduct_apply, Qatlib.Foundations.PureStateMath.Ket, hi, hj]
  have hQ : outerProduct v = (U record.1)ᴴ * basisProjector record.2 * U record.1 := by
    rw [show v = (U record.1)ᴴ *ᵥ Qatlib.Foundations.PureStateMath.Ket record.2 from rfl,
      Qatlib.Concepts.ChannelTheory.Naimark.outerProduct_mulVec, hP, Matrix.conjTranspose_conjTranspose]
  have htr := (interferometric_observable_moments href hx).2.1
  dsimp only
  rw [interferometricShadowScore, cliffordShadowScore, htr, Complex.zero_re, sub_zero, ← hQ,
    interferometricObservable, sub_mul, trace_sub, Complex.sub_re,
    trace_pair_projectors, trace_pair_projectors, Complex.ofReal_re, Complex.ofReal_re]

/-- Under the ensemble moment identities, the actual record score is unbiased
for the real overlap and has variance at most six. -/
theorem interferometric_shadow_moments {d : ℕ} (hd : 0 < d)
    {I : Type} [Fintype I] [DecidableEq I] (p : FinDist I) (U : I → Operator (d + d))
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ)
    (h2 : CliffordMomentHypothesisV2 (d + d) I p U) (h3 : CliffordThirdMoment (d + d) I p U)
    {ref w x : QState (Fin d)} (href : Normalized ref) (hw : Normalized w) (hx : Normalized x) :
    let q := ensembleRecordLaw p U hU (interferometricDensity ref w) (interferometric_density href hw)
    q.expect (interferometricShadowScore U ref x) = (Inner x w).re ∧
      q.variance (interferometricShadowScore U ref x) ≤ 6 := by
  let ρ := interferometricDensity ref w
  let hρ := interferometric_density href hw
  let A := interferometricObservable ref x
  let f := interferometricShadowScore U ref x
  let q := ensembleRecordLaw p U hU ρ hρ
  have hdim : 2 ≤ d + d := by omega
  have hκU : ∀ i, 0 < p.prob i → U i ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ := fun i _ => hU i
  have hmean : q.expect f = (Matrix.trace (A * ρ)).re := by
    rw [ensemble_expect_eq_clifford_sum]
    exact cliffordShadowScore_expect_eq hdim p U hκU h2 ρ hρ A
  have hvar : q.variance f = cliffordShadowVariance p U ρ A := by
    rw [FinDist.variance_eq_expect_sq_sub, hmean, ensemble_expect_eq_clifford_sum]
    rfl
  obtain ⟨hAh, hAt, hAn⟩ := interferometric_observable_moments href hx
  change q.expect f = (Inner x w).re ∧ q.variance f ≤ 6
  refine ⟨hmean.trans (interferometric_trace_eq_overlap href), ?_⟩
  rw [hvar]
  have hb := cliffordShadowVariance_le_three_trace_sq_of_traceless hdim p U hκU h2 h3 ρ hρ A hAh hAt
  change Matrix.trace (A * A) = 2 at hAn
  rw [hAn] at hb
  norm_num at hb ⊢
  exact hb

/-- The mass of shared records for which at least one overlap estimate fails. -/
@[nolint unusedArguments]
def interferometricShadowFailure {d L K M : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (q : FinDist (I × Fin (d + d))) (U : I → Operator (d + d))
    (ref w : QState (Fin d)) (x : Fin M → QState (Fin d)) (ε : ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Fin L → I × Fin (d + d) =>
    ∃ j, ε < |q.medianOfMeans (interferometricShadowScore U ref (x j)) ω - (Inner (x j) w).re|),
    ∏ k, q.probOf (ω k)

/-- The same array of Born records estimates every real overlap in a finite
list, with a dimension-independent block size. -/
theorem interferometric_shadow_joint_tail {d L K M : ℕ} (hd : 0 < d)
    {I : Type} [Fintype I] [DecidableEq I] (p : FinDist I) (U : I → Operator (d + d))
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ)
    (h2 : CliffordMomentHypothesisV2 (d + d) I p U) (h3 : CliffordThirdMoment (d + d) I p U)
    {ref w : QState (Fin d)} (href : Normalized ref) (hw : Normalized w)
    (x : Fin M → QState (Fin d)) (hx : ∀ i, Normalized (x i))
    (ε : ℝ) (hε : 0 < ε) (hL : 0 < L) (hK : 0 < K) (hbudget : 24 ≤ (L : ℝ) * ε ^ 2) :
    let q := ensembleRecordLaw p U hU (interferometricDensity ref w) (interferometric_density href hw)
    interferometricShadowFailure (L := L) (K := K) q U ref w x ε ≤ (M : ℝ) * 3 ^ (K / 2) / 2 ^ K := by
  let q := ensembleRecordLaw p U hU (interferometricDensity ref w) (interferometric_density href hw)
  let r : FinDist (Fin L → I × Fin (d + d)) :=
    ⟨q.probOf, fun ω => Finset.prod_nonneg fun i _ => q.nonneg (ω i), q.sum_probOf L⟩
  let bad (j : Fin M) (ω : Fin K → Fin L → I × Fin (d + d)) : Prop :=
    ε < |q.medianOfMeans (interferometricShadowScore U ref (x j)) ω - (Inner (x j) w).re|
  have ht (j : Fin M) : r.probEvent (bad j) ≤ 3 ^ (K / 2) / 2 ^ K := by
    obtain ⟨hmean, hvar⟩ := interferometric_shadow_moments hd p U hU h2 h3 href hw (hx j)
    change q.expect (interferometricShadowScore U ref (x j)) = (Inner (x j) w).re at hmean
    change q.variance (interferometricShadowScore U ref (x j)) ≤ 6 at hvar
    have hb : 4 * q.variance (interferometricShadowScore U ref (x j)) ≤ (L : ℝ) * ε ^ 2 := by
      linarith
    have htail := q.median_of_means_concentration (M := K) (interferometricShadowScore U ref (x j))
      hL hK ε hε hb
    rw [hmean] at htail
    exact htail
  change r.probEvent (fun ω => ∃ j, bad j ω) ≤ _
  calc
    _ ≤ ∑ j, r.probEvent (bad j) := FinDist.union_bound r bad
    _ ≤ ∑ _j : Fin M, 3 ^ (K / 2) / 2 ^ K := Finset.sum_le_sum fun j _ => ht j
    _ = _ := by simp; ring

/-- The number of shots in one mean, with the constant from the variance-six bound. -/
def interferometricShadowBatchSize (ε : ℝ) : ℕ := ⌈24 / ε ^ 2⌉₊

/-- An even number of means suffices for logarithmic confidence amplification. -/
def interferometricShadowBatchCount (M : ℕ) (δ : ℝ) : ℕ :=
  2 * (⌈4 * Real.log ((M : ℝ) / δ)⌉₊ + 1)

private theorem interferometric_batch_tail {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : 0 < δ) :
    let K := interferometricShadowBatchCount M δ
    (M : ℝ) * 3 ^ (K / 2) / 2 ^ K ≤ δ := by
  let m := ⌈4 * Real.log ((M : ℝ) / δ)⌉₊ + 1
  have hm : 4 * Real.log ((M : ℝ) / δ) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      unfold m
      exact_mod_cast Nat.le_succ ⌈4 * Real.log ((M : ℝ) / δ)⌉₊)
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hbase : (3 : ℝ) / 4 ≤ Real.exp (-(1 : ℝ) / 4) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 4)]
  change (M : ℝ) * 3 ^ (2 * m / 2) / 2 ^ (2 * m) ≤ δ
  rw [show 2 * m / 2 = m by omega, pow_mul]
  norm_num
  calc
    _ = (M : ℝ) * ((3 : ℝ) / 4) ^ m := by rw [div_pow, mul_div_assoc]
    _ ≤ (M : ℝ) * (Real.exp (-(1 : ℝ) / 4)) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hbase _) hMr.le
    _ = (M : ℝ) * Real.exp (-(m : ℝ) / 4) := by
      rw [← Real.exp_nat_mul]
      congr 2
      ring
    _ ≤ (M : ℝ) * Real.exp (-Real.log ((M : ℝ) / δ)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hMr.le
      linarith
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log (div_pos hMr hδ)]
      field_simp

/-- A finite-list form of Lemma F.16. One shared array of independent Born
records gives all overlap estimates simultaneously with failure at most
`δ`. The total number of shots is the batch count times the batch size. -/
theorem interferometric_shadow_confidence {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    {I : Type} [Fintype I] [DecidableEq I] (p : FinDist I) (U : I → Operator (d + d))
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ)
    (h2 : CliffordMomentHypothesisV2 (d + d) I p U) (h3 : CliffordThirdMoment (d + d) I p U)
    {ref w : QState (Fin d)} (href : Normalized ref) (hw : Normalized w)
    (x : Fin M → QState (Fin d)) (hx : ∀ i, Normalized (x i))
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let L := interferometricShadowBatchSize ε
    let K := interferometricShadowBatchCount M δ
    let q := ensembleRecordLaw p U hU (interferometricDensity ref w) (interferometric_density href hw)
    interferometricShadowFailure (L := L) (K := K) q U ref w x ε ≤ δ := by
  let L := interferometricShadowBatchSize ε
  let K := interferometricShadowBatchCount M δ
  have hceil : 24 / ε ^ 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hbudget := (div_le_iff₀ (pow_pos hε 2)).mp hceil
  have hL : 0 < L := by
    by_contra! hz
    have hzero : L = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at hbudget
    norm_num at hbudget
  have hK : 0 < K := by unfold K interferometricShadowBatchCount; omega
  exact (interferometric_shadow_joint_tail hd p U hU h2 h3 href hw x hx ε hε hL hK hbudget).trans
    (interferometric_batch_tail hM hδ)

/-- The simultaneous estimate starting from a common reference and using one
controlled preparation per shot. -/
theorem interferometric_shadow_controlled_confidence {d M : ℕ} (hd : 0 < d) (hM : 0 < M)
    {I : Type} [Fintype I] [DecidableEq I] (p : FinDist I) (U : I → Operator (d + d))
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ)
    (h2 : CliffordMomentHypothesisV2 (d + d) I p U) (h3 : CliffordThirdMoment (d + d) I p U)
    (V : Operator d) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {ref : QState (Fin d)} (href : Normalized ref)
    (x : Fin M → QState (Fin d)) (hx : ∀ i, Normalized (x i))
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let L := interferometricShadowBatchSize ε
    let K := interferometricShadowBatchCount M δ
    let w := V *ᵥ ref
    let a := interferometricControlled V *ᵥ interferometricKet ref ref
    let hρ : IsDensityOperator (outerProduct a) :=
      isDensityOperator_outerProduct (normalized_applyGate (interferometric_controlled_unitary hV)
        (interferometric_normalized href href))
    let q := ensembleRecordLaw p U hU (outerProduct a) hρ
    interferometricShadowFailure (L := L) (K := K) q U ref w x ε ≤ δ := by
  have hw : Normalized (V *ᵥ ref) := normalized_applyGate hV href
  simpa only [interferometric_controlled_prepare, interferometricDensity] using
    interferometric_shadow_confidence hd hM p U hU h2 h3 href hw x hx ε δ hε hδ

end
end
end QuantumMachineLearning.Papers.MassiveData26
