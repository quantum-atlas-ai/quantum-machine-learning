module

public import QuantumMachineLearning.Papers.MassiveData26.SparseReadoutNet
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Uniform sparse predictions from the shared shadow records

The application readouts (728) and (777) of arXiv:2604.07639v2 transfer
accuracy on a finite list to all normalized real sparse tests. The
estimator evaluates the rounded code of the input. This module also
accounts for Euclidean error in the state actually prepared.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ClassShadows20.ShadowChannel
open scoped Classical BigOperators InnerProductSpace

noncomputable section
@[expose] public section

/-- The grid denominator for a prescribed approximation radius. -/
def sparseReadoutResolution (s : ℕ) (r : ℝ) : ℕ := ⌈2 * Real.sqrt (s : ℝ) / r⌉₊ + 1

/-- The chosen denominator controls the Euclidean error before normalization. -/
theorem sparse_readout_resolution_error (s : ℕ) {r : ℝ} (hr : 0 < r) :
    Real.sqrt (s : ℝ) / (sparseReadoutResolution s r : ℝ) ≤ r / 2 := by
  have hm : (0 : ℝ) < sparseReadoutResolution s r := by
    unfold sparseReadoutResolution
    positivity
  have hc : 2 * Real.sqrt (s : ℝ) / r ≤ (sparseReadoutResolution s r : ℝ) :=
    (Nat.le_ceil _).trans (by
      unfold sparseReadoutResolution
      exact_mod_cast Nat.le_succ ⌈2 * Real.sqrt (s : ℝ) / r⌉₊)
  have h := (div_le_iff₀ hr).mp hc
  rw [div_le_iff₀ hm]
  nlinarith

/-- A real overlap changes by at most the sum of the Euclidean changes in its
test ket and prepared ket, using normalized states at the intermediate overlap. -/
theorem sparse_readout_overlap_error {d : ℕ} (a b c w : QState (Fin d))
    (hb : Normalized b) (hc : Normalized c) :
    |(Inner a b).re - (Inner c w).re| ≤
      ‖toEuclidean_fromVec a - toEuclidean_fromVec c‖ +
        ‖toEuclidean_fromVec b - toEuclidean_fromVec w‖ := by
  have h₁ : |(Inner a b).re - (Inner c b).re| ≤ ‖toEuclidean_fromVec a - toEuclidean_fromVec c‖ := by
    rw [← inner_euclidean_fromVec a b, ← inner_euclidean_fromVec c b, ← Complex.sub_re, ← inner_sub_left]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
      (by rw [(normalized_iff_norm_toEuclidean_fromVec _).mp hb, mul_one]))
  have h₂ : |(Inner c b).re - (Inner c w).re| ≤ ‖toEuclidean_fromVec b - toEuclidean_fromVec w‖ := by
    rw [← inner_euclidean_fromVec c b, ← inner_euclidean_fromVec c w, ← Complex.sub_re, ← inner_sub_right]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq
      (by rw [(normalized_iff_norm_toEuclidean_fromVec _).mp hc, one_mul]))
  exact (abs_sub_le _ (Inner c b).re _).trans (add_le_add h₁ h₂)

/-- The predictor computes its query ket directly from the supplied active coordinates. -/
@[nolint unusedArguments]
def sparseShadowEstimate {d s L K : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (z : Fin d) (q : FinDist (I × Fin (d + d))) (U : I → Operator (d + d))
    (ref : QState (Fin d)) (ω : Fin K → Fin L → I × Fin (d + d)) (x : SparseReadoutVector d s) : ℝ :=
  q.medianOfMeans (interferometricShadowScore U ref (sparseReadoutNetKet z (sparseReadoutEncode m x))) ω

/-- The mass of transcripts that fail on some normalized sparse test. -/
def sparseShadowFailure {d s L K : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (z : Fin d) (q : FinDist (I × Fin (d + d))) (U : I → Operator (d + d))
    (ref w : QState (Fin d)) (ε : ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Fin L → I × Fin (d + d) =>
    ∃ x : SparseReadoutVector d s, Normalized (sparseReadoutRealKet x.value) ∧
      ε < |sparseShadowEstimate m z q U ref ω x - (Inner (sparseReadoutRealKet x.value) w).re|),
    ∏ k, q.probOf (ω k)

/-- One array of interferometric records gives a uniform overlap estimate
over the normalized real sparse sphere. The bound includes the distance
between the prepared state and the desired state. -/
theorem sparse_shadow_readout_confidence {d s : ℕ} (z : Fin d)
    {I : Type} [Fintype I] [DecidableEq I] (p : FinDist I) (U : I → Operator (d + d))
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ)
    (h2 : CliffordMomentHypothesisV2 (d + d) I p U) (h3 : CliffordThirdMoment (d + d) I p U)
    (V : Operator d) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {ref w : QState (Fin d)} (href : Normalized ref)
    (ε δ : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) (hδ : 0 < δ)
    (hprep : ‖toEuclidean_fromVec (V *ᵥ ref) - toEuclidean_fromVec w‖ ≤ ε / 2) :
    let m := sparseReadoutResolution s (ε / 4)
    let L := interferometricShadowBatchSize (ε / 4)
    let K := interferometricShadowBatchCount (Fintype.card (SparseReadoutCode d s m)) δ
    let a := interferometricControlled V *ᵥ interferometricKet ref ref
    let hρ := isDensityOperator_outerProduct (normalized_applyGate (interferometric_controlled_unitary hV)
      (interferometric_normalized href href))
    let q := ensembleRecordLaw p U hU (Qatlib.Foundations.PureStateMath.Reflection.outerProduct a) hρ
    sparseShadowFailure (s := s) (L := L) (K := K) m z q U ref w ε ≤ δ := by
  let m := sparseReadoutResolution s (ε / 4)
  let C := SparseReadoutCode d s m
  let M := Fintype.card C
  let e : C ≃ Fin M := Fintype.equivFin C
  let L := interferometricShadowBatchSize (ε / 4)
  let K := interferometricShadowBatchCount M δ
  let a := interferometricControlled V *ᵥ interferometricKet ref ref
  let hρ := isDensityOperator_outerProduct (normalized_applyGate (interferometric_controlled_unitary hV)
      (interferometric_normalized href href))
  let q := ensembleRecordLaw p U hU (Qatlib.Foundations.PureStateMath.Reflection.outerProduct a) hρ
  let b := V *ᵥ ref
  let net (i : Fin M) := sparseReadoutNetKet z (e.symm i)
  have hd : 0 < d := Nat.zero_lt_of_lt z.isLt
  have hM : 0 < M := Fintype.card_pos_iff.mpr ⟨⟨⟨0, by omega⟩, Fin.elim0⟩⟩
  have hb : Normalized b := normalized_applyGate hV href
  have hm : 0 < m := by unfold m sparseReadoutResolution; omega
  have hε₀ : 0 < ε / 4 := by positivity
  have hgrid : Real.sqrt (s : ℝ) / m ≤ ε / 8 := by
    have h := sparse_readout_resolution_error s hε₀
    change Real.sqrt (s : ℝ) / m ≤ ε / 4 / 2 at h
    linarith
  have hgrid' : Real.sqrt (s : ℝ) / m < 1 := by linarith
  have ht := interferometric_shadow_controlled_confidence hd hM p U hU h2 h3 V hV href
    net (fun i => sparse_readout_net_normalized z (e.symm i)) (ε / 4) δ hε₀ hδ
  change interferometricShadowFailure (L := L) (K := K) q U ref b net (ε / 4) ≤ δ at ht
  change sparseShadowFailure (s := s) (L := L) (K := K) m z q U ref w ε ≤ δ
  refine (le_trans ?_ ht)
  unfold sparseShadowFailure interferometricShadowFailure
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ =>
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => q.nonneg (ω k l))
  intro ω hω
  simp only [Finset.mem_filter_univ] at hω ⊢
  obtain ⟨x, hx, hfail⟩ := hω
  let j := e (sparseReadoutEncode m x)
  refine ⟨j, ?_⟩
  by_contra! hnear
  have hj : net j = sparseReadoutNetKet z (sparseReadoutEncode m x) := by simp [net, j]
  have hnear' : |sparseShadowEstimate m z q U ref ω x - (Inner (net j) b).re| ≤ ε / 4 := by
    simpa only [sparseShadowEstimate, hj] using hnear
  have hdist : ‖toEuclidean_fromVec (net j) - toEuclidean_fromVec (sparseReadoutRealKet x.value)‖ ≤
      ε / 4 := by
    rw [hj]
    exact (sparse_readout_net_distance hm z x hx hgrid').trans (by linarith)
  have hlip := sparse_readout_overlap_error (net j) b (sparseReadoutRealKet x.value) w hb hx
  have hbound := (abs_sub_le (sparseShadowEstimate m z q U ref ω x) (Inner (net j) b).re
    (Inner (sparseReadoutRealKet x.value) w).re).trans
    (add_le_add hnear' (hlip.trans (add_le_add hdist hprep)))
  linarith

/-- The logarithmic batch count is bounded by an explicit function of the
dimension, sparsity and grid size. -/
theorem sparse_shadow_batch_count_le {d : ℕ} (hd : 0 < d) (s m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    interferometricShadowBatchCount (Fintype.card (SparseReadoutCode d s m)) δ ≤
      interferometricShadowBatchCount ((s + 1) * (d * (2 * m + 1)) ^ s) δ := by
  have hc : 0 < Fintype.card (SparseReadoutCode d s m) :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨0, by omega⟩, Fin.elim0⟩⟩
  have hcr : (0 : ℝ) < Fintype.card (SparseReadoutCode d s m) := by exact_mod_cast hc
  have hu : (Fintype.card (SparseReadoutCode d s m) : ℝ) ≤
      (((s + 1) * (d * (2 * m + 1)) ^ s : ℕ) : ℝ) := by
    exact_mod_cast sparse_readout_code_card_le hd s m
  unfold interferometricShadowBatchCount
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (div_pos hcr hδ) (div_le_div_of_nonneg_right hu hδ.le)) (by norm_num)

/-- The length of a real sparse row in the Euclidean norm used by the state preparation. -/
def sparseReadoutLength {d s : ℕ} (x : SparseReadoutVector d s) : ℝ :=
  ‖toEuclidean_fromVec (sparseReadoutRealKet x.value)‖

/-- Rescale the values of a supplied row while retaining the same support description. -/
def sparseReadoutUnitRow {d s : ℕ} (x : SparseReadoutVector d s) : SparseReadoutVector d s where
  value i := x.value i / sparseReadoutLength x
  support := x.support
  card_le := x.card_le
  vanishes i hi := by rw [x.vanishes i hi, zero_div]

/-- In the Euclidean register, normalizing the test row amounts to scalar multiplication. -/
private theorem sparse_unit_row_eq {d s : ℕ} (x : SparseReadoutVector d s) :
    toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutUnitRow x).value) =
      ((sparseReadoutLength x)⁻¹ : ℂ) • toEuclidean_fromVec (sparseReadoutRealKet x.value) := by
  ext i
  change ((x.value i / sparseReadoutLength x : ℝ) : ℂ) =
    ((sparseReadoutLength x)⁻¹ : ℂ) * (x.value i : ℂ)
  rw [Complex.ofReal_div, div_eq_mul_inv, mul_comm]

/-- The normalized version of a nonzero row is one of the valid sparse test kets. -/
theorem sparse_readout_unit_row_normalized {d s : ℕ} (x : SparseReadoutVector d s)
    (hx : sparseReadoutLength x ≠ 0) :
    Normalized (sparseReadoutRealKet (sparseReadoutUnitRow x).value) := by
  have hn : toEuclidean_fromVec (sparseReadoutRealKet x.value) ≠ 0 := norm_ne_zero_iff.mp hx
  rw [normalized_iff_norm_toEuclidean_fromVec, sparse_unit_row_eq]
  exact norm_smul_inv_norm hn

/-- A row with entries of magnitude at most one has length at most `sqrt s`. -/
theorem sparse_readout_length_le {d s : ℕ} (x : SparseReadoutVector d s)
    (hx : ∀ i, |x.value i| ≤ 1) : sparseReadoutLength x ≤ Real.sqrt (s : ℝ) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sparseReadoutLength, norm_toEuclidean_fromVec_sq, Real.sq_sqrt (by positivity)]
  simp only [sparseReadoutRealKet, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = ∑ i ∈ x.support, |x.value i| ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      rw [x.vanishes i hi, abs_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    _ ≤ ∑ _i ∈ x.support, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ ≤ _ := by simpa using (show (x.support.card : ℝ) ≤ s by exact_mod_cast x.card_le)

/-- The one-dimensional coordinate estimate rescales the normalized prediction.
At a zero row the scale is zero. -/
def sparseReadoutCoordinate {d s : ℕ} (estimate : SparseReadoutVector d s → ℝ)
    (x : SparseReadoutVector d s) : ℝ :=
  sparseReadoutLength x * estimate (sparseReadoutUnitRow x)

/-- The predictions required on a bounded sparse row, with the source margin
condition for labels and the source error scaling for coordinates. -/
def sparseReadoutCorrect {d s : ℕ} (estimate : SparseReadoutVector d s → ℝ) (w : QState (Fin d))
    (x : SparseReadoutVector d s) (ε : ℝ) : Prop :=
  let target := (Inner (sparseReadoutRealKet x.value) w).re
  |sparseReadoutCoordinate estimate x - target| ≤ Real.sqrt (s : ℝ) * ε ∧
    (Real.sqrt (s : ℝ) * ε < |target| →
      (0 ≤ sparseReadoutCoordinate estimate x ↔ 0 ≤ target))

/-- The same successful normalized-readout event yields coordinate accuracy for
all bounded sparse rows, including the zero row. In the classification
application, a margin greater than this error gives the correct sign. -/
theorem sparse_readout_coordinate_and_sign {d s : ℕ} (w : QState (Fin d))
    (estimate : SparseReadoutVector d s → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hgood : ∀ x, Normalized (sparseReadoutRealKet x.value) →
      |estimate x - (Inner (sparseReadoutRealKet x.value) w).re| ≤ ε)
    (x : SparseReadoutVector d s) (hx : ∀ i, |x.value i| ≤ 1) :
    sparseReadoutCorrect estimate w x ε := by
  unfold sparseReadoutCorrect
  let target := (Inner (sparseReadoutRealKet x.value) w).re
  let r := sparseReadoutLength x
  have hr : 0 ≤ r := norm_nonneg _
  have he : |sparseReadoutCoordinate estimate x - target| ≤ Real.sqrt (s : ℝ) * ε := by
    by_cases hz : r = 0
    · have hv : toEuclidean_fromVec (sparseReadoutRealKet x.value) = 0 := norm_eq_zero.mp hz
      have htarget : target = 0 := by
        change (Inner (sparseReadoutRealKet x.value) w).re = 0
        rw [← inner_euclidean_fromVec, hv, inner_zero_left, Complex.zero_re]
      change |r * estimate (sparseReadoutUnitRow x) - target| ≤ _
      rw [hz, htarget, zero_mul, sub_zero, abs_zero]
      positivity
    · have hscale : (r : ℂ) • toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutUnitRow x).value) =
          toEuclidean_fromVec (sparseReadoutRealKet x.value) := by
        rw [sparse_unit_row_eq, smul_smul]
        change ((r : ℂ) * (r : ℂ)⁻¹) • _ = _
        rw [mul_inv_cancel₀ (by exact_mod_cast hz), one_smul]
      have ht := congrArg (fun v : EuclideanSpace ℂ (Fin d) => (inner ℂ v (toEuclidean_fromVec w)).re) hscale
      rw [inner_smul_left, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, inner_euclidean_fromVec, inner_euclidean_fromVec] at ht
      change r * (Inner (sparseReadoutRealKet (sparseReadoutUnitRow x).value) w).re = target at ht
      change |r * estimate (sparseReadoutUnitRow x) - target| ≤ _
      rw [← ht, ← mul_sub, abs_mul, abs_of_nonneg hr]
      exact (mul_le_mul_of_nonneg_left (hgood _ (sparse_readout_unit_row_normalized x hz)) hr).trans
        (mul_le_mul_of_nonneg_right (sparse_readout_length_le x hx) hε)
  refine ⟨he, ?_⟩
  intro hmargin
  change 0 ≤ sparseReadoutCoordinate estimate x ↔ 0 ≤ target
  by_cases ht : 0 ≤ target
  · rw [abs_of_nonneg ht] at hmargin
    have hlabel : 0 ≤ sparseReadoutCoordinate estimate x := by linarith [(abs_le.mp he).1]
    exact ⟨fun _ => ht, fun _ => hlabel⟩
  · rw [abs_of_neg (lt_of_not_ge ht)] at hmargin
    have hlabel : sparseReadoutCoordinate estimate x < 0 := by linarith [(abs_le.mp he).2]
    exact ⟨fun h => ((not_le.mpr hlabel) h).elim, fun h => (ht h).elim⟩


/-- The probability mass of records that fail on some bounded raw test row. -/
def sparseShadowRawFailure {d s L K : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    (m : ℕ) (z : Fin d) (q : FinDist (I × Fin (d + d))) (U : I → Operator (d + d))
    (ref w : QState (Fin d)) (ε : ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Fin K → Fin L → I × Fin (d + d) =>
    ∃ x : SparseReadoutVector d s, (∀ i, |x.value i| ≤ 1) ∧
      ¬ sparseReadoutCorrect (sparseShadowEstimate m z q U ref ω) w x ε),
    ∏ k, q.probOf (ω k)

/-- The very same outcome array yields both the one-dimensional coordinates
and the labels of all bounded sparse rows that satisfy the margin. -/
theorem sparse_shadow_raw_confidence {d s : ℕ} (z : Fin d)
    {I : Type} [Fintype I] [DecidableEq I] (p : FinDist I) (U : I → Operator (d + d))
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (d + d)) ℂ)
    (h2 : CliffordMomentHypothesisV2 (d + d) I p U) (h3 : CliffordThirdMoment (d + d) I p U)
    (V : Operator d) (hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {ref w : QState (Fin d)} (href : Normalized ref)
    (ε δ : ℝ) (hε : 0 < ε) (hεone : ε ≤ 1) (hδ : 0 < δ)
    (hprep : ‖toEuclidean_fromVec (V *ᵥ ref) - toEuclidean_fromVec w‖ ≤ ε / 2) :
    let m := sparseReadoutResolution s (ε / 4)
    let L := interferometricShadowBatchSize (ε / 4)
    let K := interferometricShadowBatchCount (Fintype.card (SparseReadoutCode d s m)) δ
    let a := interferometricControlled V *ᵥ interferometricKet ref ref
    let hρ := isDensityOperator_outerProduct (normalized_applyGate (interferometric_controlled_unitary hV)
      (interferometric_normalized href href))
    let q := ensembleRecordLaw p U hU (Qatlib.Foundations.PureStateMath.Reflection.outerProduct a) hρ
    sparseShadowRawFailure (s := s) (L := L) (K := K) m z q U ref w ε ≤ δ := by
  let m := sparseReadoutResolution s (ε / 4)
  let L := interferometricShadowBatchSize (ε / 4)
  let K := interferometricShadowBatchCount (Fintype.card (SparseReadoutCode d s m)) δ
  let a := interferometricControlled V *ᵥ interferometricKet ref ref
  let hρ := isDensityOperator_outerProduct (normalized_applyGate (interferometric_controlled_unitary hV)
    (interferometric_normalized href href))
  let q := ensembleRecordLaw p U hU (Qatlib.Foundations.PureStateMath.Reflection.outerProduct a) hρ
  have ht := sparse_shadow_readout_confidence (s := s) z p U hU h2 h3 V hV href ε δ hε hεone hδ hprep
  change sparseShadowFailure (s := s) (L := L) (K := K) m z q U ref w ε ≤ δ at ht
  change sparseShadowRawFailure (s := s) (L := L) (K := K) m z q U ref w ε ≤ δ
  refine le_trans ?_ ht
  unfold sparseShadowRawFailure sparseShadowFailure
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun ω _ _ =>
    Finset.prod_nonneg fun k _ => Finset.prod_nonneg fun l _ => q.nonneg (ω k l))
  intro ω hω
  simp only [Finset.mem_filter_univ] at hω ⊢
  by_contra hfail
  obtain ⟨x, hx, hbad⟩ := hω
  apply hbad
  refine sparse_readout_coordinate_and_sign w (sparseShadowEstimate m z q U ref ω) hε.le ?_ x hx
  intro y hy
  exact le_of_not_gt fun h => hfail ⟨y, hy, h⟩


end
end
end QuantumMachineLearning.Papers.MassiveData26
