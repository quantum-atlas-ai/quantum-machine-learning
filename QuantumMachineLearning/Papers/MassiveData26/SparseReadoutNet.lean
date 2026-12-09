module

public import QuantumMachineLearning.Papers.MassiveData26.InterferometricShadow
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.Linarith

/-!
# On-demand rounding of sparse vectors for interferometric readout

The finite list used in Zhao et al., arXiv:2604.07639v2, (725)–(728)
and (774)–(777) is indexed by sparse integer records. A predictor rounds
the supplied active coordinates and decodes only that record. The list is
used to prove a joint error bound for one shared array of shadow outcomes.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ClassShadows20.ShadowChannel
open scoped Classical BigOperators

noncomputable section
@[expose] public section

/-- A real test vector with its active coordinates supplied. -/
structure SparseReadoutVector (d s : ℕ) where
  value : Fin d → ℝ
  support : Finset (Fin d)
  card_le : support.card ≤ s
  vanishes : ∀ i ∉ support, value i = 0

/-- The real vector represented as a complex coordinate state. -/
def sparseReadoutRealKet {d : ℕ} (x : Fin d → ℝ) : QState (Fin d) :=
  fun i => (x i : ℂ)

/-- A grid description records only the occupied coordinates and their signed digits.
The number of recorded pairs can be smaller than the sparsity bound. -/
abbrev SparseReadoutCode (d s m : ℕ) :=
  Σ n : Fin (s + 1), Fin n.val → Fin d × Fin (2 * m + 1)

/-- A grid digit is centered at `m`, so digit `m` denotes zero. -/
def sparseReadoutGridValue (m : ℕ) (j : Fin (2 * m + 1)) : ℝ :=
  ((j.val : ℝ) - m) / m

/-- Round a coordinate on `[-1,1]` down to the grid. The cap keeps the digit
well typed for any supplied real number. -/
def sparseReadoutRound (m : ℕ) (x : ℝ) : Fin (2 * m + 1) :=
  ⟨min ⌊(m : ℝ) * (x + 1)⌋₊ (2 * m), by omega⟩

/-- Rounding on the unit interval changes a coordinate by at most one grid step. -/
theorem sparse_readout_round_error {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : |x| ≤ 1) :
    |sparseReadoutGridValue m (sparseReadoutRound m x) - x| ≤ 1 / m := by
  let y : ℝ := (m : ℝ) * (x + 1)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hy : 0 ≤ y := mul_nonneg hmr.le (by linarith [(abs_le.mp hx).1])
  have hf := Nat.floor_le hy
  have ht : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have hc : ⌊y⌋₊ ≤ 2 * m := by
    have h : (⌊y⌋₊ : ℝ) ≤ 2 * (m : ℝ) := hf.trans
      (by dsimp [y]; nlinarith [(abs_le.mp hx).2])
    exact_mod_cast h
  change |(((min ⌊y⌋₊ (2 * m) : ℕ) : ℝ) - m) / m - x| ≤ 1 / m
  rw [min_eq_left hc]
  have hlo : ((⌊y⌋₊ : ℝ) - m) / m ≤ x := by
    rw [div_le_iff₀ hmr]
    dsimp [y] at hf
    nlinarith
  have hhi : x ≤ ((⌊y⌋₊ : ℝ) - m) / m + 1 / m := by
    rw [← add_div, le_div_iff₀ hmr]
    dsimp [y] at ht
    nlinarith
  rw [abs_of_nonpos (sub_nonpos.mpr hlo)]
  linarith

/-- Enumerate the supplied coordinate set in order and round each listed entry. -/
def sparseReadoutEncode {d s : ℕ} (m : ℕ) (x : SparseReadoutVector d s) : SparseReadoutCode d s m :=
  ⟨⟨x.support.card, Nat.lt_succ_of_le x.card_le⟩, fun k =>
    let i := x.support.orderEmbOfFin rfl k
    (i, sparseReadoutRound m (x.value i))⟩

/-- Decode the listed coordinates by adding their contributions, interpreting absent entries as zero. -/
def sparseReadoutRaw {d s m : ℕ} (c : SparseReadoutCode d s m) : Fin d → ℝ :=
  fun i => ∑ k, if (c.2 k).1 = i then sparseReadoutGridValue m (c.2 k).2 else 0

/-- Encoding rounds exactly the active coordinates and leaves the rest at zero. -/
theorem sparse_readout_raw_encode {d s m : ℕ} (x : SparseReadoutVector d s) (i : Fin d) :
    sparseReadoutRaw (sparseReadoutEncode m x) i =
      if i ∈ x.support then sparseReadoutGridValue m (sparseReadoutRound m (x.value i)) else 0 := by
  let f (j : Fin d) := if j = i then sparseReadoutGridValue m (sparseReadoutRound m (x.value j)) else 0
  let e := (x.support.orderEmbOfFin rfl).toEmbedding
  change (∑ k : Fin x.support.card, f (e k)) = _
  rw [← Finset.sum_map]
  change (∑ j ∈ Finset.univ.map (x.support.orderEmbOfFin rfl).toEmbedding, f j) = _
  rw [Finset.map_orderEmbOfFin_univ]
  simp [f]

/-- The length of an encoded rounded vector comes from the squared digits
on the supplied support. Normalizing that vector needs no sum over absent coordinates. -/
theorem sparse_readout_encoded_norm {d s m : ℕ} (x : SparseReadoutVector d s) :
    ‖toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutRaw (sparseReadoutEncode m x)))‖ =
      Real.sqrt (∑ i ∈ x.support, (sparseReadoutGridValue m (sparseReadoutRound m (x.value i))) ^ 2) := by
  let v := toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutRaw (sparseReadoutEncode m x)))
  have he : ‖v‖ ^ 2 = ∑ i ∈ x.support, (sparseReadoutGridValue m (sparseReadoutRound m (x.value i))) ^ 2 := by
    unfold v
    rw [norm_toEuclidean_fromVec_sq]
    simp only [sparseReadoutRealKet, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      _ = ∑ i ∈ x.support, (sparseReadoutRaw (sparseReadoutEncode m x) i) ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        simp [sparse_readout_raw_encode, hi]
      _ = _ := Finset.sum_congr rfl fun i hi => by simp [sparse_readout_raw_encode, hi]
  change ‖v‖ = _
  rw [← he, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- The finite record count is bounded without enumerating a net in dimension `d`. -/
theorem sparse_readout_code_card_le {d : ℕ} (hd : 0 < d) (s m : ℕ) :
    Fintype.card (SparseReadoutCode d s m) ≤ (s + 1) * (d * (2 * m + 1)) ^ s := by
  simp only [SparseReadoutCode, Fintype.card_sigma, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ ∑ _n : Fin (s + 1), (d * (2 * m + 1)) ^ s := by
      apply Finset.sum_le_sum
      intro n _
      exact Nat.pow_le_pow_right (Nat.mul_pos hd (by omega)) (Nat.le_of_lt_succ n.isLt)
    _ = _ := by simp

/-- A normalized real vector has every coordinate in the unit interval. -/
theorem sparse_readout_coordinate_abs_le_one {d : ℕ} {x : Fin d → ℝ}
    (hx : Normalized (sparseReadoutRealKet x)) (i : Fin d) : |x i| ≤ 1 := by
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)))
    (f := fun j => ‖sparseReadoutRealKet x j‖ ^ 2)
    (fun j _ => sq_nonneg ‖sparseReadoutRealKet x j‖) (Finset.mem_univ i)
  change (∑ j, ‖sparseReadoutRealKet x j‖ ^ 2) = 1 at hx
  rw [hx] at h
  apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 1)
  simpa only [sparseReadoutRealKet, Complex.norm_real, Real.norm_eq_abs, one_pow] using h

/-- The unnormalized grid approximation has Euclidean error at most
`sqrt s / m` on any unit vector with at most `s` active coordinates. -/
theorem sparse_readout_raw_distance {d s m : ℕ} (hm : 0 < m) (x : SparseReadoutVector d s)
    (hx : Normalized (sparseReadoutRealKet x.value)) :
    ‖toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutRaw (sparseReadoutEncode m x))) -
      toEuclidean_fromVec (sparseReadoutRealKet x.value)‖ ≤ Real.sqrt (s : ℝ) / m := by
  let v := sparseReadoutRaw (sparseReadoutEncode m x)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : (x.support.card : ℝ) ≤ s := by exact_mod_cast x.card_le
  apply le_of_sq_le_sq _ (by positivity)
  have hn : ‖toEuclidean_fromVec (sparseReadoutRealKet v) -
      toEuclidean_fromVec (sparseReadoutRealKet x.value)‖ ^ 2 = ∑ i, (v i - x.value i) ^ 2 := by
    change ‖toEuclidean_fromVec (sparseReadoutRealKet v - sparseReadoutRealKet x.value)‖ ^ 2 = _
    simp only [norm_toEuclidean_fromVec_sq, Pi.sub_apply, sparseReadoutRealKet, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn, div_pow, Real.sq_sqrt (by positivity)]
  calc
    _ = ∑ i ∈ x.support, (v i - x.value i) ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp [v, sparse_readout_raw_encode, hi, x.vanishes i hi]
    _ ≤ ∑ _i ∈ x.support, (1 / (m : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := sparse_readout_round_error hm (sparse_readout_coordinate_abs_le_one hx i)
      have ha : |v i - x.value i| ≤ 1 / m := by
        simpa only [v, sparse_readout_raw_encode, hi, ite_true] using h
      rw [← sq_abs (v i - x.value i)]
      exact pow_le_pow_left₀ (abs_nonneg _) ha _
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, mul_one_div] using
        mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 1 / (m : ℝ) ^ 2)

/-- Normalize the decoded vector. Codes that decode to zero use a fixed basis vector. -/
def sparseReadoutNetKet {d s m : ℕ} (z : Fin d) (c : SparseReadoutCode d s m) : QState (Fin d) :=
  let v := toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutRaw c))
  if v = 0 then Ket z else toVec_fromEuclidean ((‖v‖⁻¹ : ℂ) • v)

/-- Every code yields a normalized state, including the default for a zero grid vector. -/
theorem sparse_readout_net_normalized {d s m : ℕ} (z : Fin d) (c : SparseReadoutCode d s m) :
    Normalized (sparseReadoutNetKet z c) := by
  let v := toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutRaw c))
  by_cases h : v = 0
  · have hket : sparseReadoutNetKet z c = Ket z := by
      unfold sparseReadoutNetKet
      rw [ite_eq_left h]
    rw [hket]
    exact normalized_ket z
  · have hket : sparseReadoutNetKet z c = toVec_fromEuclidean ((‖v‖⁻¹ : ℂ) • v) := by
      unfold sparseReadoutNetKet
      rw [ite_eq_right h]
    rw [hket, normalized_iff_norm_toEuclidean_fromVec, toEuclidean_fromVec_toVec_fromEuclidean]
    exact norm_smul_inv_norm h

/-- Normalizing a nearby nonzero vector at most doubles its distance to a unit vector. -/
private theorem normalization_distance_le {d : ℕ} {u v : EuclideanSpace ℂ (Fin d)}
    (hu : ‖u‖ = 1) (hv : v ≠ 0) :
    ‖(‖v‖⁻¹ : ℂ) • v - u‖ ≤ 2 * ‖v - u‖ := by
  let w := (‖v‖⁻¹ : ℂ) • v
  have hn : ‖w‖ = 1 := norm_smul_inv_norm hv
  have hpos : (‖v‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hv
  have hscale : (‖v‖ : ℂ) • w = v := by
    dsimp only [w]
    rw [smul_smul, ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos,
      Complex.ofReal_one, one_smul]
  have hd : ‖w - v‖ ≤ ‖v - u‖ := by
    calc
      _ = ‖((1 : ℂ) - (‖v‖ : ℂ)) • w‖ := by rw [sub_smul, one_smul, hscale]
      _ = |(1 : ℝ) - ‖v‖| := by
        rw [norm_smul, hn, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by
        simpa only [abs_sub_comm (‖v‖ : ℝ), hu] using abs_norm_sub_norm_le v u
  change ‖w - u‖ ≤ _
  calc
    _ ≤ ‖w - v‖ + ‖v - u‖ := norm_sub_le_norm_sub_add_norm_sub w v u
    _ ≤ _ := by linarith

/-- Decoding the rounded code gives a unit vector at distance at most
twice the initial grid error. -/
theorem sparse_readout_net_distance {d s m : ℕ} (hm : 0 < m) (z : Fin d)
    (x : SparseReadoutVector d s) (hx : Normalized (sparseReadoutRealKet x.value))
    (hgrid : Real.sqrt (s : ℝ) / m < 1) :
    ‖toEuclidean_fromVec (sparseReadoutNetKet z (sparseReadoutEncode m x)) -
      toEuclidean_fromVec (sparseReadoutRealKet x.value)‖ ≤ 2 * (Real.sqrt (s : ℝ) / m) := by
  let u := toEuclidean_fromVec (sparseReadoutRealKet x.value)
  let v := toEuclidean_fromVec (sparseReadoutRealKet (sparseReadoutRaw (sparseReadoutEncode m x)))
  have hu : ‖u‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec _).mp hx
  have hraw : ‖v - u‖ ≤ Real.sqrt (s : ℝ) / m := sparse_readout_raw_distance hm x hx
  have hv : v ≠ 0 := by
    intro hz
    have hlt := hraw.trans_lt hgrid
    rw [hz, zero_sub, norm_neg, hu] at hlt
    exact (lt_irrefl _) hlt
  have hket : sparseReadoutNetKet z (sparseReadoutEncode m x) =
      toVec_fromEuclidean ((‖v‖⁻¹ : ℂ) • v) := by
    unfold sparseReadoutNetKet
    rw [ite_eq_right hv]
  rw [hket, toEuclidean_fromVec_toVec_fromEuclidean]
  exact (normalization_distance_le hu hv).trans (mul_le_mul_of_nonneg_left hraw (by norm_num))


end
end
end QuantumMachineLearning.Papers.MassiveData26
