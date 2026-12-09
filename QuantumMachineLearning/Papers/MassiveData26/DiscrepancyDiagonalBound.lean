module

public import QuantumMachineLearning.Papers.MassiveData26.GrothendieckBound
import Mathlib.Analysis.LocallyConvex.Separation

/-!

# Diagonal bounds for finite vector correlations

Separating the strict upper-constraint region of vector correlations
from a prohibited payoff yields a diagonal certificate. The proof
uses finite Euclidean coordinates and convex separation. The resulting
quadratic inequality is the ingredient used to tensor discrepancy
bounds in the communication-complexity XOR lemma.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

variable {U V : Type*} [Fintype U] [Fintype V]

private abbrev BiasPoint (U V : Type*) := ((U ⊕ V) → ℝ) × ℝ

private def strictBiasRegion (A : U → V → ℝ) : Set (BiasPoint U V) :=
  {p | ∃ (d : ℕ) (z : U ⊕ V → Fin d → ℝ),
    (∀ i, ∑ k, z i k ^ 2 < p.1 i) ∧
      p.2 < 2 * vectorBias A (fun u => z (.inl u)) (fun v => z (.inr v))}

private theorem strictBiasRegion_isOpen (A : U → V → ℝ) : IsOpen (strictBiasRegion A) := by
  let cell (d : ℕ) (z : U ⊕ V → Fin d → ℝ) : Set (BiasPoint U V) :=
    (⋂ i : U ⊕ V, {p | ∑ k, z i k ^ 2 < p.1 i}) ∩
      {p | p.2 < 2 * vectorBias A (fun u => z (.inl u)) (fun v => z (.inr v))}
  have he : strictBiasRegion A = ⋃ d, ⋃ z, cell d z := by
    ext p
    simp only [strictBiasRegion, Set.mem_ofPred_eq, Set.mem_iUnion, cell, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  apply isOpen_iUnion
  intro d
  apply isOpen_iUnion
  intro z
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_lt continuous_snd continuous_const)
  exact isOpen_lt continuous_const ((continuous_apply i).comp continuous_fst)

private def joinVectors {d e : ℕ} (a b : ℝ) (z : U ⊕ V → Fin d → ℝ)
    (w : U ⊕ V → Fin e → ℝ) (i : U ⊕ V) : Fin (d + e) → ℝ :=
  Fin.addCases (fun k => Real.sqrt a * z i k) (fun k => Real.sqrt b * w i k)

omit [Fintype U] [Fintype V] in
private theorem joinVectors_dot {d e : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z : U ⊕ V → Fin d → ℝ) (w : U ⊕ V → Fin e → ℝ) (i j : U ⊕ V) :
    (∑ k, joinVectors a b z w i k * joinVectors a b z w j k) =
      a * ∑ k, z i k * z j k + b * ∑ k, w i k * w j k := by
  rw [Fin.sum_univ_add]
  simp only [joinVectors, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum]
  have h (s : ℝ) (hs : 0 ≤ s) (u v : ℝ) :
      Real.sqrt s * u * (Real.sqrt s * v) = s * (u * v) := by
    conv_rhs => rw [← Real.sq_sqrt hs]
    ring
  simp only [h a ha, h b hb]

private theorem strictBiasRegion_convex (A : U → V → ℝ) : Convex ℝ (strictBiasRegion A) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨d, z, hzd, hzb⟩ := hp
  obtain ⟨e, w, hwd, hwb⟩ := hq
  let v := joinVectors a b z w
  have hdot := joinVectors_dot ha hb z w
  refine ⟨d + e, v, fun i => ?_, ?_⟩
  · change (∑ k, v i k ^ 2) < a * p.1 i + b * q.1 i
    rw [show (∑ k, v i k ^ 2) = a * ∑ k, z i k ^ 2 + b * ∑ k, w i k ^ 2 by
      simpa only [pow_two] using hdot i i]
    by_cases ha₀ : a = 0
    · have hb₁ : b = 1 := by linarith
      simpa only [ha₀, hb₁, zero_mul, one_mul, zero_add] using hwd i
    · exact add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (hzd i) (lt_of_le_of_ne ha (Ne.symm ha₀)))
        (mul_le_mul_of_nonneg_left (hwd i).le hb)
  · have he : vectorBias A (fun u => v (.inl u)) (fun v' => v (.inr v')) =
        a * vectorBias A (fun u => z (.inl u)) (fun v' => z (.inr v')) +
          b * vectorBias A (fun u => w (.inl u)) (fun v' => w (.inr v')) := by
      have hpoint (u : U) (v' : V) :
          A u v' * (a * (∑ k, z (.inl u) k * z (.inr v') k) +
            b * (∑ k, w (.inl u) k * w (.inr v') k)) =
          a * (A u v' * ∑ k, z (.inl u) k * z (.inr v') k) +
            b * (A u v' * ∑ k, w (.inl u) k * w (.inr v') k) := by ring
      simp only [vectorBias, v, hdot, hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    change a * p.2 + b * q.2 < _
    rw [he]
    have hadd {x y x' y' : ℝ} (hx : x < x') (hy : y < y') :
        a * x + b * y < a * x' + b * y' := by
      by_cases ha₀ : a = 0
      · have hb₁ : b = 1 := by linarith
        simpa only [ha₀, hb₁, zero_mul, one_mul, zero_add] using hy
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ha (Ne.symm ha₀)))
          (mul_le_mul_of_nonneg_left hy.le hb)
    have h := hadd hzb hwb
    linarith only [h]

private theorem strictBiasRegion_smul {A : U → V → ℝ} {p : BiasPoint U V}
    (hp : p ∈ strictBiasRegion A) {t : ℝ} (ht : 0 < t) :
    t • p ∈ strictBiasRegion A := by
  obtain ⟨d, z, hzd, hzb⟩ := hp
  let v (i : U ⊕ V) (k : Fin d) := Real.sqrt t * z i k
  refine ⟨d, v, fun i => ?_, ?_⟩
  · change (∑ k, v i k ^ 2) < t * p.1 i
    simpa only [v, mul_pow, Real.sq_sqrt ht.le, Finset.mul_sum] using
      mul_lt_mul_of_pos_left (hzd i) ht
  · have he : vectorBias A (fun u => v (.inl u)) (fun v' => v (.inr v')) =
        t * vectorBias A (fun u => z (.inl u)) (fun v' => z (.inr v')) := by
      have h (a b : ℝ) : Real.sqrt t * a * (Real.sqrt t * b) = t * (a * b) := by
        conv_rhs => rw [← Real.sq_sqrt ht.le]
        ring
      simp only [vectorBias, v, h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v' _
      apply Finset.sum_congr rfl
      intro k _
      ring
    change t * p.2 < _
    rw [he]
    linarith only [mul_lt_mul_of_pos_left hzb ht]


private theorem strictBiasRegion_zero_mem (A : U → V → ℝ) (r : (U ⊕ V) → ℝ) (t : ℝ)
    (hr : ∀ i, 0 < r i) (ht : t < 0) : (r, t) ∈ strictBiasRegion A := by
  refine ⟨0, fun _ _ => 0, ?_, ?_⟩
  · simpa only [Finset.sum_fin_eq_sum_range, Finset.range_zero, Finset.sum_empty] using hr
  · simpa [vectorBias] using ht

/-- Finite separation yields nonnegative diagonal weights whose sum is
at most twice the unit-vector bias bound. The certificate bounds the
absolute scalar payoff for arbitrary real inputs. -/
theorem exists_discrepancyDiagonalBound {A : U → V → ℝ} {K : ℝ}
    (hK : HasUnitVectorBiasBound A K) :
    ∃ weights : U ⊕ V → ℝ, (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i) ≤ 2 * K ∧
      ∀ (x : U → ℝ) (y : V → ℝ),
        2 * |scalarBias A x y| ≤ ∑ i, weights i * (Sum.elim x y i) ^ 2 := by
  let point : BiasPoint U V := (fun _ => 1, 2 * K)
  have hK₀ : 0 ≤ K :=
    (abs_nonneg _).trans (hK 0 (fun _ _ => 0) (fun _ _ => 0) (by simp) (by simp))
  have hn : point ∉ strictBiasRegion A := by
    rintro ⟨d, z, hzd, hzb⟩
    have h := hK d (fun u => z (.inl u)) (fun v => z (.inr v))
      (fun u => (hzd (.inl u)).le) (fun v => (hzd (.inr v)).le)
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans h) (by norm_num))) hzb
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (strictBiasRegion_convex A)
    (strictBiasRegion_isOpen A) hn
  let base : BiasPoint U V := (fun _ => 1, -1)
  have hb : base ∈ strictBiasRegion A := strictBiasRegion_zero_mem A _ _ (by simp) (by norm_num)
  have hf0 {p : BiasPoint U V} (hp : p ∈ strictBiasRegion A) : f p ≤ 0 := by
    by_contra! hpos
    let t := (|f point| + 1) / f p
    have ht : 0 < t := div_pos (by positivity) hpos
    have h := hf (t • p) (strictBiasRegion_smul hp ht)
    rw [map_smul, smul_eq_mul] at h
    have hv : t * f p = |f point| + 1 := div_mul_cancel₀ _ hpos.ne'
    linarith only [h, hv, le_abs_self (f point)]
  have hpoint : 0 ≤ f point := by
    by_contra! hneg
    let t := -f point / (|f base| + 1)
    have ht : 0 < t := div_pos (by linarith) (by positivity)
    have htval : t * (|f base| + 1) = -f point := div_mul_cancel₀ _ (by positivity)
    have h := hf (t • base) (strictBiasRegion_smul hb ht)
    rw [map_smul, smul_eq_mul] at h
    have hlo := mul_le_mul_of_nonneg_left (neg_abs_le (f base)) ht.le
    nlinarith only [hlo, htval, ht, h]
  let column (i : U ⊕ V) : BiasPoint U V := (Pi.single i 1, 0)
  let vertical : BiasPoint U V := (0, 1)
  let slope := f vertical
  let coefficient (i : U ⊕ V) := f (column i)
  have hform (r : U ⊕ V → ℝ) (t : ℝ) :
      f (r, t) = (∑ i, r i * coefficient i) + t * slope := by
    have he : ((r, t) : BiasPoint U V) = (∑ i, r i • column i) + t • vertical := by
      have hc (i : U ⊕ V) : r i • column i = ((Pi.single i (r i) : (U ⊕ V) → ℝ), 0) := by
        apply Prod.ext
        · funext j
          by_cases hh : j = i
          · subst j
            simp [column, Pi.single_eq_same, smul_eq_mul]
          · simp [column, Pi.single_eq_of_ne hh]
        · simp [column]
      have hsum : (∑ i, r i • column i) = ((r, 0) : BiasPoint U V) := by
        simp only [hc]
        apply Prod.ext
        · rw [Prod.fst_sum, Finset.univ_sum_single]
        · simp only [Prod.snd_sum, Finset.sum_const_zero]
      rw [hsum]
      simp [vertical]
    rw [he, map_add, map_sum, map_smul, smul_eq_mul]
    simp only [map_smul, smul_eq_mul, coefficient, slope]
  have hslope : 0 < slope := by
    have hh := hf base hb
    change f ((fun _ => 1), -1) < f ((fun _ => 1), 2 * K) at hh
    rw [hform, hform] at hh
    by_contra! hn'
    have hks := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * K by linarith) hn'
    linarith only [hh, hks, hn']
  have hcoef (i : U ⊕ V) : coefficient i ≤ 0 := by
    by_contra! hi
    let t := (|f base| + 1) / coefficient i
    have ht : 0 < t := div_pos (by positivity) hi
    have hu : base + t • column i ∈ strictBiasRegion A := by
      apply strictBiasRegion_zero_mem
      · intro j
        let single : (U ⊕ V) → ℝ := Pi.single i 1
        have hsingle : 0 ≤ single j := by
          by_cases h : j = i
          · subst j
            simp [single]
          · simp [single, Pi.single_eq_of_ne h]
        change 0 < 1 + t * single j
        linarith only [mul_nonneg ht.le hsingle]
      · change ((-1 : ℝ) + t * 0) < 0
        simp
    have h := hf0 hu
    rw [map_add, map_smul, smul_eq_mul] at h
    have htvalue : t * coefficient i = |f base| + 1 := div_mul_cancel₀ _ hi.ne'
    change f base + t * coefficient i ≤ 0 at h
    linarith only [h, htvalue, neg_abs_le (f base)]
  let w (i : U ⊕ V) := -coefficient i / slope
  have hw₀ (i : U ⊕ V) : 0 ≤ w i := div_nonneg (neg_nonneg.mpr (hcoef i)) hslope.le
  have hcoeff (r : U ⊕ V → ℝ) : (∑ i, r i * coefficient i) = -slope * ∑ i, w i * r i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w]
    field_simp [hslope.ne']
  refine ⟨w, hw₀, ?_, ?_⟩
  · change 0 ≤ f ((fun _ => 1), 2 * K) at hpoint
    rw [hform, hcoeff] at hpoint
    simp only [mul_one] at hpoint
    exact (mul_le_mul_iff_right₀ hslope).mp (by linarith only [hpoint])
  · have hboundary (d : ℕ) (z : U ⊕ V → Fin d → ℝ) :
        f ((fun i => ∑ k, z i k ^ 2),
          2 * vectorBias A (fun u => z (.inl u)) (fun v => z (.inr v))) ≤ 0 := by
      let p : BiasPoint U V := ((fun i => ∑ k, z i k ^ 2),
        2 * vectorBias A (fun u => z (.inl u)) (fun v => z (.inr v)))
      change f p ≤ 0
      by_contra! hp
      let t := f p / (2 * (|f base| + 1))
      have ht : 0 < t := div_pos hp (by positivity)
      have htvalue : t * (2 * (|f base| + 1)) = f p := div_mul_cancel₀ _ (by positivity)
      have hu : p + t • base ∈ strictBiasRegion A := by
        refine ⟨d, z, ?_, ?_⟩
        · intro i
          change (∑ k, z i k ^ 2) < (∑ k, z i k ^ 2) + t * 1
          linarith only [ht]
        · change p.2 + t * (-1) < p.2
          linarith only [ht]
      have hz := hf0 hu
      rw [map_add, map_smul, smul_eq_mul] at hz
      have htlo := mul_le_mul_of_nonneg_left (neg_abs_le (f base)) ht.le
      nlinarith only [htlo, hz, htvalue, ht, hp]
    have hscalar (x : U → ℝ) (y : V → ℝ) :
        2 * scalarBias A x y ≤ ∑ i, w i * (Sum.elim x y i) ^ 2 := by
      have h := hboundary 1 (fun i _ => Sum.elim x y i)
      simp only [vectorBias, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr] at h
      change f ((fun i => (Sum.elim x y i) ^ 2), 2 * scalarBias A x y) ≤ 0 at h
      rw [hform, hcoeff] at h
      exact (mul_le_mul_iff_right₀ hslope).mp (by linarith only [h])
    intro x y
    rcases le_total (scalarBias A x y) 0 with h | h
    · rw [abs_of_nonpos h]
      have hn := hscalar (fun u => -x u) y
      have hneg : scalarBias A (fun u => -x u) y = -scalarBias A x y := by
        simp only [scalarBias, neg_mul, mul_neg, Finset.sum_neg_distrib]
      rw [hneg] at hn
      have hsq (i : U ⊕ V) : (Sum.elim (fun u => -x u) y i) ^ 2 =
          (Sum.elim x y i) ^ 2 := by cases i <;> simp
      simpa only [hsq] using hn
    · rw [abs_of_nonneg h]
      exact hscalar x y

end
end
end QuantumMachineLearning.Papers.MassiveData26
