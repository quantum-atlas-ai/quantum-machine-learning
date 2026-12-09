module

public import QuantumMachineLearning.Papers.MassiveData26.WeightedDiscrepancy
public import Qatlib.Foundations.BooleanFourier.Hypercontract.FourthMoment
import Mathlib.Tactic.FieldSimp

/-!

# Finite Grothendieck comparison for rectangle discrepancy

The vector bias of a real matrix is bounded by sixteen times its
bias on scalar inputs in the unit box. Combined with the four-quadrant
decomposition of the scalar inputs, this gives a factor of 64 from
rectangle discrepancy. The proof uses uniform signs, a fourth-moment
bound, and truncation, so all averaging is over finite types.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.Hypercontract (fourthMoment_le)
open Qatlib.Foundations.BooleanFourier.KwiseMoments (DegreeAtMost)

noncomputable section
@[expose] public section

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Rectangular sums, without the usual alphabet-size normalization. -/
def HasRectangleBound (A : U → V → ℝ) (K : ℝ) : Prop :=
  ∀ R : Finset U, ∀ C : Finset V, |∑ u ∈ R, ∑ v ∈ C, A u v| ≤ K

/-- Weighted correlations of independent scalar inputs. -/
def scalarBias (A : U → V → ℝ) (x : U → ℝ) (y : V → ℝ) : ℝ :=
  ∑ u, ∑ v, A u v * (x u * y v)

/-- Weighted correlations of real vector inputs. -/
def vectorBias {I : Type*} [Fintype I] (A : U → V → ℝ) (x : U → I → ℝ) (y : V → I → ℝ) : ℝ :=
  ∑ u, ∑ v, A u v * ∑ i, x u i * y v i

/-- A dimension-independent bound on vector bias over Euclidean unit balls. -/
def HasUnitVectorBiasBound (A : U → V → ℝ) (K : ℝ) : Prop :=
  ∀ (d : ℕ) (x : U → Fin d → ℝ) (y : V → Fin d → ℝ),
    (∀ u, ∑ i, x u i ^ 2 ≤ 1) → (∀ v, ∑ i, y v i ^ 2 ≤ 1) → |vectorBias A x y| ≤ K

/-- A bound on all rectangle sums controls the signed unit box by
decomposing each scalar input into positive and negative parts. -/
theorem scalarBias_le_four_rectangle (A : U → V → ℝ) {K : ℝ}
    (hK : HasRectangleBound A K) (x : U → ℝ) (y : V → ℝ)
    (hx : ∀ u, |x u| ≤ 1) (hy : ∀ v, |y v| ≤ 1) :
    |scalarBias A x y| ≤ 4 * K := by
  let p (u : U) := max (x u) 0
  let m (u : U) := max (-x u) 0
  let q (v : V) := max (y v) 0
  let n (v : V) := max (-y v) 0
  have hpos {z : ℝ} (h : |z| ≤ 1) : 0 ≤ max z 0 ∧ max z 0 ≤ 1 :=
    ⟨le_max_right _ _, max_le (abs_le.mp h).2 zero_le_one⟩
  have hneg {z : ℝ} (h : |z| ≤ 1) : 0 ≤ max (-z) 0 ∧ max (-z) 0 ≤ 1 :=
    hpos (by simpa only [abs_neg] using h)
  have he (p' : U → ℝ) (q' : V → ℝ)
      (hp : ∀ u, 0 ≤ p' u ∧ p' u ≤ 1) (hq : ∀ v, 0 ≤ q' v ∧ q' v ≤ 1) :
      |scalarBias A p' q'| ≤ K := by
    have h := weightedRectangle_bias_le A K hK p' q' 1 1 zero_le_one zero_le_one
      (fun u => (hp u).1) (fun u => (hp u).2) (fun v => (hq v).1) (fun v => (hq v).2)
    unfold scalarBias
    simp only [Finset.mul_sum, one_mul] at h
    have he' (u : U) (v : V) : A u v * (p' u * q' v) = p' u * (q' v * A u v) := by ring
    simpa only [he'] using h
  have hx' (u : U) : x u = p u - m u := by
    dsimp only [p, m]
    by_cases h : 0 ≤ x u
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h)), zero_sub, neg_neg]
  have hy' (v : V) : y v = q v - n v := by
    dsimp only [q, n]
    by_cases h : 0 ≤ y v
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (neg_nonneg.mpr (le_of_not_ge h)), zero_sub, neg_neg]
  have hid : scalarBias A x y =
      scalarBias A p q - scalarBias A p n - scalarBias A m q + scalarBias A m n := by
    unfold scalarBias
    have h (u : U) (v : V) : A u v * (x u * y v) =
        A u v * (p u * q v) - A u v * (p u * n v) -
          A u v * (m u * q v) + A u v * (m u * n v) := by
      rw [hx' u, hy' v]
      ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hid]
  have h₁ := abs_le.mp (he p q (fun i => hpos (hx i)) (fun i => hpos (hy i)))
  have h₂ := abs_le.mp (he p n (fun i => hpos (hx i)) (fun i => hneg (hy i)))
  have h₃ := abs_le.mp (he m q (fun i => hneg (hx i)) (fun i => hpos (hy i)))
  have h₄ := abs_le.mp (he m n (fun i => hneg (hx i)) (fun i => hneg (hy i)))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A dimension-free bias bound applies to vectors indexed by any finite type. -/
theorem HasUnitVectorBiasBound.of_finite {A : U → V → ℝ} {K : ℝ}
    (h : HasUnitVectorBiasBound A K) {I : Type*} [Fintype I]
    (x : U → I → ℝ) (y : V → I → ℝ)
    (hx : ∀ u, ∑ i, x u i ^ 2 ≤ 1) (hy : ∀ v, ∑ i, y v i ^ 2 ≤ 1) :
    |vectorBias A x y| ≤ K := by
  let e := (Fintype.equivFin I).symm
  have hsum (f : I → ℝ) : (∑ i, f (e i)) = ∑ i, f i := e.sum_comp f
  have hb := h _ (fun u i => x u (e i)) (fun v i => y v (e i))
    (fun u => (hsum (fun i => x u i ^ 2)).trans_le (hx u))
    (fun v => (hsum (fun i => y v i ^ 2)).trans_le (hy v))
  have hdot (u : U) (v : V) :
      (∑ i, x u (e i) * y v (e i)) = ∑ i, x u i * y v i :=
    hsum (fun i => x u i * y v i)
  simpa only [vectorBias, hdot] using hb

private def linearCube {I : Type*} [Fintype I] (a : I → ℝ) (s : SignCube I) : ℝ :=
  ∑ i, a i * character {i} s

private theorem linearCube_degree {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℝ) :
    DegreeAtMost (linearCube a) 1 := by
  intro s hs
  unfold coefficient linearCube
  simp only [Finset.sum_mul, mul_assoc, uniformMean_sum_mul, character_orthogonality]
  apply Finset.sum_eq_zero
  intro i _
  have hi : ({i} : Finset I) ≠ s := by
    intro he
    rw [← he, Finset.card_singleton] at hs
    omega
  simp only [hi, ite_false, mul_zero]

private theorem linearCube_inner {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ) :
    uniformMean (fun s => linearCube a s * linearCube b s) = ∑ i, a i * b i := by
  have hp (s : SignCube I) : linearCube a s * linearCube b s =
      ∑ i, a i * ∑ j, b j * (character {i} s * character {j} s) := by
    unfold linearCube
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [hp, uniformMean_sum_mul, character_orthogonality, Finset.singleton_inj, mul_ite,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem linearCube_sq {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℝ) :
    uniformMean (fun s => linearCube a s ^ 2) = ∑ i, a i ^ 2 := by
  simpa only [pow_two] using linearCube_inner a a

private def clip (z : ℝ) : ℝ := max (-(9 / 4 : ℝ)) (min (9 / 4) z)

private theorem clip_abs_le (z : ℝ) : |clip z| ≤ 9 / 4 := by
  unfold clip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_sq_le (z : ℝ) : clip z ^ 2 ≤ z ^ 2 := by
  unfold clip
  by_cases h₁ : z ≤ -(9 / 4 : ℝ)
  · rw [min_eq_right (by linarith), max_eq_left h₁]
    nlinarith [mul_nonneg (show 0 ≤ -(9 / 4 : ℝ) - z by linarith)
      (show 0 ≤ (9 / 4 : ℝ) - z by linarith)]
  · by_cases h₂ : (9 / 4 : ℝ) ≤ z
    · rw [min_eq_left h₂, max_eq_right (by norm_num)]
      nlinarith [mul_nonneg (show 0 ≤ z - (9 / 4 : ℝ) by linarith)
        (show 0 ≤ z + (9 / 4 : ℝ) by linarith)]
    · rw [min_eq_right (le_of_not_ge h₂), max_eq_right (le_of_not_ge h₁)]

private theorem clip_error_sq_le (z : ℝ) : (z - clip z) ^ 2 ≤ z ^ 4 / 81 := by
  unfold clip
  by_cases h₁ : z ≤ -(9 / 4 : ℝ)
  · rw [min_eq_right (by linarith), max_eq_left h₁]
    have h : -(z - -(9 / 4 : ℝ)) ≤ z ^ 2 / 9 := by nlinarith [sq_nonneg (z + 9 / 2)]
    have hsq := (sq_le_sq₀ (by linarith : 0 ≤ -(z - -(9 / 4 : ℝ))) (by positivity)).2 h
    calc
      _ = (-(z - -(9 / 4 : ℝ))) ^ 2 := by ring
      _ ≤ (z ^ 2 / 9) ^ 2 := hsq
      _ = _ := by ring
  · by_cases h₂ : (9 / 4 : ℝ) ≤ z
    · rw [min_eq_left h₂, max_eq_right (by norm_num)]
      have h : z - 9 / 4 ≤ z ^ 2 / 9 := by nlinarith [sq_nonneg (z - 9 / 2)]
      have hsq := (sq_le_sq₀ (sub_nonneg.mpr h₂) (by positivity)).2 h
      calc
        _ ≤ (z ^ 2 / 9) ^ 2 := hsq
        _ = _ := by ring
    · rw [min_eq_right (le_of_not_ge h₂), max_eq_right (le_of_not_ge h₁), sub_self, zero_pow (by decide)]
      exact div_nonneg (by positivity) (by norm_num)

private theorem uniformMean_mono {X : Type*} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

private theorem uniformMean_clip_error_le {I : Type*} [Fintype I] [DecidableEq I] (a : I → ℝ)
    (ha : ∑ i, a i ^ 2 ≤ 1) :
    uniformMean (fun s => (linearCube a s - clip (linearCube a s)) ^ 2) ≤ 1 / 9 := by
  have h₄ := fourthMoment_le (linearCube a) (linearCube_degree a)
  rw [linearCube_sq] at h₄
  norm_num at h₄
  have hsum₀ : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum₂ : (∑ i, a i ^ 2) ^ 2 ≤ (1 : ℝ) := by
    simpa only [one_pow] using pow_le_pow_left₀ hsum₀ ha 2
  have h₄' : uniformMean (fun s => linearCube a s ^ 4) ≤ 9 := h₄.trans (by linarith)
  calc
    _ ≤ uniformMean (fun s => linearCube a s ^ 4 / 81) :=
      uniformMean_mono (fun s => clip_error_sq_le (linearCube a s))
    _ = uniformMean (fun s => linearCube a s ^ 4) / 81 := by
      simp only [uniformMean, Finset.sum_div, div_div, mul_comm]
    _ ≤ _ := by linarith

private theorem mean_scalarBias {X : Type*} [Fintype X]
    (A : U → V → ℝ) (x : U → X → ℝ) (y : V → X → ℝ) :
    uniformMean (fun i => scalarBias A (fun u => x u i) (fun v => y v i)) =
      ∑ u, ∑ v, A u v * uniformMean (fun i => x u i * y v i) := by
  have hu := uniformMean_sum_mul (fun _ : U => (1 : ℝ))
    (fun u i => ∑ v, A u v * (x u i * y v i))
  simp only [one_mul] at hu
  unfold scalarBias
  rw [hu]
  simp only [uniformMean_sum_mul]

private theorem mean_scalarBias_le_of_mean_sq {X : Type*} [Fintype X] [Nonempty X]
    {A : U → V → ℝ} {K : ℝ} (hK : HasUnitVectorBiasBound A K)
    (x : U → X → ℝ) (y : V → X → ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : ∀ u, uniformMean (fun i => x u i ^ 2) ≤ r ^ 2)
    (hy : ∀ v, uniformMean (fun i => y v i ^ 2) ≤ s ^ 2) :
    |uniformMean (fun i => scalarBias A (fun u => x u i) (fun v => y v i))| ≤ r * s * K := by
  let size : ℝ := Fintype.card X
  let root := Real.sqrt size
  have hsize : 0 < size := by
    change (0 : ℝ) < Fintype.card X
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card X)
  have hroot : 0 < root := Real.sqrt_pos.2 hsize
  have hroot_sq : root ^ 2 = size := Real.sq_sqrt hsize.le
  let x' (u : U) (i : X) := x u i / (r * root)
  let y' (v : V) (i : X) := y v i / (s * root)
  have hsquare (f : X → ℝ) (t : ℝ) :
      (∑ i, (f i / (t * root)) ^ 2) = uniformMean (fun i => f i ^ 2) / t ^ 2 := by
    simp only [uniformMean, div_pow, mul_pow, hroot_sq, Finset.sum_div, div_div]
    rw [mul_comm size]
  have h := hK.of_finite x' y'
    (fun u => (hsquare (x u) r).trans_le ((div_le_one (sq_pos_of_pos hr)).2 (hx u)))
    (fun v => (hsquare (y v) s).trans_le ((div_le_one (sq_pos_of_pos hs)).2 (hy v)))
  have hprod (u : U) (v : V) :
      (r * s) * ∑ i, x' u i * y' v i = uniformMean (fun i => x u i * y v i) := by
    rw [Finset.mul_sum, uniformMean, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have hden : (r * root) * (s * root) = (r * s) * size := by
      rw [← hroot_sq]
      ring
    rw [show x' u i * y' v i = (x u i * y v i) / ((r * root) * (s * root)) by
      simp only [x', y', div_mul_div_comm], hden]
    field_simp [hr.ne', hs.ne', hsize.ne']
    rfl
  have hmean : uniformMean (fun i => scalarBias A (fun u => x u i) (fun v => y v i)) =
      (r * s) * vectorBias A x' y' := by
    rw [mean_scalarBias, vectorBias, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    rw [← hprod, mul_left_comm]
  rw [hmean, abs_mul, abs_of_pos (mul_pos hr hs)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg hr.le hs.le)

private theorem mean_scalarBias_clip_le {X : Type*} [Fintype X] [Nonempty X]
    (A : U → V → ℝ) {B : ℝ}
    (hB : ∀ (x : U → ℝ) (y : V → ℝ), (∀ u, |x u| ≤ 1) → (∀ v, |y v| ≤ 1) →
      |scalarBias A x y| ≤ B)
    (x : U → X → ℝ) (y : V → X → ℝ) :
    |uniformMean (fun i => scalarBias A (fun u => clip (x u i)) (fun v => clip (y v i)))| ≤
      (81 / 16) * B := by
  have hpoint (i : X) :
      |scalarBias A (fun u => clip (x u i)) (fun v => clip (y v i))| ≤ (81 / 16) * B := by
    have he : scalarBias A (fun u => clip (x u i)) (fun v => clip (y v i)) =
        (81 / 16) * scalarBias A (fun u => clip (x u i) / (9 / 4)) (fun v => clip (y v i) / (9 / 4)) := by
      simp only [scalarBias, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    have hn (z : ℝ) : |clip z / (9 / 4)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
      exact (div_le_one (by norm_num)).2 (clip_abs_le z)
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 81 / 16)]
    exact mul_le_mul_of_nonneg_left (hB _ _ (fun u => hn _) (fun v => hn _)) (by norm_num)
  have hconst (a : ℝ) : uniformMean (fun _ : X => a) = a := by
    have hsize : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [uniformMean, nsmul_eq_mul, hsize]
  refine abs_le.mpr ⟨?_, ?_⟩
  · rw [← hconst (-(81 / 16 * B))]
    exact uniformMean_mono (fun i => (abs_le.mp (hpoint i)).1)
  · rw [← hconst (81 / 16 * B)]
    exact uniformMean_mono (fun i => (abs_le.mp (hpoint i)).2)

private theorem vectorBias_le_sum_abs (A : U → V → ℝ) :
    HasUnitVectorBiasBound A (∑ u, ∑ v, |A u v|) := by
  intro d x y hx hy
  have hdot (u : U) (v : V) : |∑ i, x u i * y v i| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, one_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x u) (y v)).trans
      (by simpa only [one_mul] using
        mul_le_mul (hx u) (hy v) (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  unfold vectorBias
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hdot u v)

/-- The finite Grothendieck inequality with an explicit constant. A
scalar bound on the unit box controls unit vectors in every finite dimension. -/
theorem unitVectorBias_le_scalar (A : U → V → ℝ) {B : ℝ}
    (hB : ∀ (x : U → ℝ) (y : V → ℝ), (∀ u, |x u| ≤ 1) → (∀ v, |y v| ≤ 1) →
      |scalarBias A x y| ≤ B) :
    HasUnitVectorBiasBound A ((243 / 16) * B) := by
  let bounds := {K : ℝ | HasUnitVectorBiasBound A K}
  let best := sInf bounds
  have hne : bounds.Nonempty := ⟨_, vectorBias_le_sum_abs A⟩
  have hnonneg {K : ℝ} (h : HasUnitVectorBiasBound A K) : 0 ≤ K :=
    (abs_nonneg _).trans (h 0 (fun _ _ => 0) (fun _ _ => 0) (by simp) (by simp))
  have hbounded : BddBelow bounds := ⟨0, fun _ h => hnonneg h⟩
  have hbest : HasUnitVectorBiasBound A best := by
    intro d x y hx hy
    exact le_csInf hne (fun K h => h d x y hx hy)
  have hbound : HasUnitVectorBiasBound A ((81 / 16) * B + best / 3 + best / 3) := by
    intro d a b ha hb
    let x (u : U) := linearCube (a u)
    let y (v : V) := linearCube (b v)
    have hm : vectorBias A a b =
        uniformMean (fun i => scalarBias A (fun u => x u i) (fun v => y v i)) := by
      rw [mean_scalarBias]
      simp only [vectorBias, x, y, linearCube_inner]
    have hx (u : U) : uniformMean (fun i => x u i ^ 2) ≤ 1 ^ 2 := by
      change uniformMean (fun i => linearCube (a u) i ^ 2) ≤ 1 ^ 2
      rw [one_pow, linearCube_sq]
      exact ha u
    have hy (v : V) : uniformMean (fun i => y v i ^ 2) ≤ 1 ^ 2 := by
      change uniformMean (fun i => linearCube (b v) i ^ 2) ≤ 1 ^ 2
      rw [one_pow, linearCube_sq]
      exact hb v
    have hclip (u : U) : uniformMean (fun i => clip (x u i) ^ 2) ≤ 1 ^ 2 :=
      (uniformMean_mono fun i => clip_sq_le (x u i)).trans (hx u)
    let C := uniformMean (fun i => scalarBias A (fun u => clip (x u i)) (fun v => clip (y v i)))
    let E := uniformMean (fun i => scalarBias A (fun u => x u i - clip (x u i)) (fun v => y v i))
    let F := uniformMean (fun i => scalarBias A (fun u => clip (x u i)) (fun v => y v i - clip (y v i)))
    have herr : vectorBias A a b = C + E + F := by
      rw [hm]
      have hpoint (i : SignCube (Fin d)) :
          scalarBias A (fun u => x u i) (fun v => y v i) =
            scalarBias A (fun u => clip (x u i)) (fun v => clip (y v i)) +
            scalarBias A (fun u => x u i - clip (x u i)) (fun v => y v i) +
            scalarBias A (fun u => clip (x u i)) (fun v => y v i - clip (y v i)) := by
        unfold scalarBias
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
      simp only [hpoint, C, E, F, uniformMean, Finset.sum_add_distrib, add_div]
    rw [herr]
    have hC := mean_scalarBias_clip_le A hB x y
    have hE := mean_scalarBias_le_of_mean_sq hbest (fun u i => x u i - clip (x u i)) y
      (r := 1 / 3) (s := 1) (by norm_num) (by norm_num)
      (fun u => by simpa only [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num] using
        uniformMean_clip_error_le (a u) (ha u)) hy
    have hF := mean_scalarBias_le_of_mean_sq hbest (fun u i => clip (x u i))
      (fun v i => y v i - clip (y v i)) (r := 1) (s := 1 / 3) (by norm_num) (by norm_num)
      hclip (fun v => by simpa only [show (1 / 3 : ℝ) ^ 2 = 1 / 9 by norm_num] using
        uniformMean_clip_error_le (b v) (hb v))
    change |C| ≤ _ at hC
    change |E| ≤ _ at hE
    change |F| ≤ _ at hF
    have hsum := (abs_add_le (C + E) F).trans
      (add_le_add (abs_add_le C E) le_rfl)
    exact hsum.trans (by linarith only [hC, hE, hF])
  have habsorb : best ≤ (81 / 16) * B + best / 3 + best / 3 := csInf_le hbounded hbound
  intro d x y hx hy
  exact (hbest d x y hx hy).trans (by linarith)

/-- The finite Grothendieck comparison rounded to constant 16. -/
theorem unitVectorBias_le_sixteen_scalar (A : U → V → ℝ) {B : ℝ}
    (hB : ∀ (x : U → ℝ) (y : V → ℝ), (∀ u, |x u| ≤ 1) → (∀ v, |y v| ≤ 1) →
      |scalarBias A x y| ≤ B) :
    HasUnitVectorBiasBound A (16 * B) := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => 0) (fun _ => 0) (by simp) (by simp))
  intro d x y hx hy
  exact (unitVectorBias_le_scalar A hB d x y hx hy).trans (by linarith)

/-- The vector bias is at most 64 times the rectangle bound, with
the constant used by Zhao et al. in Lemma E.11. -/
theorem unitVectorBias_le_sixtyFour_rectangle (A : U → V → ℝ) {K : ℝ}
    (hK : HasRectangleBound A K) : HasUnitVectorBiasBound A (64 * K) := by
  simpa only [← mul_assoc, show (16 : ℝ) * 4 = 64 by norm_num] using
    unitVectorBias_le_sixteen_scalar A (scalarBias_le_four_rectangle A hK)

end
end
end QuantumMachineLearning.Papers.MassiveData26
