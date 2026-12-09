module

public import QuantumMachineLearning.Papers.MassiveData26.DiscrepancyDiagonalBound
public import QuantumMachineLearning.Papers.MassiveData26.BlockGadgetParity
import Mathlib.Tactic.FieldSimp

/-!

# Tensor bounds for rectangle discrepancy

A diagonal certificate turns a sign matrix into a contractive linear
map after scaling each side. The normalized maps tensor by applying
one coordinate at a time. This gives a rectangle bound for arbitrary
selected sets in the two full tensor alphabets.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

variable {U V : Type*} [Fintype U] [Fintype V]

/-- Apply the transpose of the matrix to a scalar input on its first alphabet. -/
def discrepancyAction (A : U → V → ℝ) (x : U → ℝ) (v : V) : ℝ :=
  ∑ u, A u v * x u

/-- Squared Euclidean norm contracts under the normalized action. -/
def IsDiscrepancyContraction (A : U → V → ℝ) : Prop :=
  ∀ x : U → ℝ, (∑ v, discrepancyAction A x v ^ 2) ≤ ∑ u, x u ^ 2

private theorem scalarBias_eq_action (A : U → V → ℝ) (x : U → ℝ) (y : V → ℝ) :
    scalarBias A x y = ∑ v, discrepancyAction A x v * y v := by
  unfold scalarBias discrepancyAction
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul, mul_assoc]

/-- The additive quadratic bound for a bilinear form already implies
the contraction property, by testing with the output of its action. -/
theorem IsDiscrepancyContraction.of_bias_le (A : U → V → ℝ)
    (h : ∀ (x : U → ℝ) (y : V → ℝ), 2 * |scalarBias A x y| ≤ (∑ u, x u ^ 2) + ∑ v, y v ^ 2) :
    IsDiscrepancyContraction A := by
  intro x
  have hxy := h x (discrepancyAction A x)
  rw [scalarBias_eq_action] at hxy
  simp only [← pow_two] at hxy
  linarith only [hxy, le_abs_self (∑ v, discrepancyAction A x v ^ 2)]

private theorem IsDiscrepancyContraction.reindex {R S : Type*} [Fintype R] [Fintype S]
    {A : U → V → ℝ} (h : IsDiscrepancyContraction A) (e : U ≃ R) (f : V ≃ S) :
    IsDiscrepancyContraction (fun r s => A (e.symm r) (f.symm s)) := by
  intro x
  have he (s : S) : discrepancyAction (fun r s' => A (e.symm r) (f.symm s')) x s =
      discrepancyAction A (fun u => x (e u)) (f.symm s) := by
    unfold discrepancyAction
    exact Fintype.sum_equiv e.symm _ _ (fun r => by simp only [Equiv.apply_symm_apply])
  calc
    _ = ∑ v, discrepancyAction A (fun u => x (e u)) v ^ 2 := by
      simp only [he]
      exact f.symm.sum_comp (fun v => discrepancyAction A (fun u => x (e u)) v ^ 2)
    _ ≤ ∑ u, x (e u) ^ 2 := h _
    _ = _ := e.sum_comp (fun r => x r ^ 2)

/-- The product action contracts by applying one factor at a time. -/
theorem IsDiscrepancyContraction.prod {R S : Type*} [Fintype R] [Fintype S]
    {A : U → V → ℝ} {B : R → S → ℝ} (ha : IsDiscrepancyContraction A)
    (hb : IsDiscrepancyContraction B) :
    IsDiscrepancyContraction (fun (ur : U × R) (vs : V × S) => A ur.1 vs.1 * B ur.2 vs.2) := by
  intro x
  let mid (v : V) (r : R) := discrepancyAction A (fun u => x (u, r)) v
  have hact (v : V) (s : S) :
      discrepancyAction (fun (ur : U × R) (vs : V × S) => A ur.1 vs.1 * B ur.2 vs.2) x (v, s) =
        discrepancyAction B (mid v) s := by
    simp only [discrepancyAction, mid]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    ring
  calc
    _ = ∑ v, ∑ s, discrepancyAction B (mid v) s ^ 2 := by
      rw [Fintype.sum_prod_type]
      simp only [hact]
    _ ≤ ∑ v, ∑ r, mid v r ^ 2 := Finset.sum_le_sum (fun _ _ => hb _)
    _ = ∑ r, ∑ v, mid v r ^ 2 := Finset.sum_comm
    _ ≤ ∑ r, ∑ u, x (u, r) ^ 2 := Finset.sum_le_sum (fun _ _ => ha _)
    _ = _ := by rw [Finset.sum_comm, Fintype.sum_prod_type]

/-- Every tensor power of a contraction is a contraction, including
the singleton alphabet of zero factors. -/
theorem IsDiscrepancyContraction.tensorPower {A : U → V → ℝ}
    (h : IsDiscrepancyContraction A) (m : ℕ) :
    IsDiscrepancyContraction (fun (x : Fin m → U) (y : Fin m → V) => ∏ i, A (x i) (y i)) := by
  induction m with
  | zero =>
    let : Unique (Fin 0 → U) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    let : Unique (Fin 0 → V) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    intro x
    simp [discrepancyAction]
  | succ m ih =>
    let e := Fin.consEquiv (fun _ : Fin (m + 1) => U)
    let f := Fin.consEquiv (fun _ : Fin (m + 1) => V)
    have ht := (h.prod ih).reindex e f
    change IsDiscrepancyContraction
      (fun (x : Fin (m + 1) → U) (y : Fin (m + 1) → V) =>
        A (x 0) (y 0) * ∏ i : Fin m, A (x i.succ) (y i.succ)) at ht
    simpa only [Fin.prod_univ_succ] using ht

/-- For a contraction the square of the scalar payoff is at most the
product of the input energies. -/
theorem IsDiscrepancyContraction.scalarBias_sq_le {A : U → V → ℝ}
    (h : IsDiscrepancyContraction A) (x : U → ℝ) (y : V → ℝ) :
    (scalarBias A x y) ^ 2 ≤ (∑ u, x u ^ 2) * ∑ v, y v ^ 2 := by
  rw [scalarBias_eq_action]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
    (mul_le_mul_of_nonneg_right (h x) (Finset.sum_nonneg fun _ _ => sq_nonneg _))


private theorem exists_discrepancyContraction_of_rectangle [Nonempty U] (A : U → V → ℝ) {K : ℝ}
    (hK : HasRectangleBound A K) (hk : 0 < K) :
    ∃ (w : U ⊕ V → ℝ) (B : U → V → ℝ), (∀ i, 0 < w i) ∧
      (∑ i, w i) ≤ 128 * K ∧ IsDiscrepancyContraction B ∧
        ∀ u v, A u v = (Real.sqrt (w (.inl u))) * (Real.sqrt (w (.inr v))) * B u v := by
  have hbias : HasUnitVectorBiasBound A ((243 / 4) * K) := by
    simpa only [← mul_assoc, show (243 / 16 : ℝ) * 4 = 243 / 4 by norm_num] using
      unitVectorBias_le_scalar A (scalarBias_le_four_rectangle A hK)
  obtain ⟨weight, hw₀, hw, hquad⟩ := exists_discrepancyDiagonalBound hbias
  let card : ℝ := Fintype.card (U ⊕ V)
  have hc : 0 < card := by
    change (0 : ℝ) < Fintype.card (U ⊕ V)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (U ⊕ V))
  let w (i : U ⊕ V) := weight i + K / card
  have hpos (i : U ⊕ V) : 0 < w i := add_pos_of_nonneg_of_pos (hw₀ i) (div_pos hk hc)
  let B (u : U) (v : V) := A u v / (Real.sqrt (w (.inl u)) * Real.sqrt (w (.inr v)))
  have hden (i : U ⊕ V) : 0 < Real.sqrt (w i) := Real.sqrt_pos.mpr (hpos i)
  have hA (u : U) (v : V) : A u v = Real.sqrt (w (.inl u)) * Real.sqrt (w (.inr v)) * B u v := by
    dsimp only [B]
    field_simp [(hden (.inl u)).ne', (hden (.inr v)).ne']
  refine ⟨w, B, hpos, ?_, IsDiscrepancyContraction.of_bias_le B ?_, hA⟩
  · simp only [w, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ i, weight i) + card * (K / card) ≤ 128 * K
    rw [mul_div_cancel₀ K hc.ne']
    linarith only [hw, hk]
  · intro x y
    let x' (u : U) := x u / Real.sqrt (w (.inl u))
    let y' (v : V) := y v / Real.sqrt (w (.inr v))
    have hscalar : scalarBias B x y = scalarBias A x' y' := by
      unfold scalarBias
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [B, x', y']
      ring
    rw [hscalar]
    refine (hquad x' y').trans ?_
    have hpow (i : U ⊕ V) (z : ℝ) :
        weight i * (z / Real.sqrt (w i)) ^ 2 ≤ z ^ 2 := by
      rw [div_pow, Real.sq_sqrt (hpos i).le]
      exact (mul_le_mul_of_nonneg_right
        (show weight i ≤ w i by exact le_add_of_nonneg_right (div_nonneg hk.le hc.le))
        (div_nonneg (sq_nonneg z) (hpos i).le)).trans_eq (mul_div_cancel₀ _ (hpos i).ne')
    rw [Fintype.sum_sum_type]
    exact add_le_add (Finset.sum_le_sum (fun u _ => hpow (.inl u) (x u)))
      (Finset.sum_le_sum (fun v _ => hpow (.inr v) (y v)))

private def sqrtTensorWeight {I : Type*} (p : I → ℝ) {m : ℕ} (x : Fin m → I) : ℝ :=
  ∏ i, Real.sqrt (p (x i))

private theorem sum_sqrtTensorWeight_sq {I : Type*} [Fintype I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (m : ℕ) :
    (∑ x : Fin m → I, sqrtTensorWeight p x ^ 2) = (∑ i, p i) ^ m := by
  have hpow (x : Fin m → I) : sqrtTensorWeight p x ^ 2 = ∏ i, p (x i) := by
    simp only [sqrtTensorWeight, ← Finset.prod_pow, Real.sq_sqrt (hp _)]
  simp only [hpow]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : I) => p i)]
  simp

private def restrictWeight {I : Type*} (R : Finset I) (p : I → ℝ) (i : I) : ℝ :=
  if i ∈ R then p i else 0

/-- Tensoring a real matrix with rectangle bound K costs at most
`(64 K)^m` in the unnormalized rectangle bound. The sets of full
tuples on each side can impose arbitrary internal correlations. -/
theorem hasRectangleBound_tensorPower [Nonempty U] (A : U → V → ℝ)
    {K : ℝ} (hK : HasRectangleBound A K) (m : ℕ) :
    HasRectangleBound (fun (x : Fin m → U) (y : Fin m → V) => ∏ i, A (x i) (y i)) ((64 * K) ^ m) := by
  intro R S
  have hK₀ : 0 ≤ K := by simpa using hK ∅ ∅
  rcases hK₀.eq_or_lt with hk | hk
  · have hA (u : U) (v : V) : A u v = 0 := by
      have h := hK {u} {v}
      simp only [Finset.sum_singleton, ← hk, abs_nonpos_iff] at h
      exact h
    cases m with
    | zero =>
      let : Unique (Fin 0 → U) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
      let : Unique (Fin 0 → V) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
      simp only [Fin.prod_univ_zero, Finset.sum_const, nsmul_eq_mul, mul_one, pow_zero]
      have hR : (R.card : ℝ) ≤ 1 := by
        exact_mod_cast (R.card_le_univ.trans_eq (Fintype.card_unique))
      have hS : (S.card : ℝ) ≤ 1 := by
        exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_unique))
      rw [abs_of_nonneg (by positivity)]
      simpa only [one_mul] using mul_le_mul hR hS (Nat.cast_nonneg _) zero_le_one
    | succ m => simp [hA, ← hk]
  · obtain ⟨w, B, hw₀, hw, hB, hA⟩ := exists_discrepancyContraction_of_rectangle A hK hk
    let p (u : U) := w (.inl u)
    let q (v : V) := w (.inr v)
    let L := ∑ u, p u
    let M := ∑ v, q v
    let Bt (x : Fin m → U) (y : Fin m → V) := ∏ i, B (x i) (y i)
    let a := restrictWeight R (sqrtTensorWeight p)
    let b := restrictWeight S (sqrtTensorWeight q)
    have hAm (x : Fin m → U) (y : Fin m → V) :
        (∏ i, A (x i) (y i)) = sqrtTensorWeight p x * sqrtTensorWeight q y * Bt x y := by
      simp only [sqrtTensorWeight, p, q, Bt, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl (fun i _ => hA (x i) (y i))
    have hsum : (∑ x ∈ R, ∑ y ∈ S, ∏ i, A (x i) (y i)) = scalarBias Bt a b := by
      unfold scalarBias
      have haRow (x : Fin m → U) :
          (∑ y, Bt x y * (a x * b y)) =
            if x ∈ R then ∑ y ∈ S, ∏ i, A (x i) (y i) else 0 := by
        by_cases hx : x ∈ R
        · rw [ite_eq_left hx]
          calc
            _ = ∑ y, if y ∈ S then ∏ i, A (x i) (y i) else 0 := by
              apply Finset.sum_congr rfl
              intro y _
              by_cases hy : y ∈ S
              · simp only [a, b, restrictWeight, hx, hy, ite_true, hAm]
                ring
              · simp [b, restrictWeight, hy]
            _ = _ := by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [a, restrictWeight, hx]
      simp only [haRow, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hL : (∑ x, a x ^ 2) ≤ L ^ m := by
      rw [← sum_sqrtTensorWeight_sq p (fun u => (hw₀ (.inl u)).le)]
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : x ∈ R
      · simp only [a, restrictWeight, hx, ite_true, le_refl]
      · simp only [a, restrictWeight, hx, ite_false, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact sq_nonneg _
    have hM : (∑ y, b y ^ 2) ≤ M ^ m := by
      rw [← sum_sqrtTensorWeight_sq q (fun v => (hw₀ (.inr v)).le)]
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : y ∈ S
      · simp only [b, restrictWeight, hy, ite_true, le_refl]
      · simp only [b, restrictWeight, hy, ite_false, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact sq_nonneg _
    have hLM : L + M ≤ 128 * K := by
      rw [Fintype.sum_sum_type] at hw
      exact hw
    have hL₀ : 0 ≤ L := Finset.sum_nonneg (fun u _ => (hw₀ (.inl u)).le)
    have hM₀ : 0 ≤ M := Finset.sum_nonneg (fun v _ => (hw₀ (.inr v)).le)
    have hmass : L * M ≤ (64 * K) ^ 2 := by
      calc
        _ ≤ ((L + M) / 2) ^ 2 := by nlinarith only [sq_nonneg (L - M)]
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [hLM]) 2
    rw [hsum]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    calc
      _ ≤ (∑ x, a x ^ 2) * ∑ y, b y ^ 2 := (hB.tensorPower m).scalarBias_sq_le a b
      _ ≤ L ^ m * M ^ m := mul_le_mul hL hM (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (L * M) ^ m := (mul_pow _ _ _).symm
      _ ≤ ((64 * K) ^ 2) ^ m := pow_le_pow_left₀ (mul_nonneg hL₀ hM₀) hmass m
      _ = ((64 * K) ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]

/-- The product of the same base set at every coordinate. -/
def tensorRectangleSide {I : Type*} [Fintype I] (m : ℕ) (R : Finset I) :
    Finset (Fin m → I) :=
  Finset.univ.filter (fun x => ∀ i, x i ∈ R)

private theorem sum_tensorRectangleSide_prod {I : Type*} [Fintype I] (m : ℕ)
    (R : Finset I) (f : Fin m → I → ℝ) :
    (∑ x ∈ tensorRectangleSide m R, ∏ i, f i (x i)) = ∏ i, ∑ j ∈ R, f i j := by
  unfold tensorRectangleSide
  rw [Finset.sum_filter]
  calc
    _ = ∑ x : Fin m → I, ∏ i, if x i ∈ R then f i (x i) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : ∀ i, x i ∈ R
      · rw [ite_eq_left hx]
        simp only [hx, ite_true]
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        rw [ite_eq_right hx]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    _ = ∏ i, ∑ j, if j ∈ R then f i j else 0 :=
      (Fintype.prod_sum (fun i j => if j ∈ R then f i j else 0)).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Repeating a base rectangle in every coordinate gives precisely
the power of its signed sum, hence the matching lower witness in E.11. -/
theorem rectangleSum_tensorPower_product (A : U → V → ℝ)
    (m : ℕ) (R : Finset U) (S : Finset V) :
    (∑ x ∈ tensorRectangleSide m R, ∑ y ∈ tensorRectangleSide m S, ∏ i, A (x i) (y i)) =
      (∑ u ∈ R, ∑ v ∈ S, A u v) ^ m := by
  calc
    _ = ∑ x ∈ tensorRectangleSide m R, ∏ i, ∑ v ∈ S, A (x i) v :=
      Finset.sum_congr rfl (fun x _ => sum_tensorRectangleSide_prod m S (fun i => A (x i)))
    _ = ∏ _ : Fin m, ∑ u ∈ R, ∑ v ∈ S, A u v :=
      sum_tensorRectangleSide_prod m R (fun _ u => ∑ v ∈ S, A u v)
    _ = _ := by simp

/-- The sign of the XOR of coordinatewise applications of a Boolean
gadget obeys the upper bound of Zhao et al., Lemma E.11. -/
theorem blockParity_rectangle_upper {b : ℕ} (g : BitString b → BitString b → Bool)
    {d : ℝ} (hd : RectangleDiscrepancyAtMost g d) (m : ℕ) (R S : Finset (BlockBits m b)) :
    |∑ x ∈ R, ∑ y ∈ S, xorBitSign (xorRecord (fun i => g (x i) (y i)))| ≤
      (64 * d) ^ m * ((2 : ℝ) ^ (m * b)) ^ 2 := by
  have hrect : HasRectangleBound (fun x y => xorBitSign (g x y)) (d * ((2 : ℝ) ^ b) ^ 2) :=
    fun X Y => (div_le_iff₀ (by positivity)).mp (hd X Y)
  simp only [xorBitSign_record]
  refine (hasRectangleBound_tensorPower _ hrect m R S).trans_eq ?_
  rw [← mul_assoc, mul_pow]
  congr 1
  simp only [← pow_mul]
  congr 1
  ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
