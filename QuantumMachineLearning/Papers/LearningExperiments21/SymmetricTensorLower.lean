module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring

/-!

# The symmetric tensor lower bound for PCA

Chen, Cotler, Huang and Li, arXiv:2111.05881v2, Lemma 5.12.
The unnormalized sum over all tensor permutations has expectation at
least one on a product of unit vectors. This is the bound used in
equation (E15) of arXiv:2112.00778v1.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open scoped BigOperators

noncomputable section
@[expose] public section

private def pairing {X : Type*} [Fintype X] (u v : X → ℂ) : ℂ :=
  ∑ x, star (u x) * v x

private def permSum {I : Type*} {n : ℕ} (f : (Fin n → I) → ℂ) (x : Fin n → I) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), f (x ∘ σ)

private def prepend {I : Type*} {n : ℕ} (v : I → ℂ) (f : (Fin n → I) → ℂ)
    (x : Fin (n + 1) → I) : ℂ :=
  v (x 0) * f (fun j => x j.succ)

private theorem pairing_sum_left {X S : Type*} [Fintype X] [Fintype S]
    (u : S → X → ℂ) (v : X → ℂ) :
    pairing (fun x => ∑ s, u s x) v = ∑ s, pairing (u s) v := by
  simp only [pairing, star_sum, Finset.sum_mul]
  exact Finset.sum_comm

private theorem pairing_sum_right {X S : Type*} [Fintype X] [Fintype S]
    (u : X → ℂ) (v : S → X → ℂ) :
    pairing u (fun x => ∑ s, v s x) = ∑ s, pairing u (v s) := by
  simp only [pairing, Finset.mul_sum]
  exact Finset.sum_comm

private theorem pairing_self_eq {X : Type*} [Fintype X] (v : X → ℂ) :
    pairing v v = ((∑ x, Complex.normSq (v x) : ℝ) : ℂ) := by
  rw [pairing, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x _ => Complex.normSq_eq_conj_mul_self.symm

private theorem permSum_invariant {I : Type*} {n : ℕ} (f : (Fin n → I) → ℂ)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → I) :
    permSum f (x ∘ σ) = permSum f x := by
  unfold permSum
  exact Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm (Fin n) => f (x ∘ τ))

private theorem pairing_reindex_left {I : Type*} [Fintype I] {n : ℕ}
    (f g : (Fin n → I) → ℂ) (σ : Equiv.Perm (Fin n))
    (hg : ∀ x, g (x ∘ σ) = g x) :
    pairing (fun x => f (x ∘ σ)) g = pairing f g := by
  unfold pairing
  calc
    _ = ∑ x, star (f (x ∘ σ)) * g (x ∘ σ) :=
      Finset.sum_congr rfl (fun x _ => by rw [hg])
    _ = _ := Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl I))
      (fun x => star (f x) * g x)

private theorem pairing_permSum_self {I : Type*} [Fintype I] {n : ℕ}
    (f : (Fin n → I) → ℂ) :
    pairing (permSum f) (permSum f) = Fintype.card (Equiv.Perm (Fin n)) * pairing f (permSum f) := by
  change pairing (fun x => ∑ σ : Equiv.Perm (Fin n), f (x ∘ σ)) (permSum f) = _
  rw [pairing_sum_left]
  calc
    _ = ∑ _ : Equiv.Perm (Fin n), pairing f (permSum f) :=
      Finset.sum_congr rfl (fun σ _ =>
        pairing_reindex_left f (permSum f) σ (fun x => permSum_invariant f σ x))
    _ = _ := by simp [nsmul_eq_mul]

private theorem permSum_prepend {I : Type*} {n : ℕ} (v : I → ℂ)
    (f : (Fin n → I) → ℂ) (x : Fin (n + 1) → I) :
    permSum (prepend v f) x =
      ∑ p : Fin (n + 1), prepend v (permSum f) (x ∘ Equiv.swap 0 p) := by
  rw [permSum, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  simp only [prepend, Function.comp_def, Equiv.swap_apply_left, permSum, Finset.mul_sum,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]

private theorem pairing_prepend_permSum {I : Type*} [Fintype I] {n : ℕ}
    (v : I → ℂ) (f : (Fin n → I) → ℂ) :
    pairing (prepend v (permSum f)) (permSum (prepend v f)) =
      Fintype.card (Equiv.Perm (Fin n)) * pairing (prepend v f) (permSum (prepend v f)) := by
  have h (x : Fin (n + 1) → I) :
      prepend v (permSum f) x =
        ∑ σ : Equiv.Perm (Fin n), prepend v f (x ∘ Equiv.Perm.decomposeFin.symm (0, σ)) := by
    simp [prepend, permSum, Function.comp_def, Finset.mul_sum]
  rw [show prepend v (permSum f) = _ from funext h, pairing_sum_left]
  calc
    _ = ∑ _ : Equiv.Perm (Fin n), pairing (prepend v f) (permSum (prepend v f)) :=
      Finset.sum_congr rfl (fun σ _ =>
        pairing_reindex_left _ _ (Equiv.Perm.decomposeFin.symm (0, σ))
          (fun x => permSum_invariant _ _ x))
    _ = _ := by simp [nsmul_eq_mul]

private theorem pairing_prepend_self {I : Type*} [Fintype I] {n : ℕ}
    (v : I → ℂ) (f : (Fin n → I) → ℂ) :
    pairing (prepend v f) (prepend v f) = pairing v v * pairing f f := by
  unfold pairing
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => I)), Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, prepend, Fin.cons_zero, Fin.cons_succ, star_mul']
  ring

private theorem pairing_prepend_swap_nonneg {I : Type*} [Fintype I] {n : ℕ}
    (v : I → ℂ) (g : (Fin n → I) → ℂ) (i : Fin n) :
    0 ≤ (pairing (prepend v g)
      (fun x => prepend v g (x ∘ Equiv.swap 0 i.succ))).re := by
  let R := {j : Fin n // j ≠ i} → I
  let fill := (Equiv.funSplitAt i I).symm
  let toTuple : R × (I × I) ≃ (Fin (n + 1) → I) :=
    (Equiv.prodComm R (I × I)).trans ((Equiv.prodAssoc I I R).trans
      (((Equiv.refl I).prodCongr fill).trans (Fin.consEquiv (fun _ => I))))
  have hswap (r : R) (a b : I) :
      Fin.cons a (fill (b, r)) ∘ Equiv.swap 0 i.succ = Fin.cons b (fill (a, r)) := by
    have head (c : I) : fill (c, r) i = c := by simp [fill]
    have tail (c : I) (j : Fin n) (hj : j ≠ i) : fill (c, r) j = r ⟨j, hj⟩ := by
      simp [fill, hj]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [head]
    · by_cases hj : j = i
      · subst j
        simp [head]
      · have hh : j.succ ≠ i.succ := by simpa using hj
        simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hh, tail, hj]
  have hpair :
      pairing (prepend v g) (fun x => prepend v g (x ∘ Equiv.swap 0 i.succ)) =
        ∑ r : R, (∑ a, star (v a) * g (fill (a, r))) *
          star (∑ a, star (v a) * g (fill (a, r))) := by
    unfold pairing
    rw [← Equiv.sum_comp toTuple, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro r _
    rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    change star (prepend v g (Fin.cons a (fill (b, r)))) *
      prepend v g (Fin.cons a (fill (b, r)) ∘ Equiv.swap 0 i.succ) = _
    simp only [hswap, prepend, Fin.cons_zero, Fin.cons_succ, star_mul', star_star]
    ring
  rw [hpair, Complex.re_sum]
  exact Finset.sum_nonneg fun r _ => by
    change 0 ≤ ((∑ a, star (v a) * g (fill (a, r))) *
      star (∑ a, star (v a) * g (fill (a, r)))).re
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.normSq_nonneg _

private theorem pairing_permSum_prepend_ge {I : Type*} [Fintype I] {n : ℕ}
    (v : I → ℂ) (f : (Fin n → I) → ℂ) :
    (∑ x, Complex.normSq (v x)) * (pairing f (permSum f)).re ≤ (pairing (prepend v f) (permSum (prepend v f))).re := by
  let g := permSum f
  let h := prepend v g
  have hpair : pairing h (permSum (prepend v f)) =
      (∑ p : Fin (n + 1), pairing h (fun x => h (x ∘ Equiv.swap 0 p))) := by
    rw [show permSum (prepend v f) = _ from funext (permSum_prepend v f), pairing_sum_right]
  have hpos (i : Fin n) : 0 ≤ (pairing h (fun x => h (x ∘ Equiv.swap 0 i.succ))).re :=
    pairing_prepend_swap_nonneg v g i
  rw [Fin.sum_univ_succ] at hpair
  rw [Equiv.swap_self] at hpair
  change pairing h (permSum (prepend v f)) =
    pairing h h + ∑ i : Fin n, pairing h (fun x => h (x ∘ Equiv.swap 0 i.succ)) at hpair
  have hs : (pairing v v * pairing g g).re ≤ (pairing h (permSum (prepend v f))).re := by
    rw [hpair, Complex.add_re, show pairing h h = pairing v v * pairing g g from
      pairing_prepend_self v g]
    have : 0 ≤ (∑ i : Fin n, pairing h (fun x => h (x ∘ Equiv.swap 0 i.succ))).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg (fun i _ => hpos i)
    exact le_add_of_nonneg_right this
  change (pairing v v * pairing (permSum f) (permSum f)).re ≤
    (pairing (prepend v (permSum f)) (permSum (prepend v f))).re at hs
  rw [pairing_permSum_self, pairing_prepend_permSum, pairing_self_eq v] at hs
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hs
  rw [mul_left_comm] at hs
  exact le_of_mul_le_mul_left hs (Nat.cast_pos.mpr Fintype.card_pos)

/-- Coordinate form of the tensor product of the input pure states. -/
def pcaProductVector {I : Type*} {n : ℕ} (ψ : Fin n → I → ℂ) (x : Fin n → I) : ℂ :=
  ∏ i, ψ i (x i)

/-- The expectation of the unnormalized sum of tensor permutations.
The summand is the trace of the permutation times the rank-one product state. -/
def pcaTensorPermutationWeight {I : Type*} [Fintype I] {n : ℕ} (ψ : Fin n → I → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → I,
    star (pcaProductVector ψ x) * pcaProductVector ψ (x ∘ σ)

/-- The symmetric sum for a product of arbitrary pure vectors is bounded
below by the product of their squared norms. -/
theorem pca_tensor_permutation_weight_lower {I : Type*} [Fintype I] {n : ℕ}
    (ψ : Fin n → I → ℂ) :
    (∏ i, ∑ x, Complex.normSq (ψ i x)) ≤ (pcaTensorPermutationWeight ψ).re := by
  have hweight {m : ℕ} (φ : Fin m → I → ℂ) :
      pcaTensorPermutationWeight φ = pairing (pcaProductVector φ) (permSum (pcaProductVector φ)) :=
    (pairing_sum_right _ _).symm
  induction n with
  | zero =>
    simp [pcaTensorPermutationWeight, pcaProductVector]
  | succ n ih =>
    let φ (i : Fin n) := ψ i.succ
    have hφ : pcaProductVector ψ = prepend (ψ 0) (pcaProductVector φ) := by
      funext x
      exact Fin.prod_univ_succ _
    have h := ih φ
    rw [hweight] at h ⊢
    rw [hφ, Fin.prod_univ_succ]
    exact (mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)).trans
      (pairing_permSum_prepend_ge (ψ 0) (pcaProductVector φ))

/-- Chen–Cotler–Huang–Li Lemma 5.12, also Huang et al. (E15).
The bound is uniform in the number of factors and their common dimension. -/
theorem pca_tensor_permutation_lower {I : Type*} [Fintype I] {n : ℕ}
    (ψ : Fin n → I → ℂ) (hnorm : ∀ i, (∑ x, star (ψ i x) * ψ i x) = 1) :
    1 ≤ (pcaTensorPermutationWeight ψ).re := by
  have h (i : Fin n) : ∑ x, Complex.normSq (ψ i x) = 1 := by
    have hi : pairing (ψ i) (ψ i) = 1 := hnorm i
    rw [pairing_self_eq] at hi
    exact_mod_cast hi
  simpa only [h, Finset.prod_const_one] using pca_tensor_permutation_weight_lower ψ

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
