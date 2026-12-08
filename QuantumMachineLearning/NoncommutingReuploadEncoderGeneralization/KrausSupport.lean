module

public import Qatlib.Foundations.MatrixAlgebra.TensorSupport
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option warningAsError true

/-!
# Supports of actual local Kraus adjoints

A trace-preserving channel fixes every observable on disjoint wires, even for
non-Hermitian Fourier coefficients. Single-wire reference channels preserve
any current support. A difference of two channels on k wires can therefore
enlarge a surviving support by at most k−1 sites.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Matrix
open scoped Classical

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Physical local Kraus family on a whole register, including the identity
on all spectators. Both local factors of each sandwich belong to the same
support algebra. Completeness is imposed on the actual register matrix. -/
public structure LocalKraus (W : Type) [Fintype W] [DecidableEq W] (G : Finset W) where
  count : ℕ
  kraus : Fin count → Matrix (W → Bool) (W → Bool) ℂ
  localOp : ∀ i, kraus i ∈ onSupport G
  localAdj : ∀ i, (kraus i).conjTranspose ∈ onSupport G
  complete : ∑ i, (kraus i).conjTranspose * kraus i = 1

/-- Pull back the observable by the actual finite Kraus sum. -/
@[expose] public noncomputable def LocalKraus.pull {G : Finset W} (K : LocalKraus W G)
    (o : Matrix (W → Bool) (W → Bool) ℂ) : Matrix (W → Bool) (W → Bool) ℂ :=
  ∑ i, (K.kraus i).conjTranspose * o * K.kraus i

/-- The observable and the Kraus support bound every individual term. -/
public theorem LocalKraus.pull_mem {G S : Finset W} (K : LocalKraus W G) {o : Matrix (W → Bool) (W → Bool) ℂ}
    (ho : o ∈ onSupport S) : K.pull o ∈ onSupport (S ∪ G) := by
  apply Subalgebra.sum_mem
  intro i _
  have hleft := support_mono (Finset.subset_union_right (s₁ := S)) (K.localAdj i)
  have hright := support_mono (Finset.subset_union_right (s₁ := S)) (K.localOp i)
  exact (onSupport (S ∪ G)).mul_mem
    ((onSupport (S ∪ G)).mul_mem hleft (support_mono Finset.subset_union_left ho)) hright

/-- If the gate misses the current support, commutation and trace
preservation make its adjoint act as the identity. -/
public theorem LocalKraus.pull_disjoint {G S : Finset W} (K : LocalKraus W G) {o : Matrix (W → Bool) (W → Bool) ℂ}
    (ho : o ∈ onSupport S) (disj : Disjoint S G) : K.pull o = o := by
  unfold LocalKraus.pull
  calc
    _ = ∑ i, ((K.kraus i).conjTranspose * K.kraus i) * o := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_assoc, (disjoint_commute disj o _ ho (K.localOp i)).eq, ← Matrix.mul_assoc]
    _ = o := by rw [← Finset.sum_mul,K.complete,one_mul]

/-- A single-wire channel preserves any existing support, whether its wire
lies inside or outside that support. Composing these maps preserves it too. -/
public theorem LocalKraus.single_preserves (j : W) (K : LocalKraus W {j}) {S : Finset W}
    {o : Matrix (W → Bool) (W → Bool) ℂ} (ho : o ∈ onSupport S) : K.pull o ∈ onSupport S := by
  by_cases h : j ∈ S
  · simpa [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr h)] using K.pull_mem ho
  · rw [K.pull_disjoint ho (Finset.disjoint_singleton_right.mpr h)]
    exact ho

/-- The difference vanishes on a disjoint input or lives on at most
k−1 additional wires when the declared local gate has at most k wires. -/
public theorem kraus_difference_support {G S : Finset W} (K P : LocalKraus W G) {k : ℕ}
    (hk : G.card ≤ k) {o : Matrix (W → Bool) (W → Bool) ℂ} (ho : o ∈ onSupport S) :
    K.pull o - P.pull o = 0 ∨
      (K.pull o - P.pull o ∈ onSupport (S ∪ G) ∧ (S ∪ G).card ≤ S.card + (k-1)) := by
  by_cases h : Disjoint S G
  · exact Or.inl (by rw [K.pull_disjoint ho h,P.pull_disjoint ho h,sub_self])
  · refine Or.inr ⟨(onSupport (S ∪ G)).sub_mem (K.pull_mem ho) (P.pull_mem ho),?_⟩
    have hi : 0 < (S ∩ G).card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp h)
    have hc := Finset.card_union_add_card_inter S G
    omega

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
