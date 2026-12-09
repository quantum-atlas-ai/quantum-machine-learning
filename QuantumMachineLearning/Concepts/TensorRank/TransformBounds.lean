module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Tactic

/-!
Coefficient-matrix rank bounds and the rank cost of a finite sum of local left/right transforms. The physical Schmidt decomposition and gate-to-operator decomposition are separate obligations.

Preserved from qpg-23 `74eefc930c2f06d59e22d2620990ccdcc4c2856f`, `OPEN-QUESTIONS/quantum-parameter-generation/experiments/qk-lean/L4_Schmidt.lean`.
Historical finite checks and scalar identities retain their original mathematical scope.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumMachineLearning.Concepts.TensorRank.TransformBounds

open Matrix Module

universe u v
variable {α : Type u} {β : Type v}

/-- The rank of the bipartite coefficient matrix; no physical Schmidt theorem is implicit. -/
noncomputable def schmidtRank (v : α × β → ℂ) [_finiteA : Fintype α] [Fintype β] : ℕ :=
  (Matrix.of fun (a : α) (b : β) => v (a, b)).rank

/-! ### L-SR：Schmidt 秩 ≤ min(|A|,|B|) -/

/-- The coefficient-matrix rank is bounded by either finite coordinate dimension. -/
theorem schmidtRank_le_min_card (v : α × β → ℂ) [Fintype α] [Fintype β] :
    schmidtRank v ≤ min (Fintype.card α) (Fintype.card β) :=
  le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)

/-- The coefficient-matrix rank for two qubit registers is at most two to the smaller register size. -/
theorem schmidtRank_le_two_pow_min {a b : ℕ}
    (v : (Fin a → Fin 2) × (Fin b → Fin 2) → ℂ) :
    schmidtRank v ≤ 2 ^ min a b := by
  have hα : Fintype.card (Fin a → Fin 2) = 2 ^ a := by simp [Fintype.card_pi]
  have hβ : Fintype.card (Fin b → Fin 2) = 2 ^ b := by simp [Fintype.card_pi]
  have h := schmidtRank_le_min_card v
  rw [hα, hβ] at h
  refine le_trans h ?_
  rcases Nat.le_total a b with hab | hab
  · rw [Nat.min_eq_left hab]
    exact Nat.min_le_left (2 ^ a) (2 ^ b)
  · rw [Nat.min_eq_right hab]
    exact Nat.min_le_right (2 ^ a) (2 ^ b)

/-! ### L-GATE：跨割门计数的秩乘法界 -/

section LGate

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The dimension of the sum of two finite-dimensional subspaces is subadditive. -/
lemma finrank_sup_le_of_coprod (p q : Submodule ℂ (m → ℂ)) :
    finrank ℂ ↥(p ⊔ q) ≤ finrank ℂ ↥p + finrank ℂ ↥q := by
  have hrange : LinearMap.range
      (LinearMap.coprod (Submodule.subtype p) (Submodule.subtype q)) = p ⊔ q := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  calc finrank ℂ ↥(p ⊔ q)
      = finrank ℂ (LinearMap.range
          (LinearMap.coprod (Submodule.subtype p) (Submodule.subtype q))) := by rw [hrange]
    _ ≤ finrank ℂ (↥p × ↥q) := LinearMap.finrank_range_le _
    _ = finrank ℂ ↥p + finrank ℂ ↥q := finrank_prod

/-- The rank of a sum of two finite complex matrices is subadditive. -/
lemma rank_add_le (P Q : Matrix m n ℂ) : (P + Q).rank ≤ P.rank + Q.rank := by
  classical
  calc (P + Q).rank
      = finrank ℂ (LinearMap.range (P + Q).mulVecLin) := rfl
    _ ≤ finrank ℂ ↥(LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin) := by
        have hle : LinearMap.range (P + Q).mulVecLin ≤
            LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
          rw [show (P + Q).mulVecLin = P.mulVecLin + Q.mulVecLin by
            ext x; simp [Matrix.mulVecLin]]
          exact LinearMap.range_add_le _ _
        exact Submodule.finrank_mono hle
    _ ≤ finrank ℂ ↥(LinearMap.range P.mulVecLin)
        + finrank ℂ ↥(LinearMap.range Q.mulVecLin) := finrank_sup_le_of_coprod _ _

/-- Left and right multiplication do not increase the middle matrix rank. -/
lemma rank_transform_le (X : Matrix m m ℂ) (M : Matrix m n ℂ) (Y : Matrix n n ℂ) :
    (X * M * Yᵀ).rank ≤ M.rank :=
  le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)

/-- A finite sum of local matrix transforms increases rank by at most the number of terms. -/
theorem rank_sum_transform_finset_le {ι : Type*} (A : ι → Matrix m m ℂ)
    (B : ι → Matrix n n ℂ) (M : Matrix m n ℂ) (s : Finset ι) :
    (∑ k ∈ s, A k * M * (B k)ᵀ).rank ≤ s.card * M.rank := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    have h1 := rank_add_le (A k * M * (B k)ᵀ) (∑ j ∈ s, A j * M * (B j)ᵀ)
    have h2 := rank_transform_le (A k) M (B k)
    have h3 := (h1).trans (add_le_add h2 ih)
    rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk]
    exact h3.trans (le_of_eq (by ring))

/-- The sum over a finite index type increases rank by at most its cardinality. -/
theorem rank_sum_transform_le {ι : Type*} [Fintype ι] (A : ι → Matrix m m ℂ)
    (B : ι → Matrix n n ℂ) (M : Matrix m n ℂ) :
    (∑ k, A k * M * (B k)ᵀ).rank ≤ Fintype.card ι * M.rank := by
  have h := rank_sum_transform_finset_le A B M Finset.univ
  rwa [Finset.card_univ] at h

end LGate

-- R141-C1：公理闭包自证（编译即输出；与 LEAN-FORMAL-STATEMENTS 声明一致）
#print axioms schmidtRank_le_min_card
#print axioms schmidtRank_le_two_pow_min
#print axioms rank_sum_transform_finset_le
#print axioms rank_sum_transform_le
#print axioms rank_add_le

end QuantumMachineLearning.Concepts.TensorRank.TransformBounds
