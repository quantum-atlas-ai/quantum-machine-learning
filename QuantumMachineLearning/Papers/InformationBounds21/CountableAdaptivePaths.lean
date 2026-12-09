module

public import Qatlib.Papers.NoisyLearn26.MainResults.LearningTree
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!

# Normalization of countable adaptive paths

A countable adaptive experiment chooses a normalized kernel using its ordered
past outcomes. Its finite-length path mass is the product of the kernel
weights, and the total path mass is one. The construction recovers the
existing finite learning tree by embedding its real probabilities in ENNReal.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Papers.NoisyLearn26.MainResults (LayerTree)
open scoped ENNReal

noncomputable section
@[expose] public section

/-- A full-depth adaptive kernel on a single outcome type. -/
structure CountableAdaptiveKernel (Ω : Type) (depth : ℕ) where
  weight : (i : Fin depth) → (Fin i.val → Ω) → Ω → ℝ≥0∞
  sum_one : ∀ i history, ∑' ω, weight i history ω = 1

/-- Only outcomes strictly before the indicated query enter its history. -/
def countablePathPrefix {Ω : Type} {depth : ℕ} (path : Fin depth → Ω)
    (i : Fin depth) : Fin i.val → Ω :=
  fun j => path ⟨j.val, j.isLt.trans i.isLt⟩

/-- The product of the successive conditional path weights. -/
def countablePathWeight {Ω : Type} {depth : ℕ}
    (K : CountableAdaptiveKernel Ω depth) (path : Fin depth → Ω) : ℝ≥0∞ :=
  ∏ i : Fin depth, K.weight i (countablePathPrefix path i) (path i)

/-- The remaining policy after fixing the first outcome. -/
def countableAdaptiveTail {Ω : Type} {depth : ℕ}
    (K : CountableAdaptiveKernel Ω (depth + 1)) (ω : Ω) :
    CountableAdaptiveKernel Ω depth where
  weight i past η := K.weight i.succ (Fin.cons ω past) η
  sum_one i past := K.sum_one i.succ (Fin.cons ω past)

private theorem countablePathWeight_cons {Ω : Type} {depth : ℕ}
    (K : CountableAdaptiveKernel Ω (depth + 1)) (ω : Ω) (path : Fin depth → Ω) :
    countablePathWeight K (Fin.cons ω path) =
      K.weight 0 Fin.elim0 ω * countablePathWeight (countableAdaptiveTail K ω) path := by
  unfold countablePathWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.cons_zero]
    have h : countablePathPrefix (Fin.cons ω path) 0 = Fin.elim0 := by
      funext j
      exact Fin.elim0 j
    rw [h]
  · apply Finset.prod_congr rfl
    intro i _
    have h : countablePathPrefix (Fin.cons ω path) i.succ =
        Fin.cons ω (countablePathPrefix path i) := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [Fin.cons_succ, h]
    rfl

/-- A normalized countable adaptive experiment has total leaf mass one. -/
theorem countablePathWeight_sum_one {Ω : Type} {depth : ℕ}
    (K : CountableAdaptiveKernel Ω depth) :
    ∑' path : Fin depth → Ω, countablePathWeight K path = 1 := by
  induction depth with
  | zero =>
    rw [tsum_eq_single (Fin.elim0 : Fin 0 → Ω)]
    · simp [countablePathWeight]
    · intro path hpath
      exact (hpath (funext fun i => Fin.elim0 i)).elim
  | succ depth ih =>
    calc
      _ = ∑' pair : Ω × (Fin depth → Ω), countablePathWeight K (Fin.cons pair.1 pair.2) := by
        rw [← Equiv.tsum_eq (Fin.consEquiv (fun _ : Fin (depth + 1) => Ω))]
        rfl
      _ = ∑' ω, ∑' path : Fin depth → Ω, countablePathWeight K (Fin.cons ω path) :=
        ENNReal.tsum_prod (f := fun ω path => countablePathWeight K (Fin.cons ω path))
      _ = 1 := by
        simp_rw [countablePathWeight_cons, ENNReal.tsum_mul_left, ih, mul_one]
        exact K.sum_one 0 Fin.elim0

/-- For any finite family of adaptive experiments, choose one finite outcome
alphabet whose complete paths have arbitrarily large mass in every experiment. -/
theorem countablePathWeight_common_finite_alphabet {Ω J : Type} [Finite J] {depth : ℕ}
    (K : J → CountableAdaptiveKernel Ω depth) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ S : Finset Ω, ∀ j, a < ∑ path : Fin depth → {x // x ∈ S},
      countablePathWeight (K j) (fun i => (path i).val) := by
  classical
  let _ := Fintype.ofFinite J
  have hT (j : J) : ∃ T : Finset (Fin depth → Ω), a < ∑ p ∈ T, countablePathWeight (K j) p := by
    have h := ha
    rw [← countablePathWeight_sum_one (K j), ENNReal.tsum_eq_iSup_sum] at h
    exact lt_iSup_iff.mp h
  choose T hT using hT
  let paths : Finset (Fin depth → Ω) := Finset.univ.biUnion T
  let S : Finset Ω := paths.biUnion fun path => Finset.univ.image path
  let embed : (Fin depth → {x // x ∈ S}) ↪ (Fin depth → Ω) :=
    ⟨fun p i => (p i).val, by
      intro p q hpq
      funext i
      exact Subtype.ext (congrFun hpq i)⟩
  have hsub (j : J) : T j ⊆ Finset.univ.map embed := by
    intro p hp
    apply Finset.mem_map.mpr
    refine ⟨fun i => ⟨p i, ?_⟩, Finset.mem_univ _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  refine ⟨S, fun j => (hT j).trans_le ?_⟩
  have hsum := Finset.sum_le_sum_of_subset (f := countablePathWeight (K j)) (hsub j)
  rw [Finset.sum_map] at hsum
  exact hsum

/-- Finite kernels embed by their exact nonnegative real probabilities. -/
def CountableAdaptiveKernel.ofLayerTree {Ω : Type} [Fintype Ω] {depth : ℕ}
    (T : LayerTree Ω depth) : CountableAdaptiveKernel Ω depth where
  weight i past ω := ENNReal.ofReal (T.kernel i past ω)
  sum_one i past := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun ω _ => T.kernel_nonneg i past ω),
      T.kernel_sum_one, ENNReal.ofReal_one]

/-- Finite and countable product conventions give the same ordered-path mass. -/
theorem countablePathWeight_ofLayerTree {Ω : Type} [Fintype Ω] {depth : ℕ}
    (T : LayerTree Ω depth) (path : Fin depth → Ω) :
    countablePathWeight (CountableAdaptiveKernel.ofLayerTree T) path =
      ENNReal.ofReal (T.pathProb path) := by
  unfold countablePathWeight LayerTree.pathProb
  exact (ENNReal.ofReal_prod_of_nonneg (fun i _ => T.kernel_nonneg i _ _)).symm

end
end
end QuantumMachineLearning.Papers.InformationBounds21
