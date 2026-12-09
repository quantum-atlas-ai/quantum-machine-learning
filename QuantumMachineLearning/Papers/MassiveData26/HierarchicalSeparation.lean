module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalChronology
public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalVisibility

/-!
# Separation at a visible reference sample

A chronological product test can be split across one observed sample.
Earlier and later child blocks contribute only one side of the test.
At the shared child, conditioning on the visible parent label permits
the split to continue down to the reference leaf.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open ChronologicalBlocks (index_lt_of_child_lt index_lt_same_child_iff)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- The joint moment of a multiplicative test and an observed reference value. -/
def maskedBlockMoment {Z : Type} [Fintype Z] {N : ℕ}
    (law : FinDist (Fin N → Z)) (i : Fin N) (r : Z) (f : Fin N → Z → ℝ) : ℝ :=
  law.expect (fun w => ∏ j, if j = i ∧ w j ≠ r then 0 else f j (w j))

/-- In the reference child use the masked moment, and elsewhere use the ordinary moment. -/
def maskedChildMoment {Z : Type} [Fintype Z] {d N : ℕ}
    (law : Fin d → FinDist (Fin N → Z)) (a : Fin d × Fin N) (r : Z)
    (j : Fin d) (f : Fin N → Z → ℝ) : ℝ :=
  if j = a.1 then maskedBlockMoment (law j) a.2 r f
  else (law j).expect (fun w => ∏ k, f k (w k))

/-- Flattening the reference mask restricts it to the reference child. -/
theorem masked_child_moment_eq_flat {Z : Type} [Fintype Z] {d N : ℕ}
    (law : Fin d → FinDist (Fin N → Z)) (a : Fin d × Fin N) (r : Z) (j : Fin d)
    (f : Fin (d * N) → Z → ℝ) :
    maskedChildMoment law a r j (fun k => f (finProdFinEquiv (j, k))) =
      (law j).expect (fun w => ∏ k : Fin N,
        if finProdFinEquiv (j, k) = finProdFinEquiv a ∧ w k ≠ r then 0
        else f (finProdFinEquiv (j, k)) (w k)) := by
  have heq (k : Fin N) : finProdFinEquiv (j, k) = finProdFinEquiv a ↔
      j = a.1 ∧ k = a.2 := by
    constructor
    · intro h
      have hpair := finProdFinEquiv.injective h
      exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    · rintro ⟨h₁, h₂⟩
      exact congrArg finProdFinEquiv (Prod.ext h₁ h₂)
  by_cases h : j = a.1
  · rw [maskedChildMoment, ite_eq_left h, maskedBlockMoment]
    apply congrArg (law j).expect
    funext w
    apply Finset.prod_congr rfl
    intro k _
    have hh : finProdFinEquiv (j, k) = finProdFinEquiv a ↔ k = a.2 :=
      ⟨fun hx => ((heq k).mp hx).2, fun hk => (heq k).mpr ⟨h, hk⟩⟩
    by_cases hk : k = a.2
    · by_cases hw : w k ≠ r
      · rw [ite_eq_left ⟨hk, hw⟩, ite_eq_left ⟨hh.mpr hk, hw⟩]
      · rw [ite_eq_right (fun hc => hw hc.2), ite_eq_right (fun hc => hw hc.2)]
    · rw [ite_eq_right (fun hc => hk hc.1), ite_eq_right (fun hc => hk (hh.mp hc.1))]
  · rw [maskedChildMoment, ite_eq_right h]
    simp only [heq, h, false_and, ite_false]

/-- A product of child moments separates across the reference if its
reference child's four masked moments satisfy the separation identity. -/
theorem masked_child_product_separation {Z : Type} [Fintype Z] {d N : ℕ}
    (law : Fin d → FinDist (Fin N → Z)) (a : Fin d × Fin N) (r : Z)
    (f g : Fin (d * N) → Z → ℝ)
    (hf : ∀ j, finProdFinEquiv a ≤ j → ∀ z, f j z = 1)
    (hg : ∀ j, j < finProdFinEquiv a → ∀ z, g j z = 1)
    (ha : ∀ (F G : Fin N → Z → ℝ),
      (∀ k, a.2 ≤ k → ∀ z, F k z = 1) →
      (∀ k, k < a.2 → ∀ z, G k z = 1) →
      maskedBlockMoment (law a.1) a.2 r (fun k z => F k z * G k z) *
        maskedBlockMoment (law a.1) a.2 r (fun _ _ => 1) =
      maskedBlockMoment (law a.1) a.2 r F * maskedBlockMoment (law a.1) a.2 r G) :
    (∏ j, maskedChildMoment law a r j (fun k z =>
        f (finProdFinEquiv (j, k)) z * g (finProdFinEquiv (j, k)) z)) *
      (∏ j, maskedChildMoment law a r j (fun _ _ => 1)) =
    (∏ j, maskedChildMoment law a r j (fun k => f (finProdFinEquiv (j, k)))) *
      (∏ j, maskedChildMoment law a r j (fun k => g (finProdFinEquiv (j, k)))) := by
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  let F (k : Fin N) := f (finProdFinEquiv (j, k))
  let G (k : Fin N) := g (finProdFinEquiv (j, k))
  change maskedChildMoment law a r j (fun k z => F k z * G k z) *
      maskedChildMoment law a r j (fun _ _ => 1) =
    maskedChildMoment law a r j F * maskedChildMoment law a r j G
  rcases lt_trichotomy j a.1 with hj | hj | hj
  · have h : G = fun _ _ => 1 := by
      funext k z
      exact hg _ (index_lt_of_child_lt hj k a.2) z
    rw [h]
    simp only [mul_one]
  · subst j
    simp only [maskedChildMoment, ite_true]
    have he : (a.1, a.2) = a := Prod.eta _
    apply ha
    · intro k hk z
      apply hf _ _ z
      rw [← he]
      exact not_lt.mp fun hh => (not_lt.mpr hk) ((index_lt_same_child_iff a.1 k a.2).mp hh)
    · intro k hk z
      apply hg _ _ z
      rw [← he]
      exact (index_lt_same_child_iff a.1 k a.2).mpr hk
  · have h : F = fun _ _ => 1 := by
      funext k z
      exact hf _ (index_lt_of_child_lt hj a.2 k).le z
    rw [h]
    simp only [one_mul, mul_comm]

namespace HierarchicalSamples

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- In a readable hierarchical block, fixing the reference sample separates
any chronological multiplicative tests before and from that sample onward.
The cross-multiplied identity includes references of zero probability. -/
theorem block_masked_product_separation {scales : List ℕ} {H : HierarchicalSamples A Z scales}
    (hH : LabelsReadable H) (i : Fin scales.prod) (r : Z)
    (f g : Fin scales.prod → Z → ℝ)
    (hf : ∀ j, i ≤ j → ∀ z, f j z = 1)
    (hg : ∀ j, j < i → ∀ z, g j z = 1) :
    maskedBlockMoment H.blockLaw i r (fun j z => f j z * g j z) *
      maskedBlockMoment H.blockLaw i r (fun _ _ => 1) =
    maskedBlockMoment H.blockLaw i r f * maskedBlockMoment H.blockLaw i r g := by
  induction hH with
  | leaf p =>
    have h : f = fun _ _ => 1 := by
      funext j z
      have hij : i = j := by
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        simp only [List.prod_nil] at hi hj
        omega
      exact hf j (le_of_eq hij) z
    rw [h]
    have hone : (fun j z => (1 : ℝ) * g j z) = g := by
      funext j z
      exact one_mul _
    rw [hone]
    exact mul_comm _ _
  | @branch d tail p child read hread hc ih =>
    let e : Fin d × Fin tail.prod ≃ Fin ((d :: tail).prod) := finProdFinEquiv
    obtain ⟨a, rfl⟩ := e.surjective i
    let law : Fin d → FinDist (Fin tail.prod → Z) := fun _ => (child (read r)).blockLaw
    have hm (F : Fin ((d :: tail).prod) → Z → ℝ) :
        maskedBlockMoment (level p child : HierarchicalSamples A Z (d :: tail)).blockLaw
            (e a) r F =
          p.prob (read r) * ∏ j, maskedChildMoment law a r j
            (fun k => F (e (j, k))) := by
      refine (block_expect_product_masked_visible_parent p child read hread a r F).trans ?_
      apply congrArg (p.prob (read r) * ·)
      apply Finset.prod_congr rfl
      intro j _
      exact (masked_child_moment_eq_flat law a r j
        (show Fin (d * tail.prod) → Z → ℝ from F)).symm
    simp only [hm]
    have h := masked_child_product_separation law a r f g hf hg
      (fun F G hF hG => ih (read r) a.2 F G hF hG)
    simp only [mul_mul_mul_comm (p.prob (read r)) _ (p.prob (read r)) _]
    exact congrArg ((p.prob (read r) * p.prob (read r)) * ·) h

end HierarchicalSamples

end
end
end QuantumMachineLearning.Papers.MassiveData26
