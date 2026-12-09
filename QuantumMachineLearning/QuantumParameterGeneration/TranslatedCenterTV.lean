module

public import QuantumMachineLearning.QuantumParameterGeneration.ProductTargetTV

/-!
# A uniform center for finite translated laws

Average a center over the translations of a finite abelian group. Its mean is
uniform, and finite TV is convex in the center. Even if the record has a
normalized common nuisance factor, a competing center need not factor: its
informative marginal already gives the lower bound. The final equivalence
characterizes all feasible radii, without an infimum or an existence gap.

For one product-parity record the intended group is the binary sign cube;
the record equivalence and product-of-masses description are inputs.
Diagonal translations of a batch need not be transitive.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

/-- Weighted finite Jensen inequality for the second argument of half-L1. -/
theorem productTargetTV_weighted_center {α I : Type*} [Fintype α] [Fintype I]
    (P : α → ℝ) (Q : I → α → ℝ) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    productTargetTV P (fun x => ∑ i, w i * Q i x) ≤
      ∑ i, w i * productTargetTV P (Q i) := by
  have hp (x : α) : |P x - ∑ i, w i * Q i x| ≤ ∑ i, w i * |P x - Q i x| := by
    have he : P x - ∑ i, w i * Q i x = ∑ i, w i * (P x - Q i x) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    rw [he]
    simpa only [abs_mul, fun i => abs_of_nonneg (hw i)] using
      Finset.abs_sum_le_sum_abs (fun i => w i * (P x - Q i x)) Finset.univ
  have hz := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hp x)
  rw [Finset.sum_comm] at hz
  simp_rw [← Finset.mul_sum] at hz
  unfold productTargetTV
  simpa only [mul_div_assoc, Finset.sum_div] using (div_le_div_of_nonneg_right hz (by norm_num : (0:ℝ) ≤ 2))

/-- Dropping a finite coordinate cannot increase half-L1. -/
theorem productTargetTV_marginal_le {α β : Type*} [Fintype α] [Fintype β]
    (P Q : α × β → ℝ) :
    productTargetTV (fun x => ∑ y, P (x,y)) (fun x => ∑ y, Q (x,y)) ≤ productTargetTV P Q := by
  unfold productTargetTV
  rw [Fintype.sum_prod_type]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem center_reindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P Q : β → ℝ) :
    productTargetTV (fun x => P (e x)) (fun x => Q (e x)) = productTargetTV P Q :=
  congrArg (fun z : ℝ => z/2) (e.sum_comp (fun y => |P y - Q y|))

private theorem inv_card_sum (G : Type*) [Fintype G] [Nonempty G] :
    (∑ _ : G, (Fintype.card G : ℝ)⁻¹) = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [h]

/-- If every translate of P is within r of a common mass-one competitor C,
then the uniform center is within r of P. No nonnegativity of C is needed. -/
theorem productTargetTV_uniform_le_of_translates {G : Type*} [AddCommGroup G] [Fintype G]
    (P C : G → ℝ) (r : ℝ) (hC : ∑ x, C x = 1)
    (hball : ∀ g : G, productTargetTV (fun x => P (x-g)) C ≤ r) :
    productTargetTV P (fun _ => (Fintype.card G : ℝ)⁻¹) ≤ r := by
  let u : ℝ := (Fintype.card G : ℝ)⁻¹
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have ha (x : G) : (∑ g, u * C (x+g)) = u := by
    have hi : (∑ g, C (x+g)) = ∑ g, C g := Equiv.sum_comp (Equiv.addLeft x) C
    rw [← Finset.mul_sum, hi, hC, mul_one]
  have hb (g : G) : productTargetTV P (fun x => C (x+g)) ≤ r := by
    have hh := center_reindex (Equiv.addRight g) (fun x => P (x-g)) C
    change productTargetTV (fun x => P ((x+g)-g)) (fun x => C (x+g)) = _ at hh
    simpa only [add_sub_cancel_right] using hh.le.trans (hball g)
  change productTargetTV P (fun _ => u) ≤ r
  calc
    _ = productTargetTV P (fun x => ∑ g, u * C (x+g)) := by simp_rw [ha]
    _ ≤ ∑ g, u * productTargetTV P (fun x => C (x+g)) :=
      productTargetTV_weighted_center P (fun g x => C (x+g)) (fun _ => u)
        (fun _ => hu) (inv_card_sum G)
    _ ≤ ∑ _ : G, u * r := Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hb g) hu
    _ = r := by rw [← Finset.sum_mul, show (∑ _ : G, u) = 1 from inv_card_sum G, one_mul]

/-- A uniform informative coordinate times R attains the same distance from
every translate, after any supplied bijective recoding of records. -/
theorem productTargetTV_uniform_translate_attains {G Y X : Type*}
    [AddCommGroup G] [Fintype G] [Fintype Y] [Fintype X]
    (e : X ≃ G × Y) (P : G → ℝ) (R : Y → ℝ)
    (hR : ∀ y, 0 ≤ R y) (hs : ∑ y, R y = 1) (g : G) :
    productTargetTV (fun x => P ((e x).1-g) * R (e x).2)
        (fun x => (Fintype.card G : ℝ)⁻¹ * R (e x).2) =
      productTargetTV P (fun _ => (Fintype.card G : ℝ)⁻¹) := by
  rw [productTargetTV_common_recode e (fun x => P (x-g)) (fun _ => (Fintype.card G : ℝ)⁻¹) R hR hs]
  have h := center_reindex (Equiv.addRight (-g)) P
    (fun _ => (Fintype.card G : ℝ)⁻¹)
  simpa [Equiv.addRight, sub_eq_add_neg] using h

/-- Exact radius feasibility for an arbitrary collection of translated families.
The unknown competitor W is an arbitrary normalized nonnegative law on all
record coordinates; no factorization or uniformity is imposed on it. -/
theorem productTargetTV_translate_radius_iff {G Y X I : Type*}
    [AddCommGroup G] [Fintype G] [Fintype Y] [Fintype X]
    (e : X ≃ G × Y) (P : I → G → ℝ) (R : Y → ℝ)
    (hR : ∀ y, 0 ≤ R y) (hs : ∑ y, R y = 1) (r : ℝ) :
    (∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧ (∑ x, W x = 1) ∧
      ∀ i g, productTargetTV (fun x => P i ((e x).1-g) * R (e x).2) W ≤ r) ↔
    ∀ i, productTargetTV (P i) (fun _ => (Fintype.card G : ℝ)⁻¹) ≤ r := by
  constructor
  · rintro ⟨W, _, hW, hball⟩ i
    let V : G × Y → ℝ := fun z => W (e.symm z)
    let C : G → ℝ := fun x => ∑ y, V (x,y)
    have hC : ∑ x, C x = 1 := by
      change (∑ x, ∑ y, W (e.symm (x,y))) = 1
      rw [← Fintype.sum_prod_type (fun z : G × Y => W (e.symm z)), e.symm.sum_comp W, hW]
    apply productTargetTV_uniform_le_of_translates (P i) C r hC
    intro g
    let T : G × Y → ℝ := fun z => P i (z.1-g) * R z.2
    have hm := productTargetTV_marginal_le T V
    have hc : productTargetTV T V ≤ r := by
      rw [← center_reindex e T V]
      simpa only [V, T, Equiv.symm_apply_apply] using hball i g
    simpa only [T, ← Finset.mul_sum, hs, mul_one, C] using hm.trans hc
  · intro h
    let u : ℝ := (Fintype.card G : ℝ)⁻¹
    have hu : 0 ≤ u := by dsimp [u]; positivity
    refine ⟨fun x => u * R (e x).2, fun x => mul_nonneg hu (hR _), ?_, ?_⟩
    · rw [e.sum_comp (fun z : G × Y => u * R z.2), Fintype.sum_prod_type]
      calc
        _ = ∑ _ : G, u := by
          apply Finset.sum_congr rfl
          intro x _
          change (∑ y, u * R y) = u
          rw [← Finset.mul_sum, hs, mul_one]
        _ = 1 := inv_card_sum G
    · intro i g
      exact (productTargetTV_uniform_translate_attains e (P i) R hR hs g).le.trans (h i)

end Qatlib.QuantumParameterGeneration
