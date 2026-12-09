import QuantumMachineLearning.QuantumParameterGeneration.TranslatedCenterTV

/-! Independent full-type consumers and a two-sign dyadic L=1 radius. -/
set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

example {α I : Type*} [Fintype α] [Fintype I] (P : α → ℝ)
    (Q : I → α → ℝ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ x, |P x - ∑ i, w i * Q i x|) / 2 ≤ ∑ i, w i * ((∑ x, |P x - Q i x|) / 2) :=
  productTargetTV_weighted_center P Q w hw hs

example {α β : Type*} [Fintype α] [Fintype β] (P Q : α × β → ℝ) :
    (∑ x, |(∑ y, P (x,y)) - ∑ y, Q (x,y)|) / 2 ≤ (∑ z, |P z - Q z|) / 2 :=
  productTargetTV_marginal_le P Q

example {G : Type*} [AddCommGroup G] [Fintype G] (P C : G → ℝ) (r : ℝ)
    (hC : ∑ x, C x = 1) (hball : ∀ g : G, (∑ x, |P (x-g) - C x|) / 2 ≤ r) :
    (∑ x, |P x - (Fintype.card G : ℝ)⁻¹|) / 2 ≤ r :=
  productTargetTV_uniform_le_of_translates P C r hC hball

example {G Y X : Type*} [AddCommGroup G] [Fintype G] [Fintype Y] [Fintype X]
    (e : X ≃ G × Y) (P : G → ℝ) (R : Y → ℝ)
    (hR : ∀ y, 0 ≤ R y) (hs : ∑ y, R y = 1) (g : G) :
    (∑ x : X, |P ((e x).1-g) * R (e x).2 - (Fintype.card G : ℝ)⁻¹ * R (e x).2|)/2 =
      (∑ z : G, |P z - (Fintype.card G : ℝ)⁻¹|)/2 :=
  productTargetTV_uniform_translate_attains e P R hR hs g

example {G Y X I : Type*} [AddCommGroup G] [Fintype G] [Fintype Y] [Fintype X]
    (e : X ≃ G × Y) (P : I → G → ℝ) (R : Y → ℝ)
    (hR : ∀ y, 0 ≤ R y) (hs : ∑ y, R y = 1) (r : ℝ) :
    (∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧ (∑ x, W x = 1) ∧
      ∀ i g, (∑ x : X, |P i ((e x).1-g) * R (e x).2 - W x|)/2 ≤ r) ↔
    ∀ i, (∑ z : G, |P i z - (Fintype.card G : ℝ)⁻¹|)/2 ≤ r :=
  productTargetTV_translate_radius_iff e P R hR hs r

-- General binary cube with a supplied one-record factorization; the law's
-- center has informative mass exactly 1/2^m at every sign configuration.
example {X Y I : Type*} [Fintype X] [Fintype Y] (m : ℕ)
    (e : X ≃ (Fin m → ZMod 2) × Y) (P : I → (Fin m → ZMod 2) → ℝ)
    (R : Y → ℝ) (hR : ∀ y, 0 ≤ R y) (hs : ∑ y, R y = 1) (r : ℝ) :
    (∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧ (∑ x, W x = 1) ∧
      ∀ i g, (∑ x : X, |P i ((e x).1-g) * R (e x).2 - W x|)/2 ≤ r) ↔
    ∀ i, (∑ z : Fin m → ZMod 2, |P i z - (2^m : ℝ)⁻¹|)/2 ≤ r := by
  simpa [productTargetTV, Fintype.card_pi] using
    productTargetTV_translate_radius_iff e P R hR hs r

private noncomputable def twoCoinMass (x : Fin 2 × Fin 2) : ℝ :=
  (if x.1=0 then 5/8 else 3/8) * (if x.2=0 then 5/8 else 3/8)

private theorem twoCoinValue :
    productTargetTV twoCoinMass (fun _ => (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹) = 9/64 := by
  norm_num [productTargetTV, twoCoinMass, Fintype.sum_prod_type, Fin.sum_univ_two]

-- m=2, theta=1/4, p=5/8. Nuisance correlations in a competitor are allowed.
-- This iff covers the closed endpoint 9/64 and excludes every smaller radius.
example {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ (Fin 2 × Fin 2) × Y) (R : Y → ℝ) (hR : ∀ y, 0 ≤ R y)
    (hs : ∑ y, R y = 1) (r : ℝ) :
    (∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧ (∑ x, W x = 1) ∧
      ∀ g, (∑ x : X, |twoCoinMass ((e x).1-g) * R (e x).2 - W x|)/2 ≤ r) ↔ (9:ℝ)/64 ≤ r := by
  have h := productTargetTV_translate_radius_iff e (fun _ : Unit => twoCoinMass) R hR hs r
  have hv : productTargetTV twoCoinMass
      (fun _ : Fin 2 × Fin 2 => (Fintype.card (Fin 2 × Fin 2) : ℝ)⁻¹) = 9 / 64 :=
    twoCoinValue
  rw [hv] at h
  simpa [productTargetTV, forall_const] using h

-- With no bias the informative law is itself uniform; no positive separation
-- remains even if the record alphabet contains arbitrarily many nuisance atoms.
example {G Y X : Type*} [AddCommGroup G] [Fintype G] [Fintype Y] [Fintype X]
    (e : X ≃ G × Y) (R : Y → ℝ) (hR : ∀ y, 0 ≤ R y) (hs : ∑ y, R y = 1) :
    ∃ W : X → ℝ, (∀ x, 0 ≤ W x) ∧ (∑ x, W x = 1) ∧
        ∀ g : G, productTargetTV (fun x => (fun _ : G => (Fintype.card G : ℝ)⁻¹) ((e x).1-g) * R (e x).2) W ≤ 0 := by
  have hh := (productTargetTV_translate_radius_iff e
    (fun (_ : Unit) (_ : G) => (Fintype.card G : ℝ)⁻¹) R hR hs 0).mpr (by
      intro _
      simp [productTargetTV])
  simpa only [forall_const] using hh

#print axioms productTargetTV_weighted_center
#print axioms productTargetTV_marginal_le
#print axioms productTargetTV_uniform_le_of_translates
#print axioms productTargetTV_uniform_translate_attains
#print axioms productTargetTV_translate_radius_iff

end Qatlib.QuantumParameterGeneration
