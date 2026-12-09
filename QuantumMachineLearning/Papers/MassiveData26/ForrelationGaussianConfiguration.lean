module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianChainDerivative
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianFactorIBP
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Gaussian configuration transitions on the Forrelation chain

A row uses the supports of its two adjacent character blocks. Its
profile describes the factor at each supported coordinate. An
unmarked coordinate has a CDF and a marked one has a density or
kernel derivative. This row-wise representation of the integral
in Bansal–Sinha (5.21) gives the two absorption rules.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix Function
open Qatlib.Papers.KForrelation20.MainResults (gaussDensity)
open scoped InnerProductSpace

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- Configuration factors grouped by Gaussian row, with left and right coordinates distinguished. -/
abbrev ForrelationGaussianProfile (N k : ℕ) := Fin k → (Fin N ⊕ Fin N) → ForrelationGaussianFactor

/-- The product in one Gaussian row of a configuration. -/
def forrelationGaussianConfigurationRow {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (q : Fin k) (f : (Fin N ⊕ Fin N) → ForrelationGaussianFactor)
    (x : Row (Fin N)) : ℝ :=
  forrelationGaussianFactorProduct (t q) (fun i => Real.sqrt (t q) • forrelationGaussianPairDirection H i)
    ((S q.castSucc).disjSum (S q.succ)) f x

/-- The configuration integral, with all rows sampled from the same Gaussian product law as (5.15). -/
def forrelationGaussianConfigurationMean {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (f : ForrelationGaussianProfile N k) : ℝ :=
  ∫ record : Fin k → Row (Fin N), ∏ q, forrelationGaussianConfigurationRow H S t q (f q) (record q)
    ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N)))

/-- The configuration integrand is integrable whenever the variances are nonnegative. -/
theorem forrelation_gaussian_configuration_integrable {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q)
    (f : ForrelationGaussianProfile N k) :
    Integrable (fun record : Fin k → Row (Fin N) => ∏ q, forrelationGaussianConfigurationRow H S t q (f q) (record q))
      (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) :=
  Integrable.fintype_prod (fun q => forrelation_gaussian_factor_product_integrable (t q) (ht q) _ _ _)

/-- The marked coordinates of a row are precisely its non-CDF factors on the character support. -/
def forrelationGaussianMarkedCoordinates {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (f : ForrelationGaussianProfile N k) (q : Fin k) : Finset ((Fin N ⊕ Fin N)) :=
  ((S q.castSucc).disjSum (S q.succ)).filter (fun a => f q a ≠ .cdf)

/-- A transition changes the chosen CDF to a kernel and differentiates the chosen opposite factor. -/
def forrelationGaussianAbsorb {N k : ℕ} (f : ForrelationGaussianProfile N k) (q : Fin k)
    (a b : (Fin N ⊕ Fin N)) : ForrelationGaussianProfile N k :=
  Function.update f q (Function.update (Function.update (f q) b (f q b).derivative) a (.kernel 0))

/-- Absorbing a CDF marks that coordinate and the coordinate differentiated in the opposite block. -/
theorem forrelation_gaussian_absorb_marked_coordinates {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (f : ForrelationGaussianProfile N k) (q : Fin k) {a b : (Fin N ⊕ Fin N)}
    (ha : a ∈ (S q.castSucc).disjSum (S q.succ)) (hb : b ∈ (S q.castSucc).disjSum (S q.succ)) :
    forrelationGaussianMarkedCoordinates S (forrelationGaussianAbsorb f q a b) q =
      insert a (insert b (forrelationGaussianMarkedCoordinates S f q)) := by
  have hder (g : ForrelationGaussianFactor) : g.derivative ≠ .cdf := by
    cases g <;> simp [ForrelationGaussianFactor.derivative]
  ext i
  by_cases hia : i = a
  · subst i
    simp [forrelationGaussianMarkedCoordinates, forrelationGaussianAbsorb, ha]
  · by_cases hib : i = b
    · subst i
      simp [forrelationGaussianMarkedCoordinates, forrelationGaussianAbsorb, Function.update_of_ne hia, hb, hder]
    · simp [forrelationGaussianMarkedCoordinates, forrelationGaussianAbsorb, hia, hib]

private theorem configuration_absorb {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (f : ForrelationGaussianProfile N k)
    (q : Fin k) (ht : 0 ≤ t q) (a : (Fin N ⊕ Fin N))
    (ha : a ∈ (S q.castSucc).disjSum (S q.succ)) (hf : f q a = .cdf) :
    forrelationGaussianConfigurationMean H S t f =
      ∑ b ∈ ((S q.castSucc).disjSum (S q.succ)).erase a,
        (t q * inner ℝ (forrelationGaussianPairDirection H b) (forrelationGaussianPairDirection H a)) *
          forrelationGaussianConfigurationMean H S t (forrelationGaussianAbsorb f q a b) := by
  let M (j : Fin k) (g : (Fin N ⊕ Fin N) → ForrelationGaussianFactor) :=
    ∫ x, forrelationGaussianConfigurationRow H S t j g x ∂(stdGaussian (Row (Fin N)))
  let C := ∏ j ∈ Finset.univ.erase q, M j (f j)
  have hrow (g : (Fin N ⊕ Fin N) → ForrelationGaussianFactor) :
      forrelationGaussianConfigurationMean H S t (Function.update f q g) = C * M q g := by
    unfold forrelationGaussianConfigurationMean
    rw [integral_fintype_prod_eq_prod]
    change (∏ j, M j (Function.update f q g j)) = _
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
  have hrow₀ : forrelationGaussianConfigurationMean H S t f = C * M q (f q) := by
    simpa only [Function.update_eq_self] using hrow (f q)
  have ha' := forrelation_gaussian_factor_product_absorb (forrelationGaussianPairDirection H)
    ((S q.castSucc).disjSum (S q.succ)) (f q) ha hf (forrelation_pair_direction_unit H horth a) ht
  rw [hrow₀]
  change C * M q (f q) = _
  change M q (f q) = _ at ha'
  rw [ha', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [forrelationGaussianAbsorb, hrow]
  exact mul_left_comm _ _ _

/-- Absorbing a left CDF in a row produces one term for each right coordinate,
with coefficient `t q * H a b`. This is the transition of Lemma 5.2. -/
theorem forrelation_gaussian_configuration_absorb_left {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ)
    (f : ForrelationGaussianProfile N k) (q : Fin k) (ht : 0 ≤ t q)
    (a : Fin N) (ha : a ∈ S q.castSucc) (hf : f q (Sum.inl a) = .cdf) :
    forrelationGaussianConfigurationMean H S t f =
      ∑ b ∈ S q.succ, (t q * H a b) *
        forrelationGaussianConfigurationMean H S t (forrelationGaussianAbsorb f q (Sum.inl a) (Sum.inr b)) := by
  let A := ((S q.castSucc).disjSum (S q.succ)).erase (Sum.inl a)
  let B : Finset (Fin N ⊕ Fin N) := (S q.succ).map Embedding.inr
  let g (b : (Fin N ⊕ Fin N)) :=
    (t q * inner ℝ (forrelationGaussianPairDirection H b) (forrelationGaussianPairDirection H (Sum.inl a))) *
      forrelationGaussianConfigurationMean H S t (forrelationGaussianAbsorb f q (Sum.inl a) b)
  have hsub : B ⊆ A := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    simp [A, hj]
  calc
    _ = ∑ b ∈ A, g b := configuration_absorb H horth S t f q ht (Sum.inl a) (by simpa using ha) hf
    _ = ∑ b ∈ B, g b := (Finset.sum_subset hsub (fun b hb hn => by
      cases b with
      | inl i =>
        have hne : i ≠ a := fun h => (Finset.mem_erase.mp hb).1 (congrArg Sum.inl h)
        simp only [g, forrelation_pair_direction_orth_left H hne, mul_zero, zero_mul]
      | inr j =>
        have hj : j ∈ S q.succ := by simpa using (Finset.mem_erase.mp hb).2
        exact (hn (Finset.mem_map.mpr ⟨j, hj, rfl⟩)).elim)).symm
    _ = _ := by
      simp only [B, Finset.sum_map, Function.Embedding.inr_apply, g]
      apply Finset.sum_congr rfl
      intro b _
      rw [real_inner_comm, forrelation_pair_direction_cross]

/-- Absorbing a right CDF in a row produces one term for each left coordinate,
with coefficient `t q * H b a`. This is the transition of Lemma 5.4. -/
theorem forrelation_gaussian_configuration_absorb_right {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ)
    (f : ForrelationGaussianProfile N k) (q : Fin k) (ht : 0 ≤ t q)
    (a : Fin N) (ha : a ∈ S q.succ) (hf : f q (Sum.inr a) = .cdf) :
    forrelationGaussianConfigurationMean H S t f =
      ∑ b ∈ S q.castSucc, (t q * H b a) *
        forrelationGaussianConfigurationMean H S t (forrelationGaussianAbsorb f q (Sum.inr a) (Sum.inl b)) := by
  let A := ((S q.castSucc).disjSum (S q.succ)).erase (Sum.inr a)
  let B : Finset (Fin N ⊕ Fin N) := (S q.castSucc).map Embedding.inl
  let g (b : (Fin N ⊕ Fin N)) :=
    (t q * inner ℝ (forrelationGaussianPairDirection H b) (forrelationGaussianPairDirection H (Sum.inr a))) *
      forrelationGaussianConfigurationMean H S t (forrelationGaussianAbsorb f q (Sum.inr a) b)
  have hsub : B ⊆ A := by
    intro b hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
    simp [A, hj]
  calc
    _ = ∑ b ∈ A, g b := configuration_absorb H horth S t f q ht (Sum.inr a) (by simpa using ha) hf
    _ = ∑ b ∈ B, g b := (Finset.sum_subset hsub (fun b hb hn => by
      cases b with
      | inl j =>
        have hj : j ∈ S q.castSucc := by simpa using (Finset.mem_erase.mp hb).2
        exact (hn (Finset.mem_map.mpr ⟨j, hj, rfl⟩)).elim
      | inr i =>
        have hne : i ≠ a := fun h => (Finset.mem_erase.mp hb).1 (congrArg Sum.inr h)
        simp only [g, forrelation_pair_direction_orth_right H horth hne, mul_zero, zero_mul])).symm
    _ = _ := by
      simp only [B, Finset.sum_map, Function.Embedding.inl_apply, g, forrelation_pair_direction_cross]

/-- Before absorption, each term of the mixed partial has one density factor on each side of every row. -/
def forrelationGaussianInitialProfile {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) : ForrelationGaussianProfile N k :=
  fun q => Sum.elim
    (fun i => if i = (ab q).1.val then .density 0 else .cdf)
    (fun j => if j = (ab q).2.val then .density 0 else .cdf)

private theorem selected_density_product {N : ℕ} (A : Finset (Fin N)) (a : Fin N) (ha : a ∈ A)
    (t : ℝ) (x : Fin N → ℝ) :
    (∏ i ∈ A, (if i = a then ForrelationGaussianFactor.density 0 else .cdf).value t (x i)) =
      gaussDensity (x a) * ∏ i ∈ A.erase a, forrelationGaussianPhi (x i) := by
  rw [← Finset.prod_erase_mul A (fun i =>
    (if i = a then ForrelationGaussianFactor.density 0 else .cdf).value t (x i)) ha]
  rw [ite_eq_left (show a = a from rfl), mul_comm]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => by
    simp only [ite_eq_right (Finset.mem_erase.mp hi).1, ForrelationGaussianFactor.value])

private theorem initial_profile_row {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ)
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (q : Fin k) (x : Row (Fin N)) :
    forrelationGaussianConfigurationRow H S t q (forrelationGaussianInitialProfile S ab q) x =
      forrelationSmoothedBlockMixed H (S q.castSucc) (S q.succ) (ab q).1.val (ab q).2.val
        (Real.sqrt (t q) • x) := by
  have hright (i : Fin N) : forrelationGaussianRight H (Real.sqrt (t q) • x) i =
      Real.sqrt (t q) * forrelationGaussianRight H x i := by
    simp only [← forrelation_pair_direction_inr, real_inner_smul_right]
  simp only [forrelationGaussianConfigurationRow, forrelationGaussianFactorProduct, Finset.prod_disjSum,
    forrelationGaussianInitialProfile, real_inner_smul_left, Sum.elim_inl, Sum.elim_inr,
    forrelation_pair_direction_inl, forrelation_pair_direction_inr,
    forrelationSmoothedBlockMixed, forrelationSmoothedBlockCharacter, PiLp.smul_apply, smul_eq_mul, hright]
  rw [selected_density_product _ _ (ab q).1.property,
    selected_density_product _ _ (ab q).2.property]
  ac_rfl

/-- The mixed derivative (5.15) equals the weighted sum of the initial
configurations (5.17) on the actual Gaussian record. -/
theorem forrelation_gaussian_chain_initial_configurations {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ j, 0 < t j) :
    forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t =
      ∑ ab : (q : Fin k) → ForrelationLinkChoice S q,
        (∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) *
          forrelationGaussianConfigurationMean H S t (forrelationGaussianInitialProfile S ab) := by
  rw [forrelation_gaussian_chain_full_derivative H horth S t ht]
  refine Finset.sum_congr rfl (fun ab _ => ?_)
  rw [forrelation_gaussian_link_terms_integral]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun record => Finset.prod_congr rfl (fun q _ => ?_))
  exact (initial_profile_row H S t ab q (record q)).symm

end
end
end QuantumMachineLearning.Papers.MassiveData26
