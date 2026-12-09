module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianBranching
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The character and factors of an inactive Forrelation configuration

At an inactive profile, the two row factors on an interior block
agree on which coordinates are marked. The unmarked factors therefore
form the character on the support with the marked coordinates removed.
The remaining factor uses only the profile and the Gaussian record.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- The union of left and right marks in a character block, including the endpoint blocks. -/
def forrelationGaussianMarkedBlock {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (j : Fin (k + 1)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun a =>
    (∃ q : Fin k, q.castSucc = j ∧ f q (Sum.inl a) ≠ .cdf) ∨
    (∃ q : Fin k, q.succ = j ∧ f q (Sum.inr a) ≠ .cdf)

/-- Every marked coordinate of a supported profile belongs to the original character. -/
theorem forrelation_gaussian_markedBlock_subset {N k : ℕ} {f : ForrelationGaussianProfile N k}
    {S : Fin (k + 1) → Finset (Fin N)} (hf : f.Supported S) (j : Fin (k + 1)) :
    forrelationGaussianMarkedBlock f j ⊆ S j := by
  intro i hi
  simp only [forrelationGaussianMarkedBlock, Finset.mem_filter_univ] at hi
  rcases hi with ⟨q, hq, hm⟩ | ⟨q, hq, hm⟩
  · exact hq ▸ Finset.inl_mem_disjSum.mp (hf q (Sum.inl i) hm)
  · exact hq ▸ Finset.inr_mem_disjSum.mp (hf q (Sum.inr i) hm)

/-- At an inactive profile, the marked block on a row's left is exactly its left marks. -/
theorem forrelation_gaussian_mem_markedBlock_left {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (hint : ¬ Nonempty (ForrelationGaussianMismatch f)) (q : Fin k) (a : Fin N) :
    a ∈ forrelationGaussianMarkedBlock f q.castSucc ↔ f q (Sum.inl a) ≠ .cdf := by
  simp only [forrelationGaussianMarkedBlock, Finset.mem_filter_univ]
  constructor
  · rintro (⟨r, hr, hm⟩ | ⟨r, hr, hm⟩)
    · exact (Fin.castSucc_injective k hr) ▸ hm
    · exact fun h => hint ⟨.left q r a hr h hm⟩
  · exact fun h => Or.inl ⟨q, rfl, h⟩

/-- At an inactive profile, the marked block on a row's right is exactly its right marks. -/
theorem forrelation_gaussian_mem_markedBlock_right {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (hint : ¬ Nonempty (ForrelationGaussianMismatch f)) (q : Fin k) (b : Fin N) :
    b ∈ forrelationGaussianMarkedBlock f q.succ ↔ f q (Sum.inr b) ≠ .cdf := by
  simp only [forrelationGaussianMarkedBlock, Finset.mem_filter_univ]
  constructor
  · rintro (⟨r, hr, hm⟩ | ⟨r, hr, hm⟩)
    · exact fun h => hint ⟨.right q r b hr.symm h hm⟩
    · exact (Fin.succ_injective k hr) ▸ hm
  · exact fun h => Or.inr ⟨q, rfl, h⟩

/-- The product of the marked factors in one Gaussian row. -/
def forrelationGaussianMarkedRowFactors {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (t : Fin k → ℝ)
    (f : ForrelationGaussianProfile N k) (q : Fin k) (x : Row (Fin N)) : ℝ :=
  forrelationGaussianFactorProduct (t q) (fun i => Real.sqrt (t q) • forrelationGaussianPairDirection H i)
    (Finset.univ.filter (fun c => f q c ≠ .cdf)) (f q) x

/-- The factors at all marked coordinates of an inactive profile, independent of the character support. -/
def forrelationGaussianLeafFactors {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (t : Fin k → ℝ)
    (f : ForrelationGaussianProfile N k) (record : Fin k → Row (Fin N)) : ℝ :=
  ∏ q, forrelationGaussianMarkedRowFactors H t f q (record q)

private theorem row_factor_inactive {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ)
    (f : ForrelationGaussianProfile N k) (hf : f.Supported S)
    (hint : ¬ Nonempty (ForrelationGaussianMismatch f)) (q : Fin k) (x : Row (Fin N)) :
    forrelationGaussianConfigurationRow H S t q (f q) x =
      forrelationSmoothedBlockCharacter H (S q.castSucc \ forrelationGaussianMarkedBlock f q.castSucc)
        (S q.succ \ forrelationGaussianMarkedBlock f q.succ) (Real.sqrt (t q) • x) *
          forrelationGaussianMarkedRowFactors H t f q x := by
  let D := (S q.castSucc).disjSum (S q.succ)
  let w (c : Fin N ⊕ Fin N) :=
    (f q c).value (t q) (inner ℝ (Real.sqrt (t q) • forrelationGaussianPairDirection H c) x)
  have hcdf : D.filter (fun c => f q c = .cdf) =
      (S q.castSucc \ forrelationGaussianMarkedBlock f q.castSucc).disjSum
        (S q.succ \ forrelationGaussianMarkedBlock f q.succ) := by
    ext c
    cases c with
    | inl a => simp [D, forrelation_gaussian_mem_markedBlock_left f hint q a]
    | inr b => simp [D, forrelation_gaussian_mem_markedBlock_right f hint q b]
  have hmark : D.filter (fun c => f q c ≠ .cdf) = Finset.univ.filter (fun c => f q c ≠ .cdf) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun hm => ⟨hf q c hm, hm⟩⟩
  change (∏ c ∈ D, w c) = _
  rw [← Finset.prod_filter_mul_prod_filter_not D (fun c => f q c = .cdf) w, hmark]
  congr 1
  calc
    _ = ∏ c ∈ D.filter (fun c => f q c = .cdf),
        forrelationGaussianPhi (inner ℝ (Real.sqrt (t q) • forrelationGaussianPairDirection H c) x) := by
      apply Finset.prod_congr rfl
      intro c hc
      simp only [w, (Finset.mem_filter.mp hc).2, ForrelationGaussianFactor.value]
    _ = _ := by
      have hright (i : Fin N) : forrelationGaussianRight H (Real.sqrt (t q) • x) i =
          Real.sqrt (t q) * forrelationGaussianRight H x i := by
        simp only [← forrelation_pair_direction_inr, real_inner_smul_right]
      rw [hcdf, Finset.prod_disjSum]
      simp only [real_inner_smul_left, forrelation_pair_direction_inl, forrelation_pair_direction_inr,
        forrelationSmoothedBlockCharacter, PiLp.smul_apply, smul_eq_mul, hright]

/-- An inactive configuration factors pointwise as the character on the
remaining support times a product that depends only on the marked profile. -/
theorem forrelation_gaussian_inactive_factor {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ)
    (f : ForrelationGaussianProfile N k) (hf : f.Supported S)
    (hint : ¬ Nonempty (ForrelationGaussianMismatch f)) (record : Fin k → Row (Fin N)) :
    (∏ q, forrelationGaussianConfigurationRow H S t q (f q) (record q)) =
      forrelationChainCharacter (fun j => S j \ forrelationGaussianMarkedBlock f j)
        (forrelationGaussianMeans H (forrelationScaledRows t record)) *
          forrelationGaussianLeafFactors H t f record := by
  simp_rw [row_factor_inactive H S t f hf hint, Finset.prod_mul_distrib,
    forrelation_gaussian_chain_character_factor, forrelationGaussianLeafFactors, forrelationScaledRows]

/-- The expectation of the remaining character times the factors at the marked coordinates. -/
def forrelationGaussianLeafCharacterMean {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (f : ForrelationGaussianProfile N k) : ℝ :=
  ∫ record : Fin k → Row (Fin N),
    forrelationChainCharacter (fun j => S j \ forrelationGaussianMarkedBlock f j)
      (forrelationGaussianMeans H (forrelationScaledRows t record)) *
        forrelationGaussianLeafFactors H t f record
    ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N)))

/-- The configuration integral of a leaf is the expectation of the
remaining character times its support-independent marked factors. -/
theorem forrelation_gaussian_leaf_mean {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (f : ForrelationGaussianProfile N k)
    (hf : f.Supported S) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S f) :
    forrelationGaussianConfigurationMean H S t (forrelationGaussianPathProfile f path) =
      forrelationGaussianLeafCharacterMean H S t (forrelationGaussianPathProfile f path) :=
  integral_congr_ae (ae_of_all _ (forrelation_gaussian_inactive_factor H S t _
    (forrelation_gaussian_leaf_paths_supported S f hf path hp)
    (forrelation_gaussian_leaf_paths_terminal S f hf path hp)))

/-- The full mixed derivative is the sum of leaf contributions, with the
remaining character and the marked factors separated in each integral. -/
theorem forrelation_gaussian_chain_leaf_character_sum {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 < t q) :
    forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t =
      ∑ ab : (q : Fin k) → ForrelationLinkChoice S q,
        ((forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)).map (fun path =>
          ((∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path) *
            forrelationGaussianLeafCharacterMean H S t
              (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path))).sum := by
  rw [forrelation_gaussian_chain_leaf_sum H horth S t ht]
  apply Finset.sum_congr rfl
  intro ab _
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro path hp
  rw [forrelation_gaussian_leaf_mean H S t _ (forrelation_gaussian_initial_profile_supported S ab) path hp]

/-- A flat matrix contributes one inverse square root of the dimension per
initial row and per absorption step. The bound excludes the scalar factors
inside the Gaussian expectation. -/
theorem forrelation_gaussian_leaf_covariance_abs_le {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ a b, H a b ^ 2 = (N : ℝ)⁻¹)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    (ab : (q : Fin k) → ForrelationLinkChoice S q) (path : List (ForrelationGaussianStep N k)) :
    |(∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path| ≤
      ((Real.sqrt (N : ℝ))⁻¹) ^ (k + path.length) := by
  let R : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hR : 0 ≤ R := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hentry (a b : Fin N) : |H a b| = R := by
    rw [← Real.sqrt_sq_eq_abs, hflat, Real.sqrt_inv]
  have hstep (s : ForrelationGaussianStep N k) : |s.coefficient H t| ≤ R := by
    cases s <;> rename_i q a b
    all_goals
      rw [ForrelationGaussianStep.coefficient, abs_mul, abs_of_nonneg (ht q).1, hentry]
      exact (mul_le_mul_of_nonneg_right (ht q).2 hR).trans_eq (one_mul _)
  have hpath (p : List (ForrelationGaussianStep N k)) :
      |forrelationGaussianPathWeight H t p| ≤ R ^ p.length := by
    induction p with
    | nil => simp [forrelationGaussianPathWeight]
    | cons a l ih =>
      rw [forrelationGaussianPathWeight, List.map_cons, List.prod_cons, abs_mul]
      change |a.coefficient H t| * |forrelationGaussianPathWeight H t l| ≤ R ^ (l.length + 1)
      rw [pow_succ']
      exact mul_le_mul (hstep a) ih (abs_nonneg _) hR
  have hinit : |∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)| ≤ R ^ k := by
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => R) (fun _ _ => abs_nonneg _) (fun q _ => ?_)).trans_eq ?_
    · have ht' : 1 ≤ 1 + t q := by linarith [(ht q).1]
      rw [abs_div, abs_of_nonneg (zero_le_one.trans ht'), hentry]
      exact div_le_self hR ht'
    · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change |(∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path| ≤
    R ^ (k + path.length)
  rw [abs_mul, pow_add]
  exact mul_le_mul hinit (hpath path) (abs_nonneg _) (pow_nonneg hR _)

end
end
end QuantumMachineLearning.Papers.MassiveData26
