module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianLeafRestriction
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianChainIntegral

/-!
# Grouping the Forrelation mixed derivative by its marked union

Each leaf contributes the character on the unmarked support times
its initial, path, and Gaussian factors. Finite regrouping and
linearity of integration put the factors belonging to one marked
union into the single coefficient of (5.28).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix
open scoped Classical

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- The support sizes that can occur among the leaves of a chain with `k` Gaussian rows. -/
def forrelationGaussianDerivativeSupports (N k : ℕ) : Finset (Fin (k + 1) → Finset (Fin N)) :=
  Finset.univ.filter fun J => k + 1 ≤ ∑ j, (J j).card ∧ (∑ j, (J j).card) ≤ (k + 1) * k

/-- The derivative supports contained in one character's support. -/
def forrelationGaussianCharacterDerivativeSupports {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N)) :
    Finset (Fin (k + 1) → Finset (Fin N)) :=
  (forrelationGaussianDerivativeSupports N k).filter (fun J => ∀ j, J j ⊆ S j)

/-- The character with the coordinates in `J` removed, evaluated on the smoothed chain. -/
def forrelationGaussianRemainingCharacter {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S J : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (record : Fin k → Row (Fin N)) : ℝ :=
  forrelationChainCharacter (fun j => S j \ J j)
    (forrelationGaussianMeans H (forrelationScaledRows t record))

private theorem grouped_multiset_sum {A B : Type} [DecidableEq B] (s : Multiset A) (keys : Finset B)
    (key : A → B) (val : A → ℝ) (h : ∀ a ∈ s, key a ∈ keys) :
    (s.map val).sum = ∑ b ∈ keys, ((s.filter (fun a => key a = b)).map val).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have he (b : B) : (((a ::ₘ s).filter (fun x => key x = b)).map val).sum =
        (if key a = b then val a else 0) + ((s.filter (fun x => key x = b)).map val).sum := by
      by_cases hb : key a = b <;> simp [hb]
    simp only [Multiset.map_cons, Multiset.sum_cons, he, Finset.sum_add_distrib, ht]
    simp [Finset.sum_ite_eq, ha]

private theorem integral_multiset_map_sum {A X : Type} [MeasurableSpace X] (μ : Measure X)
    (s : Multiset A) (v : A → X → ℝ) (hv : ∀ a ∈ s, Integrable (v a) μ) :
    Integrable (fun x => (s.map fun a => v a x).sum) μ ∧
      (∫ x, (s.map fun a => v a x).sum ∂μ) = (s.map fun a => ∫ x, v a x ∂μ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hv a (Multiset.mem_cons_self _ _)
    obtain ⟨hs, he⟩ := ih (fun b hb => hv b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨ha.add hs, (integral_add ha hs).trans (congrArg ((∫ x, v a x ∂μ) + ·) he)⟩

private theorem leaf_witness_profile {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (w : ForrelationGaussianLeafWitness N k) (hw : w ∈ forrelationGaussianLeafWitnesses S) :
    w.profile.Supported S ∧ ¬ Nonempty (ForrelationGaussianMismatch w.profile) := by
  obtain ⟨ab, _, hp⟩ := Multiset.mem_bind.mp hw
  obtain ⟨path, hpath, rfl⟩ := Multiset.mem_map.mp hp
  exact ⟨forrelation_gaussian_leaf_paths_supported S _ (forrelation_gaussian_initial_profile_supported S ab) path hpath,
    forrelation_gaussian_leaf_paths_terminal S _ (forrelation_gaussian_initial_profile_supported S ab) path hpath⟩

private theorem leaf_witness_key {N k : ℕ} (hk : 0 < k) (S : Fin (k + 1) → Finset (Fin N))
    (w : ForrelationGaussianLeafWitness N k) (hw : w ∈ forrelationGaussianLeafWitnesses S) :
    forrelationGaussianMarkedBlock w.profile ∈ forrelationGaussianCharacterDerivativeSupports S := by
  have hs := (leaf_witness_profile S w hw).1
  obtain ⟨ab, _, hp⟩ := Multiset.mem_bind.mp hw
  obtain ⟨path, hpath, rfl⟩ := Multiset.mem_map.mp hp
  have hb := forrelation_gaussian_initial_leaf_size_and_depth hk S ab path hpath
  simp only [forrelationGaussianCharacterDerivativeSupports, forrelationGaussianDerivativeSupports,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨hb.1, hb.2.1⟩, forrelation_gaussian_markedBlock_subset hs⟩

private theorem leaf_witness_integrable {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q)
    (w : ForrelationGaussianLeafWitness N k) (hw : w ∈ forrelationGaussianLeafWitnesses S) :
    Integrable (fun record => forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
      w.weight H t record) (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  obtain ⟨hS, hleaf⟩ := leaf_witness_profile S w hw
  refine ((forrelation_gaussian_configuration_integrable H S t ht w.profile).const_mul
    ((∏ q, H (w.1 q).1 (w.1 q).2 / (1 + t q)) * forrelationGaussianPathWeight H t w.2)).congr
      (ae_of_all _ fun record => ?_)
  change ((∏ q, H (w.1 q).1 (w.1 q).2 / (1 + t q)) * forrelationGaussianPathWeight H t w.2) *
      (∏ q, forrelationGaussianConfigurationRow H S t q (w.profile q) (record q)) =
    forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record * w.weight H t record
  rw [forrelation_gaussian_inactive_factor H S t w.profile hS hleaf]
  unfold forrelationGaussianRemainingCharacter ForrelationGaussianLeafWitness.weight
  ring

private theorem witness_sum_derivative {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 < t q) :
    forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t =
      ((forrelationGaussianLeafWitnesses S).map (fun w =>
        ∫ record, forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
          w.weight H t record ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))))).sum := by
  rw [forrelation_gaussian_chain_leaf_character_sum H horth S t ht, forrelationGaussianLeafWitnesses,
    forrelation_multiset_sum_map_bind]
  apply Finset.sum_congr rfl
  intro ab _
  apply congrArg Multiset.sum
  rw [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro path _
  rw [forrelationGaussianLeafCharacterMean, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ (fun record => ?_)
  have he : ForrelationGaussianLeafWitness.profile ((fun q => ((ab q).1.val, (ab q).2.val)), path) =
      forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path := rfl
  simp only [ForrelationGaussianLeafWitness.weight, forrelationGaussianRemainingCharacter, he]
  ring

private theorem dimension_factor_ne_zero {N : ℕ} (hN : 0 < N) (k n : ℕ) :
    forrelationGaussianDimensionFactor N k n ≠ 0 := by
  unfold forrelationGaussianDimensionFactor
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact (Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hNr)) _).ne'

private theorem fiber_pointwise {N k : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℝ)
    (S J : Fin (k + 1) → Finset (Fin N)) (hJS : ∀ j, J j ⊆ S j) (t : Fin k → ℝ)
    (record : Fin k → Row (Fin N)) :
    ((forrelationGaussianLeafWitnessesAt S J).map (fun w =>
      forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
        w.weight H t record)).sum =
      forrelationGaussianDimensionFactor N k (∑ j, (J j).card) *
        (forrelationGaussianRemainingCharacter H S J t record * forrelationGaussianGroupedWeight H t J J record) := by
  let M := forrelationGaussianLeafWitnessesAt S J
  let C := forrelationGaussianDimensionFactor N k (∑ j, (J j).card)
  have hmap :
      M.map (fun w => forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
        w.weight H t record) =
      M.map (fun w => forrelationGaussianRemainingCharacter H S J t record * w.weight H t record) := by
    apply Multiset.map_congr rfl
    intro w hw
    have hJ : forrelationGaussianMarkedBlock w.profile = J := (Multiset.mem_filter.mp hw).2
    rw [hJ]
  rw [hmap, Multiset.sum_map_mul_left, ← forrelation_gaussian_grouped_weight_restrict H t hJS]
  unfold forrelationGaussianGroupedWeight
  change _ = C * (forrelationGaussianRemainingCharacter H S J t record *
    ((M.map (fun w => w.weight H t record)).sum / C))
  rw [mul_left_comm C, mul_div_cancel₀ _ (dimension_factor_ne_zero hN k _)]

private theorem fiber_integrable {N k : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℝ)
    (S J : Fin (k + 1) → Finset (Fin N)) (hJS : ∀ j, J j ⊆ S j) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q) :
    Integrable (fun record => forrelationGaussianRemainingCharacter H S J t record *
      forrelationGaussianGroupedWeight H t J J record) (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  let C := forrelationGaussianDimensionFactor N k (∑ j, (J j).card)
  have hi := (integral_multiset_map_sum (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N)))
    (forrelationGaussianLeafWitnessesAt S J)
    (fun w record => forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
      w.weight H t record)
    (fun w hw => leaf_witness_integrable H S t ht w (Multiset.mem_filter.mp hw).1)).1
  refine (hi.const_mul C⁻¹).congr (ae_of_all _ fun record => ?_)
  dsimp only
  rw [fiber_pointwise hN H S J hJS t record, ← mul_assoc, inv_mul_cancel₀ (dimension_factor_ne_zero hN k _), one_mul]

private theorem fiber_integral {N k : ℕ} (hN : 0 < N) (H : Matrix (Fin N) (Fin N) ℝ)
    (S J : Fin (k + 1) → Finset (Fin N)) (hJS : ∀ j, J j ⊆ S j) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q) :
    ((forrelationGaussianLeafWitnessesAt S J).map (fun w =>
      ∫ record, forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
        w.weight H t record ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))))).sum =
      forrelationGaussianDimensionFactor N k (∑ j, (J j).card) *
        ∫ record, forrelationGaussianRemainingCharacter H S J t record * forrelationGaussianGroupedWeight H t J J record
          ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  have hsum := (integral_multiset_map_sum (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N)))
    (forrelationGaussianLeafWitnessesAt S J)
    (fun w record => forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
      w.weight H t record)
    (fun w hw => leaf_witness_integrable H S t ht w (Multiset.mem_filter.mp hw).1)).2
  rw [← hsum, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (fiber_pointwise hN H S J hJS t))

/-- The character expansion of Lemma 5.1 and (5.28). Every coefficient
uses only the marked union, independently of the original support. -/
theorem forrelation_gaussian_chain_grouped_derivative {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 < t q) :
    forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t =
      ∑ J ∈ forrelationGaussianCharacterDerivativeSupports S,
        forrelationGaussianDimensionFactor N k (∑ j, (J j).card) *
          ∫ record, forrelationGaussianRemainingCharacter H S J t record *
            forrelationGaussianGroupedWeight H t J J record
            ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  let V (w : ForrelationGaussianLeafWitness N k) : ℝ :=
    ∫ record, forrelationGaussianRemainingCharacter H S (forrelationGaussianMarkedBlock w.profile) t record *
      w.weight H t record ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N)))
  have hfirst : forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t =
      ((forrelationGaussianLeafWitnesses S).map V).sum := witness_sum_derivative H horth S t ht
  let W := forrelationGaussianLeafWitnesses S
  let D := forrelationGaussianCharacterDerivativeSupports S
  let key (w : ForrelationGaussianLeafWitness N k) := forrelationGaussianMarkedBlock w.profile
  have hkeys (w : ForrelationGaussianLeafWitness N k) (hw : w ∈ W) : key w ∈ D :=
    leaf_witness_key hk S w hw
  have hgroup := grouped_multiset_sum W D key V hkeys
  have hsecond : (W.map V).sum = ∑ J ∈ D, ((forrelationGaussianLeafWitnessesAt S J).map V).sum := by
    refine hgroup.trans (Finset.sum_congr rfl fun J _ => ?_)
    apply congrArg (fun s : Multiset (ForrelationGaussianLeafWitness N k) => (s.map V).sum)
    change W.filter (fun w => key w = J) = _
    unfold forrelationGaussianLeafWitnessesAt
    exact Multiset.filter_congr (fun w _ => Iff.rfl)
  refine hfirst.trans (hsecond.trans (Finset.sum_congr rfl fun J hJ => ?_))
  exact fiber_integral hN H S J (Finset.mem_filter.mp hJ).2 t (fun q => (ht q).le)

/-- The mixed coordinate partial of a multilinear Fourier expansion.
Only monomials containing every selected coordinate contribute. -/
def forrelationChainFourierPartial {N k L : ℕ} (S : Fin L → Fin (k + 1) → Finset (Fin N))
    (w : Fin L → ℝ) (J : Fin (k + 1) → Finset (Fin N)) (z : Fin (k + 1) → Fin N → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => ∀ j, J j ⊆ S i j),
    w i * forrelationChainCharacter (fun j => S i j \ J j) z

/-- Each grouped integrand for a finite multilinear expansion is integrable. -/
theorem forrelation_gaussian_polynomial_group_integrable {N k L : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℝ) (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ)
    (J : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q) :
    Integrable (fun record => forrelationChainFourierPartial S w J
      (forrelationGaussianMeans H (forrelationScaledRows t record)) *
        forrelationGaussianGroupedWeight H t J J record)
      (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  unfold forrelationChainFourierPartial
  simp only [Finset.sum_mul, mul_assoc]
  apply integrable_finsetSum
  intro i hi
  exact (fiber_integrable hN H (S i) J (Finset.mem_filter.mp hi).2 t ht).const_mul (w i)

/-- Formula (5.3) for an arbitrary finite Fourier expansion of a
multilinear polynomial evaluated on the interpolated Gaussian means. -/
theorem forrelation_gaussian_polynomial_grouped_derivative {N k L : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (t : Fin k → ℝ)
    (ht : ∀ q, 0 < t q) :
    forrelationTimeDerivatives (forrelationGaussianChainPolynomialMean H S w) (List.finRange k) t =
      ∑ J ∈ forrelationGaussianDerivativeSupports N k,
        forrelationGaussianDimensionFactor N k (∑ j, (J j).card) *
          ∫ record, forrelationChainFourierPartial S w J
              (forrelationGaussianMeans H (forrelationScaledRows t record)) *
            forrelationGaussianGroupedWeight H t J J record
              ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  rw [funext (forrelation_gaussian_chain_polynomial_mean_sum H S w)]
  rw [forrelation_gaussian_chain_time_derivatives_sum H horth S w _ (List.nodup_finRange k) t (fun j _ => ht j)]
  have he (i : Fin L) :=
    (forrelation_gaussian_chain_time_derivatives H horth (S i) (List.finRange k) (List.nodup_finRange k)
      t (fun j _ => ht j)).symm.trans (forrelation_gaussian_chain_grouped_derivative hN hk H horth (S i) t ht)
  simp_rw [he, forrelationGaussianCharacterDerivativeSupports, Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  let A := Finset.univ.filter (fun i : Fin L => ∀ j, J j ⊆ S i j)
  let C := forrelationGaussianDimensionFactor N k (∑ j, (J j).card)
  let v (i : Fin L) (record : Fin k → Row (Fin N)) :=
    forrelationGaussianRemainingCharacter H (S i) J t record * forrelationGaussianGroupedWeight H t J J record
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  change (∑ i ∈ A, w i * (C * ∫ record, v i record ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))))) = _
  simp_rw [mul_left_comm (w _) C, ← Finset.mul_sum]
  congr 1
  have hi (i : Fin L) (hi : i ∈ A) :
      Integrable (fun record => w i * v i record) (Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) :=
    (fiber_integrable hN H (S i) J (Finset.mem_filter.mp hi).2 t (fun q => (ht q).le)).const_mul (w i)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum A hi]
  apply integral_congr_ae
  refine ae_of_all _ (fun record => ?_)
  simp only [forrelationChainFourierPartial, A, v, forrelationGaussianRemainingCharacter, Finset.sum_mul, mul_assoc]

end
end
end QuantumMachineLearning.Papers.MassiveData26
