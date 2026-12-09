module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianConfiguration
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-!
# The finite branching expansion of the mixed Forrelation derivative

A branch chooses an unmatched coordinate of an interior block. Its
children are indexed by the opposite coordinates in that Gaussian
row. The number of CDF factors decreases strictly on each step.
The multiset of terminating paths retains distinct contributions
even if their last profiles agree.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix

noncomputable section
@[expose] public section

/-- Every marked coordinate lies on the appropriate character support. -/
def ForrelationGaussianProfile.Supported {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (S : Fin (k + 1) → Finset (Fin N)) : Prop :=
  ∀ q c, f q c ≠ .cdf → c ∈ (S q.castSucc).disjSum (S q.succ)

/-- An unmarked coordinate of an interior block whose other row has a mark. -/
inductive ForrelationGaussianMismatch {N k : ℕ} (f : ForrelationGaussianProfile N k) where
  | left (q p : Fin k) (a : Fin N) (hblock : p.succ = q.castSucc)
      (hcdf : f q (Sum.inl a) = .cdf) (hmark : f p (Sum.inr a) ≠ .cdf)
  | right (q p : Fin k) (b : Fin N) (hblock : q.succ = p.castSucc)
      (hcdf : f q (Sum.inr b) = .cdf) (hmark : f p (Sum.inl b) ≠ .cdf)

/-- An absorption step records its row, the left coordinate, the right coordinate, and the chosen direction. -/
inductive ForrelationGaussianStep (N k : ℕ) where
  | left (q : Fin k) (a b : Fin N)
  | right (q : Fin k) (a b : Fin N)
  deriving DecidableEq

/-- Apply the recorded absorption step to a profile. -/
def ForrelationGaussianStep.apply {N k : ℕ} (f : ForrelationGaussianProfile N k) :
    ForrelationGaussianStep N k → ForrelationGaussianProfile N k
  | .left q a b => forrelationGaussianAbsorb f q (Sum.inl a) (Sum.inr b)
  | .right q a b => forrelationGaussianAbsorb f q (Sum.inr b) (Sum.inl a)

/-- The covariance coefficient on a step. The coordinates have the same order as the matrix indices. -/
def ForrelationGaussianStep.coefficient {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (t : Fin k → ℝ) :
    ForrelationGaussianStep N k → ℝ
  | .left q a b | .right q a b => t q * H a b

/-- The branches at a chosen mismatch. Each supported opposite coordinate occurs once. -/
def ForrelationGaussianMismatch.steps {N k : ℕ} {f : ForrelationGaussianProfile N k}
    (S : Fin (k + 1) → Finset (Fin N)) : ForrelationGaussianMismatch f → Finset (ForrelationGaussianStep N k)
  | .left q _ a _ _ _ => (S q.succ).map ⟨.left q a, fun _ _ h => (ForrelationGaussianStep.left.inj h).2.2⟩
  | .right q _ b _ _ _ => (S q.castSucc).map ⟨fun a => .right q a b, fun _ _ h =>
      (ForrelationGaussianStep.right.inj h).2.1⟩

/-- An initial profile is supported on the character coordinates that index the mixed derivative. -/
theorem forrelation_gaussian_initial_profile_supported {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (ab : (q : Fin k) → ForrelationLinkChoice S q) :
    (forrelationGaussianInitialProfile S ab).Supported S := by
  intro q c hc
  cases c with
  | inl a =>
    have ha : a = (ab q).1.val := by
      by_contra h
      exact hc (by simp [forrelationGaussianInitialProfile, h])
    rw [ha, Finset.inl_mem_disjSum]
    exact (ab q).1.property
  | inr b =>
    have hb : b = (ab q).2.val := by
      by_contra h
      exact hc (by simp [forrelationGaussianInitialProfile, h])
    rw [hb, Finset.inr_mem_disjSum]
    exact (ab q).2.property

private theorem absorb_supported {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} (hf : f.Supported S) (q : Fin k) {a b : Fin N ⊕ Fin N}
    (ha : a ∈ (S q.castSucc).disjSum (S q.succ)) (hb : b ∈ (S q.castSucc).disjSum (S q.succ)) :
    (forrelationGaussianAbsorb f q a b).Supported S := by
  intro r c hc
  by_cases hr : r = q
  · subst r
    by_cases hca : c = a
    · exact hca ▸ ha
    · by_cases hcb : c = b
      · exact hcb ▸ hb
      · exact hf q c (by simpa [forrelationGaussianAbsorb, hca, hcb] using hc)
  · exact hf r c (by simpa [forrelationGaussianAbsorb, hr] using hc)

private def marked {N k : ℕ} (f : ForrelationGaussianProfile N k) : Finset (Fin k × (Fin N ⊕ Fin N)) :=
  Finset.univ.filter fun c => f c.1 c.2 ≠ .cdf

/-- The number of available CDF factors, including coordinates outside the character support. -/
def forrelationGaussianUnmarkedCount {N k : ℕ} (f : ForrelationGaussianProfile N k) : ℕ :=
  Fintype.card (Fin k × (Fin N ⊕ Fin N)) -
    (Finset.univ.filter fun c : Fin k × (Fin N ⊕ Fin N) => f c.1 c.2 ≠ .cdf).card

private theorem unmarkedCount_pos {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (q : Fin k) (a : Fin N ⊕ Fin N) (ha : f q a = .cdf) : 0 < forrelationGaussianUnmarkedCount f := by
  have h : marked f ⊂ Finset.univ :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨(q, a), Finset.mem_univ _, by simp [marked, ha]⟩
  have hc := Finset.card_lt_card h
  rw [Finset.card_univ] at hc
  exact Nat.sub_pos_of_lt hc

private theorem absorb_unmarkedCount_lt {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (q : Fin k) (a b : Fin N ⊕ Fin N) (ha : f q a = .cdf) :
    forrelationGaussianUnmarkedCount (forrelationGaussianAbsorb f q a b) < forrelationGaussianUnmarkedCount f := by
  have hder (g : ForrelationGaussianFactor) : g.derivative ≠ .cdf := by
    cases g <;> simp [ForrelationGaussianFactor.derivative]
  have hsub : marked f ⊆ marked (forrelationGaussianAbsorb f q a b) := by
    rintro ⟨r, c⟩ hc
    simp only [marked, Finset.mem_filter_univ] at hc ⊢
    by_cases hr : r = q
    · subst r
      by_cases hca : c = a
      · subst c
        simp [forrelationGaussianAbsorb]
      · by_cases hcb : c = b
        · subst c
          simp [forrelationGaussianAbsorb, hca, hder]
        · simpa [forrelationGaussianAbsorb, hca, hcb] using hc
    · simpa [forrelationGaussianAbsorb, hr] using hc
  have hnew : (q, a) ∈ marked (forrelationGaussianAbsorb f q a b) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (forrelationGaussianAbsorb f q a b) q a ≠ .cdf
    simp [forrelationGaussianAbsorb]
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
    ⟨(q, a), hnew, by simp [marked, ha]⟩)
  have hle := Finset.card_le_univ (s := marked (forrelationGaussianAbsorb f q a b))
  change Fintype.card (Fin k × (Fin N ⊕ Fin N)) - (marked (forrelationGaussianAbsorb f q a b)).card <
    Fintype.card (Fin k × (Fin N ⊕ Fin N)) - (marked f).card
  omega

private theorem mismatch_unmarkedCount_pos {N k : ℕ} {f : ForrelationGaussianProfile N k}
    (m : ForrelationGaussianMismatch f) : 0 < forrelationGaussianUnmarkedCount f := by
  cases m with
  | left q p a hblock hcdf hmark => exact unmarkedCount_pos f q (Sum.inl a) hcdf
  | right q p b hblock hcdf hmark => exact unmarkedCount_pos f q (Sum.inr b) hcdf

private theorem absorption_children {N k : ℕ} {f : ForrelationGaussianProfile N k}
    (S : Fin (k + 1) → Finset (Fin N)) (hf : f.Supported S) (m : ForrelationGaussianMismatch f)
    (step : ForrelationGaussianStep N k) (hs : step ∈ m.steps S) :
    (ForrelationGaussianStep.apply f step).Supported S ∧
      forrelationGaussianUnmarkedCount (ForrelationGaussianStep.apply f step) < forrelationGaussianUnmarkedCount f := by
  cases m with
  | left q p a hblock hcdf hmark =>
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hs
    have ha : a ∈ S q.castSucc := hblock ▸ (Finset.inr_mem_disjSum.mp (hf p (Sum.inr a) hmark))
    exact ⟨absorb_supported hf q (Finset.inl_mem_disjSum.mpr ha) (Finset.inr_mem_disjSum.mpr hb),
      absorb_unmarkedCount_lt f q (Sum.inl a) (Sum.inr b) hcdf⟩
  | right q p b hblock hcdf hmark =>
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    have hb : b ∈ S q.succ := hblock.symm ▸ (Finset.inl_mem_disjSum.mp (hf p (Sum.inl b) hmark))
    exact ⟨absorb_supported hf q (Finset.inr_mem_disjSum.mpr hb) (Finset.inl_mem_disjSum.mpr ha),
      absorb_unmarkedCount_lt f q (Sum.inr b) (Sum.inl a) hcdf⟩

private theorem configuration_mean_eq_sum_steps {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q)
    {f : ForrelationGaussianProfile N k} (hf : f.Supported S) (m : ForrelationGaussianMismatch f) :
    forrelationGaussianConfigurationMean H S t f =
      ∑ step ∈ m.steps S, step.coefficient H t *
        forrelationGaussianConfigurationMean H S t (step.apply f) := by
  cases m with
  | left q p a hblock hcdf hmark =>
    have ha : a ∈ S q.castSucc := hblock ▸ (Finset.inr_mem_disjSum.mp (hf p (Sum.inr a) hmark))
    rw [ForrelationGaussianMismatch.steps, Finset.sum_map]
    exact forrelation_gaussian_configuration_absorb_left H horth S t f q (ht q) a ha hcdf
  | right q p b hblock hcdf hmark =>
    have hb : b ∈ S q.succ := hblock.symm ▸ (Finset.inl_mem_disjSum.mp (hf p (Sum.inl b) hmark))
    rw [ForrelationGaussianMismatch.steps, Finset.sum_map]
    exact forrelation_gaussian_configuration_absorb_right H horth S t f q (ht q) b hb hcdf

/-- Enumerate absorption paths up to a bound on the number of steps. -/
def forrelationGaussianLeafPathsUpTo {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N)) :
    ℕ → ForrelationGaussianProfile N k → Multiset (List (ForrelationGaussianStep N k))
  | 0, _ => {[]}
  | fuel + 1, f => by
      classical
      exact if h : Nonempty (ForrelationGaussianMismatch f) then
        ((Classical.choice h).steps S).val.bind (fun step =>
          (forrelationGaussianLeafPathsUpTo S fuel (step.apply f)).map (List.cons step))
        else {[]}

/-- The terminating paths, counted with multiplicity. The mismatch choice only depends on the profile. -/
def forrelationGaussianLeafPaths {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (f : ForrelationGaussianProfile N k) : Multiset (List (ForrelationGaussianStep N k)) :=
  forrelationGaussianLeafPathsUpTo S (forrelationGaussianUnmarkedCount f) f

/-- The profile obtained by replaying the steps from the starting configuration. -/
def forrelationGaussianPathProfile {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (path : List (ForrelationGaussianStep N k)) : ForrelationGaussianProfile N k :=
  path.foldl ForrelationGaussianStep.apply f

/-- The weight of a branch relative to its root. -/
def forrelationGaussianPathWeight {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (t : Fin k → ℝ)
    (path : List (ForrelationGaussianStep N k)) : ℝ :=
  (path.map (fun step => step.coefficient H t)).prod

private theorem pathsUpTo_leaf {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N)) (fuel : ℕ)
    (f : ForrelationGaussianProfile N k) (hf : f.Supported S) (hcount : forrelationGaussianUnmarkedCount f ≤ fuel)
    (path : List (ForrelationGaussianStep N k)) (hp : path ∈ forrelationGaussianLeafPathsUpTo S fuel f) :
    (forrelationGaussianPathProfile f path).Supported S ∧
      ¬ Nonempty (ForrelationGaussianMismatch (forrelationGaussianPathProfile f path)) := by
  classical
  induction fuel generalizing f path with
  | zero =>
    have hnil : path = [] := by simpa only [forrelationGaussianLeafPathsUpTo, Multiset.mem_singleton] using hp
    subst path
    exact ⟨hf, fun ⟨m⟩ => (not_lt_of_ge hcount) (mismatch_unmarkedCount_pos m)⟩
  | succ fuel ih =>
    rw [forrelationGaussianLeafPathsUpTo] at hp
    by_cases hm : Nonempty (ForrelationGaussianMismatch f)
    · rw [dite_eq_left hm, Multiset.mem_bind] at hp
      obtain ⟨step, hs, hp⟩ := hp
      obtain ⟨tail, ht, rfl⟩ := Multiset.mem_map.mp hp
      obtain ⟨hfs, hlt⟩ := absorption_children S hf (Classical.choice hm) step hs
      exact ih (step.apply f) hfs (by omega) tail ht
    · rw [dite_eq_right hm, Multiset.mem_singleton] at hp
      subst path
      exact ⟨hf, hm⟩

/-- Every retained path ends in an inactive configuration. -/
theorem forrelation_gaussian_leaf_paths_terminal {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (f : ForrelationGaussianProfile N k) (hf : f.Supported S)
    (path : List (ForrelationGaussianStep N k)) (hp : path ∈ forrelationGaussianLeafPaths S f) :
    ¬ Nonempty (ForrelationGaussianMismatch (forrelationGaussianPathProfile f path)) :=
  (pathsUpTo_leaf S _ f hf (le_refl _) path hp).2

/-- A leaf profile still has all its marked coordinates on the original character support. -/
theorem forrelation_gaussian_leaf_paths_supported {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (f : ForrelationGaussianProfile N k) (hf : f.Supported S)
    (path : List (ForrelationGaussianStep N k)) (hp : path ∈ forrelationGaussianLeafPaths S f) :
    (forrelationGaussianPathProfile f path).Supported S :=
  (pathsUpTo_leaf S _ f hf (le_refl _) path hp).1

/-- Every step of a path expands a mismatch of the profile produced by its prefix. -/
inductive ForrelationGaussianPathValid {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N)) :
    ForrelationGaussianProfile N k → List (ForrelationGaussianStep N k) → Prop where
  | nil (f : ForrelationGaussianProfile N k) : ForrelationGaussianPathValid S f []
  | cons {f : ForrelationGaussianProfile N k} (m : ForrelationGaussianMismatch f)
      {step : ForrelationGaussianStep N k} (hs : step ∈ m.steps S) {tail : List (ForrelationGaussianStep N k)}
      (ht : ForrelationGaussianPathValid S (step.apply f) tail) :
      ForrelationGaussianPathValid S f (step :: tail)

private theorem pathsUpTo_valid {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N)) (fuel : ℕ)
    (f : ForrelationGaussianProfile N k) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPathsUpTo S fuel f) :
    ForrelationGaussianPathValid S f path := by
  classical
  induction fuel generalizing f path with
  | zero =>
    have hnil : path = [] := by simpa only [forrelationGaussianLeafPathsUpTo, Multiset.mem_singleton] using hp
    subst path
    exact .nil f
  | succ fuel ih =>
    rw [forrelationGaussianLeafPathsUpTo] at hp
    by_cases hm : Nonempty (ForrelationGaussianMismatch f)
    · rw [dite_eq_left hm, Multiset.mem_bind] at hp
      obtain ⟨step, hs, hp⟩ := hp
      obtain ⟨tail, ht, rfl⟩ := Multiset.mem_map.mp hp
      exact .cons (Classical.choice hm) hs (ih (step.apply f) tail ht)
    · rw [dite_eq_right hm, Multiset.mem_singleton] at hp
      subst path
      exact .nil f

/-- The enumerated leaf paths are valid sequences of mismatch expansions. -/
theorem forrelation_gaussian_leaf_paths_valid {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N))
    (f : ForrelationGaussianProfile N k) (path : List (ForrelationGaussianStep N k))
    (hp : path ∈ forrelationGaussianLeafPaths S f) : ForrelationGaussianPathValid S f path :=
  pathsUpTo_valid S _ f path hp

/-- Sum a finite multiset of branch contributions, with their multiplicities. -/
theorem forrelation_multiset_sum_map_bind {A B : Type} (s : Multiset A) (g : A → Multiset B) (w : B → ℝ) :
    ((s.bind g).map w).sum = (s.map (fun a => ((g a).map w).sum)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

private theorem pathsUpTo_mean {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q)
    (fuel : ℕ) (f : ForrelationGaussianProfile N k) (hf : f.Supported S) (hcount : forrelationGaussianUnmarkedCount f ≤ fuel) :
    forrelationGaussianConfigurationMean H S t f = ((forrelationGaussianLeafPathsUpTo S fuel f).map (fun path =>
      forrelationGaussianPathWeight H t path *
        forrelationGaussianConfigurationMean H S t (forrelationGaussianPathProfile f path))).sum := by
  classical
  induction fuel generalizing f with
  | zero => simp [forrelationGaussianLeafPathsUpTo, forrelationGaussianPathWeight, forrelationGaussianPathProfile]
  | succ fuel ih =>
    rw [forrelationGaussianLeafPathsUpTo]
    by_cases hm : Nonempty (ForrelationGaussianMismatch f)
    · rw [dite_eq_left hm, forrelation_multiset_sum_map_bind]
      rw [configuration_mean_eq_sum_steps H horth S t ht hf (Classical.choice hm)]
      apply Finset.sum_congr rfl
      intro step hs
      obtain ⟨hfs, hlt⟩ := absorption_children S hf (Classical.choice hm) step hs
      rw [ih (step.apply f) hfs (by omega)]
      simp only [Multiset.map_map, Function.comp_def, forrelationGaussianPathWeight, forrelationGaussianPathProfile,
        List.map_cons, List.prod_cons, List.foldl_cons, mul_assoc, Multiset.sum_map_mul_left]
    · simp [hm, forrelationGaussianPathWeight, forrelationGaussianPathProfile]

/-- Integration by parts expands the root expectation into the weighted sum of its inactive leaves. -/
theorem forrelation_gaussian_configuration_leaf_sum {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q)
    (f : ForrelationGaussianProfile N k) (hf : f.Supported S) :
    forrelationGaussianConfigurationMean H S t f = ((forrelationGaussianLeafPaths S f).map (fun path =>
      forrelationGaussianPathWeight H t path *
        forrelationGaussianConfigurationMean H S t (forrelationGaussianPathProfile f path))).sum :=
  pathsUpTo_mean H horth S t ht _ f hf (le_refl _)

/-- Proposition 5.5. For every initial coordinate choice, expand its
configuration into leaves with the product of the initial and path weights. -/
theorem forrelation_gaussian_chain_leaf_sum {N k : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ q, 0 < t q) :
    forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t =
      ∑ ab : (q : Fin k) → ForrelationLinkChoice S q,
        ((forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)).map (fun path =>
          ((∏ q, H (ab q).1.val (ab q).2.val / (1 + t q)) * forrelationGaussianPathWeight H t path) *
            forrelationGaussianConfigurationMean H S t
              (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path))).sum := by
  rw [forrelation_gaussian_chain_initial_configurations H horth S t ht]
  apply Finset.sum_congr rfl
  intro ab _
  rw [forrelation_gaussian_configuration_leaf_sum H horth S t (fun q => (ht q).le) _
    (forrelation_gaussian_initial_profile_supported S ab), ← Multiset.sum_map_mul_left]
  simp only [mul_assoc]

end
end
end QuantumMachineLearning.Papers.MassiveData26
