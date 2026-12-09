module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPotential

/-!
# Restricting a Forrelation expansion to the final marked coordinates

A mismatch is chosen from the current profile. The support only
restricts the allowed destinations. Marks persist along paths, so
deleting any destination outside a proposed final support does not
change the multiset of leaves supported there.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open scoped Classical

noncomputable section
@[expose] public section

/-- The support condition can be checked on the union of marks of each block. -/
theorem forrelation_gaussian_supported_iff_site_marks {N k : ℕ}
    (f : ForrelationGaussianProfile N k) (S : Fin (k + 1) → Finset (Fin N)) :
    f.Supported S ↔ ∀ z : ForrelationGaussianSite N k, f.mark z → z.2 ∈ S z.1 := by
  constructor
  · intro h z hz
    rcases hz with ⟨q, hq, hm⟩ | ⟨q, hq, hm⟩
    · exact hq ▸ Finset.inl_mem_disjSum.mp (h q (Sum.inl z.2) hm)
    · exact hq ▸ Finset.inr_mem_disjSum.mp (h q (Sum.inr z.2) hm)
  · intro h q c hc
    cases c with
    | inl a => exact Finset.inl_mem_disjSum.mpr (h (q.castSucc, a) (Or.inl ⟨q, rfl, hc⟩))
    | inr b => exact Finset.inr_mem_disjSum.mpr (h (q.succ, b) (Or.inr ⟨q, rfl, hc⟩))

private theorem step_preserves_mark {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (step : ForrelationGaussianStep N k) (z : ForrelationGaussianSite N k) (h : f.mark z) :
    (step.apply f).mark z := by
  cases step with
  | left q a b =>
    have ⟨hL, hR, _, _⟩ := forrelation_gaussian_step_marks f q a b z
    exact h.elim (fun hm => Or.inl (hL.mpr (Or.inl hm))) (fun hm => Or.inr (hR.mpr (Or.inl hm)))
  | right q a b =>
    have ⟨_, _, hL, hR⟩ := forrelation_gaussian_step_marks f q a b z
    exact h.elim (fun hm => Or.inl (hL.mpr (Or.inl hm))) (fun hm => Or.inr (hR.mpr (Or.inl hm)))

private theorem step_marks_destination {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (step : ForrelationGaussianStep N k) : (step.apply f).mark step.destination := by
  cases step with
  | left q a b =>
    exact Or.inr ((forrelation_gaussian_step_marks f q a b (q.succ, b)).2.1.mpr (Or.inr rfl))
  | right q a b =>
    exact Or.inl ((forrelation_gaussian_step_marks f q a b (q.castSucc, a)).2.2.1.mpr (Or.inr rfl))

/-- Replay preserves each mark of the initial profile. -/
theorem forrelation_gaussian_path_preserves_mark {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (path : List (ForrelationGaussianStep N k)) (z : ForrelationGaussianSite N k) (h : f.mark z) :
    (forrelationGaussianPathProfile f path).mark z := by
  induction path generalizing f with
  | nil => exact h
  | cons step tail ih => exact ih (step.apply f) (step_preserves_mark f step z h)

private theorem support_of_path_support {N k : ℕ} {J : Fin (k + 1) → Finset (Fin N)}
    {f : ForrelationGaussianProfile N k} {path : List (ForrelationGaussianStep N k)}
    (h : (forrelationGaussianPathProfile f path).Supported J) : f.Supported J :=
  (forrelation_gaussian_supported_iff_site_marks f J).mpr fun z hz =>
    (forrelation_gaussian_supported_iff_site_marks _ J).mp h z (forrelation_gaussian_path_preserves_mark f path z hz)

private theorem steps_on_smaller_support {N k : ℕ} {S J : Fin (k + 1) → Finset (Fin N)}
    (hJS : ∀ j, J j ⊆ S j) {f : ForrelationGaussianProfile N k} (m : ForrelationGaussianMismatch f) :
    m.steps J = (m.steps S).filter (fun step => step.destination.2 ∈ J step.destination.1) := by
  ext step
  cases m with
  | left q p a he hc hm =>
    simp only [ForrelationGaussianMismatch.steps, Finset.mem_filter]
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h
      exact ⟨Finset.mem_map.mpr ⟨b, hJS _ hb, rfl⟩, hb⟩
    · rintro ⟨h, hj⟩
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_map.mpr ⟨b, hj, rfl⟩
  | right q p b he hc hm =>
    simp only [ForrelationGaussianMismatch.steps, Finset.mem_filter]
    constructor
    · intro h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
      exact ⟨Finset.mem_map.mpr ⟨a, hJS _ ha, rfl⟩, ha⟩
    · rintro ⟨h, hj⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_map.mpr ⟨a, hj, rfl⟩

private theorem bind_filter_of_zero {A B : Type} (s : Multiset A) (g : A → Multiset B) (p : A → Prop)
    (h : ∀ a ∈ s, ¬p a → g a = 0) :
    s.bind g = (s.filter p).bind g := by
  rw [Multiset.bind_filter]
  apply Multiset.bind_congr
  intro a ha
  by_cases hp : p a
  · simp [hp]
  · simp [hp, h a ha hp]

/-- Restricting legal destinations preserves the multiset of paths
whose endpoint marks lie in the smaller support. -/
theorem forrelation_gaussian_paths_up_to_restrict {N k : ℕ} {S J : Fin (k + 1) → Finset (Fin N)}
    (hJS : ∀ j, J j ⊆ S j) (fuel : ℕ) (f : ForrelationGaussianProfile N k) :
    ((forrelationGaussianLeafPathsUpTo S fuel f).filter (fun path =>
      (forrelationGaussianPathProfile f path).Supported J)) =
      ((forrelationGaussianLeafPathsUpTo J fuel f).filter (fun path =>
        (forrelationGaussianPathProfile f path).Supported J)) := by
  induction fuel generalizing f with
  | zero => simp only [forrelationGaussianLeafPathsUpTo]
  | succ fuel ih =>
    rw [forrelationGaussianLeafPathsUpTo, forrelationGaussianLeafPathsUpTo]
    by_cases hm : Nonempty (ForrelationGaussianMismatch f)
    · simp only [dite_eq_left hm, Multiset.filter_bind, Multiset.filter_map, Function.comp_def,
        forrelationGaussianPathProfile, List.foldl_cons]
      rw [steps_on_smaller_support hJS, Finset.filter_val, Multiset.bind_filter]
      apply Multiset.bind_congr
      intro step _
      by_cases hd : step.destination.2 ∈ J step.destination.1
      · simp only [hd, ite_true]
        exact congrArg (Multiset.map (List.cons step)) (ih (step.apply f))
      · simp only [hd, ite_false, Multiset.map_eq_zero]
        apply Multiset.filter_eq_nil.2
        intro tail _ h
        exact hd ((forrelation_gaussian_supported_iff_site_marks _ J).mp h step.destination
          (forrelation_gaussian_path_preserves_mark _ tail _ (step_marks_destination f step)))
    · simp only [dite_eq_right hm]

/-- In a supported initial profile the restricted enumeration already has all its endpoints in that support. -/
theorem forrelation_gaussian_leaf_paths_restrict {N k : ℕ} {S J : Fin (k + 1) → Finset (Fin N)}
    (hJS : ∀ j, J j ⊆ S j) (f : ForrelationGaussianProfile N k) (hf : f.Supported J) :
    ((forrelationGaussianLeafPaths S f).filter (fun path =>
      (forrelationGaussianPathProfile f path).Supported J)) = forrelationGaussianLeafPaths J f := by
  have he := forrelation_gaussian_paths_up_to_restrict hJS (forrelationGaussianUnmarkedCount f) f
  change (forrelationGaussianLeafPaths S f).filter (fun path =>
      (forrelationGaussianPathProfile f path).Supported J) =
    (forrelationGaussianLeafPaths J f).filter (fun path =>
      (forrelationGaussianPathProfile f path).Supported J) at he
  rw [he]
  exact Multiset.filter_eq_self.2 (fun path hp => forrelation_gaussian_leaf_paths_supported J f hf path hp)

/-- A leaf contribution is indexed by its initial coordinates and absorption path. -/
abbrev ForrelationGaussianLeafWitness (N k : ℕ) :=
  (Fin k → Fin N × Fin N) × List (ForrelationGaussianStep N k)

private def rootCoordinates {N k : ℕ} {S : Fin (k + 1) → Finset (Fin N)}
    (ab : (q : Fin k) → ForrelationLinkChoice S q) : Fin k → Fin N × Fin N :=
  fun q => ((ab q).1.val, (ab q).2.val)

/-- The initial profile of a witness uses only the recorded coordinates. -/
def ForrelationGaussianLeafWitness.initialProfile {N k : ℕ}
    (w : ForrelationGaussianLeafWitness N k) : ForrelationGaussianProfile N k :=
  forrelationGaussianInitialProfile (fun _ => Finset.univ) (fun q =>
    (⟨(w.1 q).1, Finset.mem_univ _⟩, ⟨(w.1 q).2, Finset.mem_univ _⟩))

/-- The endpoint profile of a leaf witness. -/
def ForrelationGaussianLeafWitness.profile {N k : ℕ}
    (w : ForrelationGaussianLeafWitness N k) : ForrelationGaussianProfile N k :=
  forrelationGaussianPathProfile w.initialProfile w.2

/-- All leaf witnesses of one character, retaining path multiplicities. -/
def forrelationGaussianLeafWitnesses {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N)) :
    Multiset (ForrelationGaussianLeafWitness N k) :=
  (Finset.univ : Finset ((q : Fin k) → ForrelationLinkChoice S q)).val.bind fun ab =>
    (forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)).map
      (fun path => (fun q => ((ab q).1.val, (ab q).2.val), path))

private def rootEmbed {N k : ℕ} {S J : Fin (k + 1) → Finset (Fin N)} (hJS : ∀ j, J j ⊆ S j) :
    ((q : Fin k) → ForrelationLinkChoice J q) ↪ ((q : Fin k) → ForrelationLinkChoice S q) where
  toFun ab q :=
    (⟨(ab q).1.val, hJS _ (ab q).1.property⟩, ⟨(ab q).2.val, hJS _ (ab q).2.property⟩)
  inj' := by
    intro a b h
    funext q
    have hq := congrFun h q
    exact Prod.ext (Subtype.ext (congrArg (fun v => v.1.val) hq))
      (Subtype.ext (congrArg (fun v => v.2.val) hq))

private theorem supported_roots_eq {N k : ℕ} {S J : Fin (k + 1) → Finset (Fin N)}
    (hJS : ∀ j, J j ⊆ S j) :
    (Finset.univ : Finset ((q : Fin k) → ForrelationLinkChoice S q)).filter
      (fun ab => (forrelationGaussianInitialProfile S ab).Supported J) =
      (Finset.univ : Finset ((q : Fin k) → ForrelationLinkChoice J q)).map (rootEmbed hJS) := by
  ext ab
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    let rb (q : Fin k) : ForrelationLinkChoice J q :=
      (⟨(ab q).1.val, Finset.inl_mem_disjSum.mp (h q (Sum.inl (ab q).1.val)
        (by simp [forrelationGaussianInitialProfile]))⟩,
        ⟨(ab q).2.val, Finset.inr_mem_disjSum.mp (h q (Sum.inr (ab q).2.val)
          (by simp [forrelationGaussianInitialProfile]))⟩)
    exact ⟨rb, funext (fun q => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))⟩
  · rintro ⟨rb, rfl⟩
    exact forrelation_gaussian_initial_profile_supported J rb

/-- Restricting the character support preserves precisely the leaf witnesses
whose endpoint marks are supported on the smaller set. -/
theorem forrelation_gaussian_leaf_witnesses_restrict {N k : ℕ} {S J : Fin (k + 1) → Finset (Fin N)}
    (hJS : ∀ j, J j ⊆ S j) :
    (forrelationGaussianLeafWitnesses S).filter (fun w => w.profile.Supported J) =
      forrelationGaussianLeafWitnesses J := by
  unfold forrelationGaussianLeafWitnesses
  rw [Multiset.filter_bind]
  let g (ab : (q : Fin k) → ForrelationLinkChoice S q) :=
    ((forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)).map
      (fun path => (rootCoordinates ab, path))).filter
        (fun w : ForrelationGaussianLeafWitness N k => w.profile.Supported J)
  have hg (ab : (q : Fin k) → ForrelationLinkChoice S q) :
      g ab = ((forrelationGaussianLeafPaths S (forrelationGaussianInitialProfile S ab)).filter (fun path =>
        (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path).Supported J)).map
          (fun path => (rootCoordinates ab, path)) :=
    Multiset.filter_map (fun w : ForrelationGaussianLeafWitness N k => w.profile.Supported J) _ _
  change (Finset.univ : Finset ((q : Fin k) → ForrelationLinkChoice S q)).val.bind g = _
  rw [bind_filter_of_zero _ g (fun ab => (forrelationGaussianInitialProfile S ab).Supported J) (by
    intro ab _ hn
    rw [hg, Multiset.filter_eq_nil.2, Multiset.map_zero]
    intro path _ hp
    exact hn (support_of_path_support hp))]
  rw [← Finset.filter_val, supported_roots_eq hJS, Finset.map_val, Multiset.bind_map]
  apply Multiset.bind_congr
  intro ab _
  rw [hg]
  have he : forrelationGaussianInitialProfile S ((rootEmbed hJS) ab) = forrelationGaussianInitialProfile J ab := rfl
  rw [he]
  exact congrArg (Multiset.map (fun path => (rootCoordinates ab, path)))
    (forrelation_gaussian_leaf_paths_restrict hJS _ (forrelation_gaussian_initial_profile_supported J ab))

/-- The multiset of witnesses whose endpoint has exactly the given marked blocks. -/
def forrelationGaussianLeafWitnessesAt {N k : ℕ} (S J : Fin (k + 1) → Finset (Fin N)) :
    Multiset (ForrelationGaussianLeafWitness N k) :=
  (forrelationGaussianLeafWitnesses S).filter (fun w => forrelationGaussianMarkedBlock w.profile = J)

private theorem supported_of_marked_blocks {N k : ℕ} (f : ForrelationGaussianProfile N k)
    (J : Fin (k + 1) → Finset (Fin N)) (hJ : forrelationGaussianMarkedBlock f = J) : f.Supported J := by
  apply (forrelation_gaussian_supported_iff_site_marks f J).mpr
  intro z hz
  rw [← hJ]
  simpa only [forrelationGaussianMarkedBlock, Finset.mem_filter_univ, ForrelationGaussianProfile.mark,
    ForrelationGaussianProfile.leftMark, ForrelationGaussianProfile.rightMark] using hz

/-- The complete multiset for a fixed final marked union is independent of the ambient character. -/
theorem forrelation_gaussian_leaf_witnesses_at_restrict {N k : ℕ} {S J : Fin (k + 1) → Finset (Fin N)}
    (hJS : ∀ j, J j ⊆ S j) :
    forrelationGaussianLeafWitnessesAt S J = forrelationGaussianLeafWitnessesAt J J := by
  unfold forrelationGaussianLeafWitnessesAt
  rw [← forrelation_gaussian_leaf_witnesses_restrict hJS, Multiset.filter_filter]
  apply Multiset.filter_congr
  intro w _
  constructor
  · intro h
    exact ⟨h, supported_of_marked_blocks _ J h⟩
  · exact And.left

private theorem block_card_le {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N)) (q : Fin (k + 1)) :
    (J q).card ≤ max 1 (∑ j, (J j).card) :=
  (Finset.single_le_sum (f := fun j => (J j).card) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)).trans (le_max_right _ _)

private theorem steps_card_le {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N))
    {f : ForrelationGaussianProfile N k} (m : ForrelationGaussianMismatch f) :
    (m.steps J).card ≤ max 1 (∑ j, (J j).card) := by
  cases m with
  | left q p a hq ha hb =>
    simpa only [ForrelationGaussianMismatch.steps, Finset.card_map] using block_card_le J q.succ
  | right q p b hq ha hb =>
    simpa only [ForrelationGaussianMismatch.steps, Finset.card_map] using block_card_le J q.castSucc

private theorem cons_length_le_succ {A : Type} (a : A) (p : List A) (m : ℕ) :
    (a :: p).length ≤ m + 1 ↔ p.length ≤ m := by simp

/-- With a uniform bound on the number of children, the truncated multiset
of leaf paths of length at most `m` has at most that bound to the power `m` entries. -/
theorem forrelation_gaussian_short_path_card_le {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N))
    (m fuel : ℕ) (f : ForrelationGaussianProfile N k) :
    ((forrelationGaussianLeafPathsUpTo J fuel f).filter (fun path => path.length ≤ m)).card ≤
      (max 1 (∑ j, (J j).card)) ^ m := by
  let C := max 1 (∑ j, (J j).card)
  have hC : 1 ≤ C := le_max_left _ _
  have hnil (n : ℕ) : (({[]} : Multiset (List (ForrelationGaussianStep N k))).filter
      (fun path => path.length ≤ n)).card ≤ C ^ n :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simpa only [Multiset.card_singleton] using
      (one_le_pow₀ (n := n) hC))
  change _ ≤ C ^ m
  induction m generalizing fuel f with
  | zero =>
    cases fuel with
    | zero => exact hnil 0
    | succ fuel =>
      rw [forrelationGaussianLeafPathsUpTo]
      by_cases hm : Nonempty (ForrelationGaussianMismatch f)
      · simp [hm, Multiset.filter_bind, Multiset.filter_map]
      · rw [dite_eq_right hm]
        exact hnil 0
  | succ m ih =>
    cases fuel with
    | zero => exact hnil (m + 1)
    | succ fuel =>
      rw [forrelationGaussianLeafPathsUpTo]
      by_cases hm : Nonempty (ForrelationGaussianMismatch f)
      · simp only [dite_eq_left hm, Multiset.filter_bind, Multiset.filter_map, Function.comp_def,
          cons_length_le_succ, Multiset.card_bind, Multiset.card_map]
        let A := (Classical.choice hm).steps J
        change (∑ step ∈ A, ((forrelationGaussianLeafPathsUpTo J fuel (step.apply f)).filter
          (fun path => path.length ≤ m)).card) ≤ C ^ (m + 1)
        calc
          _ ≤ ∑ _step ∈ A, C ^ m := Finset.sum_le_sum (fun step _ => ih fuel (step.apply f))
          _ = A.card * C ^ m := by simp
          _ ≤ C ^ (m + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ (steps_card_le J (Classical.choice hm))
      · rw [dite_eq_right hm]
        exact hnil (m + 1)

private theorem card_filter_mono {A : Type} (s : Multiset A) (p q : A → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ s, p a → q a) : (s.filter p).card ≤ (s.filter q).card := by
  have he : (s.filter q).filter p = s.filter p := by
    rw [Multiset.filter_filter]
    apply Multiset.filter_congr
    intro a ha
    exact ⟨And.left, fun hp => ⟨hp, h a ha hp⟩⟩
  rw [← he]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

private theorem root_choice_card_le {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N)) :
    Fintype.card ((q : Fin k) → ForrelationLinkChoice J q) ≤ (max 1 (∑ j, (J j).card)) ^ (2 * k) := by
  let C := max 1 (∑ j, (J j).card)
  change _ ≤ C ^ (2 * k)
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _q : Fin k, C ^ 2 := by
      apply Finset.prod_le_prod
      intro q _
      simp only [ForrelationLinkChoice, Fintype.card_prod, Fintype.card_coe, pow_two]
      exact Nat.mul_le_mul (block_card_le J q.castSucc) (block_card_le J q.succ)
    _ = _ := by simp [← pow_mul]

private theorem witness_short_path_card_le {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N)) (m : ℕ) :
    ((forrelationGaussianLeafWitnesses J).filter (fun w => w.2.length ≤ m)).card ≤
      (max 1 (∑ j, (J j).card)) ^ (2 * k + m) := by
  let C := max 1 (∑ j, (J j).card)
  unfold forrelationGaussianLeafWitnesses
  simp only [Multiset.filter_bind, Multiset.filter_map, Multiset.card_bind, Multiset.card_map, Function.comp_def]
  change (∑ ab : (q : Fin k) → ForrelationLinkChoice J q,
    ((forrelationGaussianLeafPaths J (forrelationGaussianInitialProfile J ab)).filter
      (fun path => path.length ≤ m)).card) ≤ C ^ (2 * k + m)
  calc
    _ ≤ ∑ _ab : (q : Fin k) → ForrelationLinkChoice J q, C ^ m :=
      Finset.sum_le_sum (fun ab _ => forrelation_gaussian_short_path_card_le J m _ _)
    _ = Fintype.card ((q : Fin k) → ForrelationLinkChoice J q) * C ^ m := by simp
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (root_choice_card_le J)

private theorem witness_at_short {N k : ℕ} (J : Fin (k + 1) → Finset (Fin N))
    (w : ForrelationGaussianLeafWitness N k) (hw : w ∈ forrelationGaussianLeafWitnessesAt J J) :
    w.2.length ≤ ∑ j, (J j).card := by
  obtain ⟨hm, hJ⟩ := Multiset.mem_filter.mp hw
  obtain ⟨ab, _, hw⟩ := Multiset.mem_bind.mp hm
  obtain ⟨path, hp, rfl⟩ := Multiset.mem_map.mp hw
  have hl := forrelation_gaussian_leaf_path_length_le J _ path hp
  change forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile J ab) path)
    = J at hJ
  simp only [hJ] at hl
  exact hl

/-- Lemma 5.10's path multiplicity bound. Fixed final marks reduce the
branching factor to the size of their union, and the depth is at most that size. -/
theorem forrelation_gaussian_leaf_witnesses_at_card_le {N k : ℕ} (hk : 0 < k)
    {S J : Fin (k + 1) → Finset (Fin N)} (hJS : ∀ j, J j ⊆ S j) :
    (forrelationGaussianLeafWitnessesAt S J).card ≤ (k + 1) ^ (6 * ∑ j, (J j).card) := by
  rw [forrelation_gaussian_leaf_witnesses_at_restrict hJS]
  by_cases hzero : forrelationGaussianLeafWitnessesAt J J = 0
  · simp [hzero]
  · let n := ∑ j, (J j).card
    obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hzero
    obtain ⟨hm, hJ⟩ := Multiset.mem_filter.mp hw
    obtain ⟨ab, _, hw⟩ := Multiset.mem_bind.mp hm
    obtain ⟨path, hp, rfl⟩ := Multiset.mem_map.mp hw
    change forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile J ab) path)
      = J at hJ
    have hsize := forrelation_gaussian_initial_leaf_size_and_depth hk J ab path hp
    simp only [hJ] at hsize
    have hmin : k + 1 ≤ n := hsize.1
    have hmax : n ≤ (k + 1) * k := hsize.2.1
    have hn : max 1 n = n := max_eq_right (by omega)
    have hle : (forrelationGaussianLeafWitnessesAt J J).card ≤
        ((forrelationGaussianLeafWitnesses J).filter (fun a => a.2.length ≤ n)).card :=
      card_filter_mono (forrelationGaussianLeafWitnesses J) (fun a => forrelationGaussianMarkedBlock a.profile = J)
        (fun a => a.2.length ≤ n) (fun a ha he => witness_at_short J a (Multiset.mem_filter.mpr ⟨ha, he⟩))
    calc
      _ ≤ (max 1 n) ^ (2 * k + n) := hle.trans (witness_short_path_card_le J n)
      _ ≤ ((k + 1) ^ 2) ^ (2 * k + n) := by
        rw [hn, pow_two]
        exact Nat.pow_le_pow_left (hmax.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))) _
      _ ≤ (k + 1) ^ (6 * n) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The initial and branch coefficients times the marked factors of a leaf. -/
def ForrelationGaussianLeafWitness.weight {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (t : Fin k → ℝ)
    (w : ForrelationGaussianLeafWitness N k) (record : Fin k → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((∏ q, H (w.1 q).1 (w.1 q).2 / (1 + t q)) * forrelationGaussianPathWeight H t w.2) *
    forrelationGaussianLeafFactors H t w.profile record

/-- The dimension factor removed from the coefficient of a marked union of size `n`. -/
def forrelationGaussianDimensionFactor (N k n : ℕ) : ℝ :=
  ((Real.sqrt (N : ℝ))⁻¹) ^ ((n : ℝ) * ((k : ℝ) / (k + 1)))

/-- The normalized sum of the weights of leaves with one final marked union. -/
def forrelationGaussianGroupedWeight {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (t : Fin k → ℝ)
    (S J : Fin (k + 1) → Finset (Fin N)) (record : Fin k → EuclideanSpace ℝ (Fin N)) : ℝ :=
  ((forrelationGaussianLeafWitnessesAt S J).map (fun w => w.weight H t record)).sum /
    forrelationGaussianDimensionFactor N k (∑ j, (J j).card)

/-- The normalized grouped coefficient is determined by the final marked union and the Gaussian record. -/
theorem forrelation_gaussian_grouped_weight_restrict {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (t : Fin k → ℝ) {S J : Fin (k + 1) → Finset (Fin N)} (hJS : ∀ j, J j ⊆ S j)
    (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    forrelationGaussianGroupedWeight H t S J record = forrelationGaussianGroupedWeight H t J J record := by
  simp only [forrelationGaussianGroupedWeight, forrelation_gaussian_leaf_witnesses_at_restrict hJS]

/-- The additional dimension factor for degrees that are not multiples of
the number of blocks. -/
def forrelationGaussianDegreeFactor (N k n : ℕ) : ℝ :=
  if (k + 1) ∣ n then 1 else ((Real.sqrt (N : ℝ))⁻¹) ^ ((1 : ℝ) / (k + 1))

/-- The decay factor is nonnegative at every degree. -/
theorem forrelation_gaussian_degree_factor_nonneg (N k n : ℕ) :
    0 ≤ forrelationGaussianDegreeFactor N k n := by
  unfold forrelationGaussianDegreeFactor
  split_ifs <;> positivity

/-- At positive dimension the factor can only decrease the coefficient bound. -/
theorem forrelation_gaussian_degree_factor_le_one {N k n : ℕ} (hN : 0 < N) :
    forrelationGaussianDegreeFactor N k n ≤ 1 := by
  unfold forrelationGaussianDegreeFactor
  split_ifs
  · exact le_rfl
  · have hNone : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact Real.rpow_le_one
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (inv_le_one_of_one_le₀ (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hNone))
      (by positivity)

private theorem witness_weight_at_bound {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    (S J : Fin (k + 1) → Finset (Fin N)) (w : ForrelationGaussianLeafWitness N k)
    (hw : w ∈ forrelationGaussianLeafWitnessesAt S J) (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    k + 1 ≤ ∑ j, (J j).card ∧
      |w.weight H t record| ≤
        forrelationGaussianDimensionFactor N k (∑ j, (J j).card) *
          forrelationGaussianDegreeFactor N k (∑ j, (J j).card) * (4 * ((k : ℝ) + 1)) ^ (2 * k) := by
  obtain ⟨hm, hJ⟩ := Multiset.mem_filter.mp hw
  obtain ⟨ab, _, hw⟩ := Multiset.mem_bind.mp hm
  obtain ⟨path, hp, rfl⟩ := Multiset.mem_map.mp hw
  change forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path)
    = J at hJ
  refine ⟨?_, ?_⟩
  · simpa only [hJ] using (forrelation_gaussian_initial_leaf_size_and_depth hk S ab path hp).1
  · have he : ForrelationGaussianLeafWitness.profile ((fun q => ((ab q).1.val, (ab q).2.val)), path) =
        forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path := rfl
    by_cases hdvd : (k + 1) ∣ ∑ j, (J j).card
    · simpa only [ForrelationGaussianLeafWitness.weight, forrelationGaussianDimensionFactor, he, hJ,
        forrelationGaussianDegreeFactor, hdvd, ite_true, mul_one] using
        forrelation_gaussian_initial_leaf_weight_abs_le hN hk H hflat S t ht ab path hp record
    · have hD := forrelation_gaussian_initial_leaf_defect_pos_of_not_dvd S ab path hp
        (by simpa only [hJ] using hdvd)
      have hcov := forrelation_gaussian_initial_leaf_covariance_power_of_defect_pos hN H hflat S t ht ab path hp hD
      have hfactors := forrelation_gaussian_initial_leaf_factors_abs_le H S t (fun q => (ht q).1) ab path hp record
      simp only [ForrelationGaussianLeafWitness.weight, he, forrelationGaussianDimensionFactor,
        forrelationGaussianDegreeFactor, hdvd, ite_false]
      rw [abs_mul]
      dsimp only at hcov hfactors
      rw [hJ] at hcov
      exact mul_le_mul hcov hfactors (abs_nonneg _) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _))

private theorem grouped_weight_abs_le_of_witness {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (t : Fin k → ℝ)
    {S J : Fin (k + 1) → Finset (Fin N)} (hJS : ∀ j, J j ⊆ S j)
    (record : Fin k → EuclideanSpace ℝ (Fin N)) (A : ℝ) (hA : 0 ≤ A)
    (hwitness : ∀ a ∈ forrelationGaussianLeafWitnessesAt S J,
      k + 1 ≤ ∑ j, (J j).card ∧ |a.weight H t record| ≤ A * (4 * ((k : ℝ) + 1)) ^ (2 * k)) :
    |forrelationGaussianGroupedWeight H t S J record| *
      forrelationGaussianDimensionFactor N k (∑ j, (J j).card) ≤
        (4 * ((k : ℝ) + 1)) ^ (8 * ∑ j, (J j).card) * A := by
  let M := forrelationGaussianLeafWitnessesAt S J
  let n := ∑ j, (J j).card
  let R := forrelationGaussianDimensionFactor N k n
  let B : ℝ := 4 * ((k : ℝ) + 1)
  have hR : 0 < R := by
    unfold R forrelationGaussianDimensionFactor
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    exact Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hNr)) _
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) k]
  change |(M.map (fun w => w.weight H t record)).sum / R| * R ≤ B ^ (8 * n) * A
  rw [abs_div, abs_of_pos hR, div_mul_cancel₀ _ hR.ne']
  by_cases hzero : M = 0
  · simpa only [hzero, Multiset.map_zero, Multiset.sum_zero, abs_zero] using
      mul_nonneg (pow_nonneg (zero_le_one.trans hB) (8 * n)) hA
  · obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hzero
    have hmin : k + 1 ≤ n := (hwitness w hw).1
    have hcount : (M.card : ℝ) ≤ ((k : ℝ) + 1) ^ (6 * n) := by
      exact_mod_cast forrelation_gaussian_leaf_witnesses_at_card_le hk hJS
    have hcount' : (M.card : ℝ) ≤ B ^ (6 * n) :=
      hcount.trans (pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) k]) _)
    calc
      _ ≤ (M.map (fun a => |a.weight H t record|)).sum := by
        simpa only [Multiset.map_map, Function.comp_def] using
          (Multiset.abs_sum_le_sum_abs (s := M.map (fun a => a.weight H t record)))
      _ ≤ (M.map (fun _ => A * B ^ (2 * k))).sum :=
        Multiset.sum_map_le_sum_map _ _ (fun a ha => (hwitness a ha).2)
      _ = (M.card : ℝ) * (A * B ^ (2 * k)) := by simp [nsmul_eq_mul]
      _ ≤ B ^ (6 * n) * (A * B ^ (2 * k)) := mul_le_mul_of_nonneg_right hcount' (by positivity)
      _ = B ^ (6 * n + 2 * k) * A := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by omega)) hA

/-- Lemma 5.10 with the additional dimension decay shared by all witnesses
when the marked union size is not a multiple of the number of blocks. -/
theorem forrelation_gaussian_grouped_weight_abs_le_with_degree_factor {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    {S J : Fin (k + 1) → Finset (Fin N)} (hJS : ∀ j, J j ⊆ S j)
    (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    |forrelationGaussianGroupedWeight H t S J record| ≤
      (4 * ((k : ℝ) + 1)) ^ (8 * ∑ j, (J j).card) *
        forrelationGaussianDegreeFactor N k (∑ j, (J j).card) := by
  let n := ∑ j, (J j).card
  let R := forrelationGaussianDimensionFactor N k n
  let A := forrelationGaussianDegreeFactor N k n
  have hR : 0 < R := by
    unfold R forrelationGaussianDimensionFactor
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    exact Real.rpow_pos_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hNr)) _
  apply (mul_le_mul_iff_left₀ hR).mp
  calc
    _ ≤ (4 * ((k : ℝ) + 1)) ^ (8 * n) * (R * A) :=
      grouped_weight_abs_le_of_witness hN hk H t hJS record (R * A)
        (mul_nonneg hR.le (forrelation_gaussian_degree_factor_nonneg N k n))
        (fun a ha => witness_weight_at_bound hN hk H hflat t ht S J a ha record)
    _ = _ := by ring

/-- The unnormalized grouped coefficient carries the dimension power
determined by the adjacent marked block sizes. -/
theorem forrelation_gaussian_grouped_weight_abs_le_by_adjacent_max {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    {S J : Fin (k + 1) → Finset (Fin N)} (hJS : ∀ j, J j ⊆ S j)
    (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    |forrelationGaussianGroupedWeight H t S J record| *
      forrelationGaussianDimensionFactor N k (∑ j, (J j).card) ≤
      (4 * ((k : ℝ) + 1)) ^ (8 * ∑ j, (J j).card) *
        ((Real.sqrt (N : ℝ))⁻¹) ^ forrelationGaussianAdjacentMaxSum J := by
  refine grouped_weight_abs_le_of_witness hN hk H t hJS record _ (by positivity) ?_
  intro a ha
  obtain ⟨hm, hJ⟩ := Multiset.mem_filter.mp ha
  obtain ⟨ab, _, hw⟩ := Multiset.mem_bind.mp hm
  obtain ⟨path, hp, rfl⟩ := Multiset.mem_map.mp hw
  change forrelationGaussianMarkedBlock (forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path)
    = J at hJ
  refine ⟨?_, ?_⟩
  · simpa only [hJ] using (forrelation_gaussian_initial_leaf_size_and_depth hk S ab path hp).1
  · have he : ForrelationGaussianLeafWitness.profile ((fun q => ((ab q).1.val, (ab q).2.val)), path) =
        forrelationGaussianPathProfile (forrelationGaussianInitialProfile S ab) path := rfl
    have hcov := forrelation_gaussian_initial_leaf_covariance_power_by_adjacent_max hN H hflat S t ht ab path hp
    have hfactors := forrelation_gaussian_initial_leaf_factors_abs_le H S t (fun q => (ht q).1) ab path hp record
    dsimp only at hcov
    rw [hJ] at hcov
    rw [ForrelationGaussianLeafWitness.weight, he, abs_mul]
    exact mul_le_mul hcov hfactors (abs_nonneg _) (by positivity)

/-- The normalized grouped coefficient satisfies the bound of Lemma 5.10
with exponent eight times the number of marked coordinates. -/
theorem forrelation_gaussian_grouped_weight_abs_le {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (H : Matrix (Fin N) (Fin N) ℝ) (hflat : ∀ i j, H i j ^ 2 = (N : ℝ)⁻¹)
    (t : Fin k → ℝ) (ht : ∀ q, 0 ≤ t q ∧ t q ≤ 1)
    {S J : Fin (k + 1) → Finset (Fin N)} (hJS : ∀ j, J j ⊆ S j)
    (record : Fin k → EuclideanSpace ℝ (Fin N)) :
    |forrelationGaussianGroupedWeight H t S J record| ≤ (4 * ((k : ℝ) + 1)) ^ (8 * ∑ j, (J j).card) := by
  refine (forrelation_gaussian_grouped_weight_abs_le_with_degree_factor hN hk H hflat t ht hJS record).trans ?_
  exact mul_le_of_le_one_right (by positivity) (forrelation_gaussian_degree_factor_le_one hN)

end
end
end QuantumMachineLearning.Papers.MassiveData26
