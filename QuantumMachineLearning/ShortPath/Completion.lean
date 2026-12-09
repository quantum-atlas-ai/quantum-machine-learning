module

public import QuantumMachineLearning.ShortPath.SparseER
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
-/

set_option autoImplicit false

open scoped BigOperators

namespace ShortPath

noncomputable section

/-- A side crosses exactly the loop-free edges with one endpoint on each side. -/
def splits {n : ℕ} (a : Finset (Fin n)) (e : Edge n) : Prop :=
  ∃ u ∈ a, u ∈ e.val ∧ ∃ v ∉ a, v ∈ e.val

local instance {n : ℕ} (a : Finset (Fin n)) (e : Edge n) : Decidable (splits a e) :=
  Classical.propDecidable _

/-- The endpoint predicate agrees with the bipartite edge representation. -/
theorem splits_iff_between {n : ℕ} (a : Finset (Fin n)) (e : Edge n) :
    splits a e ↔ e ∈ between a aᶜ disjoint_compl_right := by
  rw [mem_between]
  simp only [Finset.mem_compl, splits]
  exact ⟨fun ⟨u, hu, hu', v, hv, hv'⟩ => ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩,
    fun ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ => ⟨u, hu, hu', v, hv, hv'⟩⟩

/-- The balanced binomial ratio for one prescribed ordered orientation. -/
theorem balanced_choose_ratio (r : ℕ) (hr : 1 ≤ r) :
    (2 * ((2 * r - 2).choose (r - 1)) : ℝ) =
      (↑((2 * r).choose r) : ℝ) * ((r : ℝ) / (2 * r - 1)) := by
  have h₁ := Nat.add_one_mul_choose_eq (2 * r - 2) (r - 1)
  rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega, show r - 1 + 1 = r by omega] at h₁
  have h₂ := Nat.choose_mul_succ_eq (2 * r - 1) r
  rw [show 2 * r - 1 + 1 = 2 * r by omega, show 2 * r - r = r by omega] at h₂
  have h₁' : (↑(2 * r - 1) : ℝ) * (↑((2 * r - 2).choose (r - 1)) : ℝ) =
      (↑((2 * r - 1).choose r) : ℝ) * r := by exact_mod_cast h₁
  have h₂' : (↑((2 * r - 1).choose r) : ℝ) * (2 * r) =
      (↑((2 * r).choose r) : ℝ) * r := by exact_mod_cast h₂
  have hnat : 1 ≤ 2 * r := by omega
  rw [Nat.cast_sub hnat] at h₁'
  push_cast at h₁'
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [← mul_div_assoc]
  apply (eq_div_iff (show (2 * (r : ℝ) - 1) ≠ 0 by linarith)).2
  nlinarith only [h₁', h₂']

/-- The number of r-subsets of R placing u inside and v outside. -/
theorem oriented_cut_count {n r : ℕ} (R : Finset (Fin n)) (hR : R.card = 2 * r)
    (hr : 1 ≤ r) {u v : Fin n} (huv : u ≠ v) (hu : u ∈ R) (hv : v ∈ R) :
    ((R.powersetCard r).filter fun a => u ∈ a ∧ v ∉ a).card =
      (2 * r - 2).choose (r - 1) := by
  have heq : ((R.powersetCard r).filter fun a => u ∈ a ∧ v ∉ a) =
      (((R.erase v).powersetCard r).filter fun a => ({u} : Finset (Fin n)) ⊆ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.singleton_subset_iff]
    constructor
    · rintro ⟨⟨ha, hc⟩, huu, hvv⟩
      exact ⟨⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hvv (h ▸ hx), ha hx⟩, hc⟩, huu⟩
    · rintro ⟨⟨ha, hc⟩, huu⟩
      exact ⟨⟨ha.trans (Finset.erase_subset _ _), hc⟩, huu, fun hvv =>
        (Finset.mem_erase.mp (ha hvv)).1 rfl⟩
  rw [heq, Finset.card_filter_powersetCard_subset]
  · rw [Finset.card_erase_of_mem hv, hR, Finset.card_singleton,
      show 2 * r - 1 - 1 = 2 * r - 2 by omega]
  · exact Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨huv, hu⟩)
  · simpa using hr

/-- Every edge inside the residual vertices has the same exact balanced cut
count, with both orientations counted. -/
theorem split_cut_count {n r : ℕ} (R : Finset (Fin n)) (hR : R.card = 2 * r)
    (hr : 1 ≤ r) (e : Edge n) (he : endpoints e ⊆ R) :
    ((R.powersetCard r).filter fun a => splits a e).card =
      2 * (2 * r - 2).choose (r - 1) := by
  classical
  let u := e.val.out.1
  let v := e.val.out.2
  have hpair : e.val = s(u, v) := (Sym2.mk_fst_out_snd_out e.val).symm
  have huv : u ≠ v := by
    have hp := e.property
    change e.val ∈ (⊤ : SimpleGraph (Fin n)).edgeSet at hp
    rw [hpair, SimpleGraph.mem_edgeSet] at hp
    exact hp
  have hu : u ∈ R := he (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem _))
  have hv : v ∈ R := he (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem _))
  let S := R.powersetCard r
  have hs (a : Finset (Fin n)) : splits a e ↔ (u ∈ a ∧ v ∉ a) ∨ (v ∈ a ∧ u ∉ a) := by
    unfold splits
    rw [hpair]
    simp only [Sym2.mem_iff]
    constructor
    · rintro ⟨w, hw, hwu | hwv, z, hz, hzu | hzv⟩
      · exact (hz (hzu.trans hwu.symm ▸ hw)).elim
      · exact Or.inl ⟨hwu ▸ hw, fun h => hz (hzv.symm ▸ h)⟩
      · exact Or.inr ⟨hwv ▸ hw, fun h => hz (hzu.symm ▸ h)⟩
      · exact (hz (hzv.trans hwv.symm ▸ hw)).elim
    · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
      · exact ⟨u, h₁, Or.inl rfl, v, h₂, Or.inr rfl⟩
      · exact ⟨v, h₁, Or.inr rfl, u, h₂, Or.inl rfl⟩
  have hS : (S.filter fun a => splits a e) =
      (S.filter fun a => u ∈ a ∧ v ∉ a) ∪ (S.filter fun a => v ∈ a ∧ u ∉ a) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union, hs]
    tauto
  have hdis : Disjoint (S.filter fun a => u ∈ a ∧ v ∉ a)
      (S.filter fun a => v ∈ a ∧ u ∉ a) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.1
  change (S.filter fun a => splits a e).card = _
  rw [hS, Finset.card_union_of_disjoint hdis]
  dsimp only [S]
  rw [oriented_cut_count R hR hr huv hu hv, oriented_cut_count R hR hr huv.symm hv hu]
  omega

/-- Score of a side on a finite set of present edges. -/
def scoreOn {n : ℕ} (E : Finset (Edge n)) (a : Finset (Fin n)) : ℝ :=
  ∑ e ∈ E, indicator (splits a e)

/-- The sum of residual cut scores is the number of cuts times the exact
balanced average. -/
theorem balanced_score_sum {n r : ℕ} (R : Finset (Fin n)) (hR : R.card = 2 * r)
    (hr : 1 ≤ r) (E : Finset (Edge n)) (hEnd : ∀ e ∈ E, endpoints e ⊆ R) :
    ∑ a ∈ R.powersetCard r, scoreOn E a =
      ((R.powersetCard r).card : ℝ) * ((E.card : ℝ) * ((r : ℝ) / (2 * r - 1))) := by
  classical
  let C := R.powersetCard r
  have hcount (e : Edge n) (he : e ∈ E) :
      ∑ b ∈ C, indicator (splits b e) =
        (C.card : ℝ) * ((r : ℝ) / (2 * r - 1)) := by
    simp only [indicator, Finset.sum_boole]
    dsimp only [C]
    rw [split_cut_count R hR hr e (hEnd e he), Finset.card_powersetCard, hR]
    push_cast
    exact balanced_choose_ratio r hr
  change ∑ b ∈ C, scoreOn E b =
    (C.card : ℝ) * ((E.card : ℝ) * ((r : ℝ) / (2 * r - 1)))
  rw [show (∑ b ∈ C, scoreOn E b) = ∑ e ∈ E, ∑ b ∈ C, indicator (splits b e)
    from Finset.sum_comm]
  rw [Finset.sum_congr rfl hcount]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- A balanced cut of the residual vertices attains at least the uniform
balanced average. -/
theorem residual_bisection {n r : ℕ} (R : Finset (Fin n)) (hR : R.card = 2 * r)
    (hr : 1 ≤ r) (E : Finset (Edge n)) (hEnd : ∀ e ∈ E, endpoints e ⊆ R) :
    ∃ a, a ⊆ R ∧ a.card = r ∧ (E.card : ℝ) * ((r : ℝ) / (2 * r - 1)) ≤ scoreOn E a := by
  classical
  let C := R.powersetCard r
  have hn : C.Nonempty := Finset.powersetCard_nonempty.mpr (by omega)
  obtain ⟨a, ha, hbest⟩ := Finset.exists_max_image C (scoreOn E) hn
  have hsum : ∑ b ∈ C, scoreOn E b =
      (C.card : ℝ) * ((E.card : ℝ) * ((r : ℝ) / (2 * r - 1))) :=
    balanced_score_sum R hR hr E hEnd
  have hb := Finset.sum_le_sum hbest
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hb
  have hpos : (0 : ℝ) < C.card := by exact_mod_cast hn.card_pos
  exact ⟨a, (Finset.mem_powersetCard.mp ha).1, (Finset.mem_powersetCard.mp ha).2,
    le_of_mul_le_mul_left hb hpos⟩

/-- The arithmetic cut score equals the number of present edges split by its side. -/
theorem cutScore_eq_scoreOn {m : ℕ} (g : Edge (2 * m) → Bool) (x : Slice m) :
    cutScore g x = scoreOn (Finset.univ.filter fun e => g e = true) x.val := by
  classical
  have h (e : Edge (2 * m)) : e ∈ crossEdges x ↔ splits x.val e :=
    (splits_iff_between x.val e).symm
  have heq : (crossEdges x).filter (fun e => g e = true) =
      (Finset.univ.filter fun e => g e = true).filter (fun e => splits x.val e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
    tauto
  simp only [cutScore, edgeCountOn, scoreOn, indicator, Finset.sum_boole, heq]

/-- Under the actual uniform law on the slice, the mean is E m/(2m−1). -/
theorem uniform_cut_mean {m : ℕ} (hm : 1 ≤ m) (g : Edge (2 * m) → Bool) :
    mean (uniform (Slice m)) (cutScore g) = totalEdges g * ((m : ℝ) / (2 * m - 1)) := by
  classical
  let R : Finset (Fin (2 * m)) := Finset.univ
  let E := (Finset.univ : Finset (Edge (2 * m))).filter fun e => g e = true
  have hR : R.card = 2 * m := by simp [R]
  have hsub (a : Finset (Fin (2 * m))) : a ∈ R.powersetCard m ↔ a.card = m := by simp [R]
  have hcard : Fintype.card (Slice m) = (R.powersetCard m).card :=
    Fintype.card_of_subtype _ hsub
  have hE : totalEdges g = E.card := by simp [totalEdges, edgeCountOn, E]
  have hsum := balanced_score_sum R hR hm E (fun e _ => by simp [R])
  change (∑ x : Slice m, (Fintype.card (Slice m) : ℝ)⁻¹ * cutScore g x) = _
  simp_rw [cutScore_eq_scoreOn]
  change (∑ x : Slice m, (Fintype.card (Slice m) : ℝ)⁻¹ * scoreOn E x.val) = _
  rw [← Finset.mul_sum, ← Finset.sum_subtype _ hsub, hsum, hE, hcard]
  have hpos : (0 : ℝ) < (R.powersetCard m).card := by
    exact_mod_cast (Finset.powersetCard_nonempty.mpr (by omega : m ≤ R.card)).card_pos
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Adding one endpoint from each isolated component to each side preserves
balance and gains the full isolated-edge count in addition to the residual average. -/
theorem complete_isolated_edges {m : ℕ} (g : Edge (2 * m) → Bool) :
    isolatedCount g + (totalEdges g - isolatedCount g) * ((m : ℝ) / (2 * m - 1)) ≤ maxCut g := by
  classical
  let P := (Finset.univ : Finset (Edge (2 * m))).filter (fun e => g e = true)
  let I := (Finset.univ : Finset (Edge (2 * m))).filter (fun e => isolated e g)
  let left (e : Edge (2 * m)) := e.val.out.1
  let right (e : Edge (2 * m)) := e.val.out.2
  have hle (e : Edge (2 * m)) : left e ∈ e.val := Sym2.out_fst_mem _
  have hre (e : Edge (2 * m)) : right e ∈ e.val := Sym2.out_snd_mem _
  have hor (e : Edge (2 * m)) : left e ≠ right e := by
    have h := e.property
    change e.val ∈ (⊤ : SimpleGraph (Fin (2 * m))).edgeSet at h
    rw [← Sym2.mk_fst_out_snd_out e.val, SimpleGraph.mem_edgeSet] at h
    exact h
  have hI (e : Edge (2 * m)) (he : e ∈ I) : isolated e g := (Finset.mem_filter.mp he).2
  have hIsoP : I ⊆ P := fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hI e he).1 e (by simp)⟩
  have hno (e f : Edge (2 * m)) (he : e ∈ I) (hf : f ∈ P) (hn : e ≠ f) :
      Disjoint (endpoints e) (endpoints f) := by
    by_contra h
    have hf₀ := (hI e he).2 f (shared_forbidden hn h)
    have hf₁ := (Finset.mem_filter.mp hf).2
    simp [hf₀] at hf₁
  have injOn (side : Edge (2 * m) → Fin (2 * m)) (hs : ∀ e, side e ∈ e.val) :
      Set.InjOn side I := by
    intro e he f hf hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hno e f he (hIsoP hf) hne)
      (Sym2.mem_toFinset.mpr (hs e)) (Sym2.mem_toFinset.mpr (hEq.symm ▸ hs f))
  let A := I.image left
  let B := I.image right
  have hA : A.card = I.card := Finset.card_image_of_injOn (injOn left hle)
  have hB : B.card = I.card := Finset.card_image_of_injOn (injOn right hre)
  have hdAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨f, hf, hEq⟩ := Finset.mem_image.mp hv'
    by_cases h : e = f
    · subst f
      exact hor e hEq.symm
    · exact Finset.disjoint_left.mp (hno e f he (hIsoP hf) h)
        (Sym2.mem_toFinset.mpr (hle e)) (Sym2.mem_toFinset.mpr (hEq ▸ hre f))
  have hAB : (A ∪ B).card = 2 * I.card := by
    rw [Finset.card_union_of_disjoint hdAB, hA, hB]
    omega
  have hIm : I.card ≤ m := by
    have h := Finset.card_le_univ (A ∪ B)
    rw [Fintype.card_fin, hAB] at h
    omega
  let R := (A ∪ B)ᶜ
  let E := P \ I
  let r := m - I.card
  have hR : R.card = 2 * r := by
    dsimp [R, r]
    rw [Finset.card_compl, Fintype.card_fin, hAB]
    omega
  have hEnd (e : Edge (2 * m)) (he : e ∈ E) : endpoints e ⊆ R := by
    intro v hv
    have hep := Finset.mem_sdiff.mp he
    apply Finset.mem_compl.mpr
    intro hv'
    rcases Finset.mem_union.mp hv' with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp (hno f e hf hep.1 (by aesop)) (Sym2.mem_toFinset.mpr (hle f)) hv
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
      exact Finset.disjoint_left.mp (hno f e hf hep.1 (by aesop)) (Sym2.mem_toFinset.mpr (hre f)) hv
  have hResidual : ∃ a, a ⊆ R ∧ a.card = r ∧
      (E.card : ℝ) * ((m : ℝ) / (2 * m - 1)) ≤ scoreOn E a := by
    by_cases hr : 1 ≤ r
    · obtain ⟨a, ha, hac, hv⟩ := residual_bisection R hR hr E hEnd
      have hrm : (r : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m I.card
      have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hrate : (m : ℝ) / (2 * m - 1) ≤ (r : ℝ) / (2 * r - 1) := by
        apply (div_le_div_iff₀ (by linarith : 0 < 2 * (m : ℝ) - 1)
          (by linarith : 0 < 2 * (r : ℝ) - 1)).2
        nlinarith only [hrm]
      exact ⟨a, ha, hac, (mul_le_mul_of_nonneg_left hrate (by positivity)).trans hv⟩
    · have hr₀ : r = 0 := by omega
      have hR₀ : R = ∅ := Finset.card_eq_zero.mp (by simp [hR, hr₀])
      have hE₀ : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
        by simpa [hR₀] using hEnd e he (Sym2.mem_toFinset.mpr (hle e))
      exact ⟨∅, by simp, by simp [hr₀], by simp [hE₀, scoreOn]⟩
  obtain ⟨a, ha, hac, hscore⟩ := hResidual
  have hdAa : Disjoint A a := Finset.disjoint_left.mpr fun v hv hv' =>
    (Finset.mem_compl.mp (ha hv')) (Finset.mem_union_left B hv)
  let x : Slice m := ⟨A ∪ a, by
    rw [Finset.card_union_of_disjoint hdAa, hA, hac]
    dsimp [r]
    omega⟩
  have hfull : scoreOn I x.val = I.card := by
    simpa [scoreOn, nsmul_eq_mul] using Finset.sum_congr rfl (s₂ := I)
      (f := fun e => indicator (splits x.val e)) (g := fun _ => (1 : ℝ)) (fun e he => by
        have hu : left e ∈ A := Finset.mem_image.mpr ⟨e, he, rfl⟩
        have hv : right e ∈ B := Finset.mem_image.mpr ⟨e, he, rfl⟩
        have hs : splits x.val e := ⟨left e, Finset.mem_union_left a hu, hle e, right e,
          fun ht => (Finset.mem_union.mp ht).elim
            (fun ht' => Finset.disjoint_left.mp hdAB ht' hv)
            (fun ht' => (Finset.mem_compl.mp (ha ht')) (Finset.mem_union_right A hv)), hre e⟩
        simp [indicator, hs])
  have hpreserve : scoreOn E a ≤ scoreOn E x.val := by
    apply Finset.sum_le_sum
    intro e he
    by_cases hs : splits a e
    · obtain ⟨u, hu, hu', v, hv, hv'⟩ := hs
      have hnew : splits x.val e := ⟨u, Finset.mem_union_right A hu, hu', v,
        fun ht => (Finset.mem_union.mp ht).elim
          (fun ht' => (Finset.mem_compl.mp (hEnd e he (Sym2.mem_toFinset.mpr hv')))
            (Finset.mem_union_left B ht')) hv, hv'⟩
      have hsplit : splits a e := ⟨u, hu, hu', v, hv, hv'⟩
      simp [indicator, hsplit, hnew]
    · by_cases h : splits x.val e <;> simp [indicator, hs, h]
  have hP : totalEdges g = P.card := by simp [totalEdges, edgeCountOn, P]
  have hIc : isolatedCount g = I.card := by simp [isolatedCount, indicator, I]
  have hEc : (E.card : ℝ) = (P.card : ℝ) - I.card := by
    dsimp [E]
    rw [Finset.card_sdiff_of_subset hIsoP, Nat.cast_sub (Finset.card_le_card hIsoP)]
  have hdiv : scoreOn P x.val = I.card + scoreOn E x.val := by
    rw [← Finset.union_sdiff_of_subset hIsoP (s := I) (t := P)]
    rw [scoreOn, Finset.sum_union Finset.disjoint_sdiff, ← scoreOn, hfull]
    rfl
  have hx : cutScore g x ≤ maxCut g :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
  rw [cutScore_eq_scoreOn, hdiv] at hx
  rw [hIc, hP, ← hEc]
  linarith only [hx, hscore.trans hpreserve]

/-- The exact fixed-average-degree graph law simultaneously separates both
thresholds, with the explicit public choices of D and κ from the report. -/
theorem fixed_degree_separation (m : ℕ) (hm : 2 ≤ m) (d : ℝ)
    (hd : 0 < d) (hhalf : d / ((↑(2 * m) : ℝ) - 1) ≤ 1 / 2)
    (hp₀ : 0 ≤ d / ((↑(2 * m) : ℝ) - 1)) (hp₁ : d / ((↑(2 * m) : ℝ) - 1) ≤ 1) :
    let ρ := d / ((↑(2 * m) : ℝ) - 1)
    let D := 1 + ⌈d⌉₊
    let κ := kappa d D
    let μ := fun g => totalEdges g * ((m : ℝ) / (2 * m - 1))
    let τc := fun g => threshold (μ g) (1 / 2) (maxCut g)
    let τu := fun g => threshold 0 (κ / (12 * D)) (maxCut g)
    let c := (κ / 12) ^ 2 / (4 * D)
    chance (erLaw (2 * m) ρ hp₀ hp₁) (fun g =>
      ¬ (μ g < τc g ∧ μ g < τu g ∧ tailFraction g (τc g) ≤ Real.exp (-c * m) ∧
        tailFraction g (τu g) ≤ Real.exp (-c * m))) ≤
      (d / 2 + 2 * d ^ 3) / (κ ^ 2 * (2 * m)) + (d / 2) / (2 * m) +
      ((d / 2) / ((κ / 12) ^ 2 * (2 * m)) + Real.exp (-c * m)) := by
  intro ρ D κ μ τc τu c
  have hD : d + 1 ≤ (D : ℝ) := by
    dsimp [D]
    push_cast
    linarith [Nat.le_ceil d]
  exact er_separation m hm d D hd hD hhalf hp₀ hp₁ complete_isolated_edges

/-- The remaining exponential failure term is bounded by the same inverse
size order as the Chebyshev terms. -/
theorem exp_failure_le_inverse (c m : ℝ) (hc : 0 < c) (hm : 0 < m) :
    Real.exp (-c * m) ≤ 1 / (c * m) := by
  rw [show -c * m = -(c * m) by ring, Real.exp_neg, one_div]
  apply inv_anti₀ (mul_pos hc hm)
  linarith [Real.add_one_le_exp (c * m)]

end

end ShortPath
