module

public import QuantumMachineLearning.ShortPath.Moments
public import QuantumMachineLearning.ShortPath.Sparse

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ShortPath

/-- The two vertices of a possible edge. -/
def endpoints {n : ℕ} (e : Edge n) : Finset (Fin n) := e.val.toFinset

/-- A potential edge has two distinct endpoints because the graph is loop-free. -/
theorem endpoints_card {n : ℕ} (e : Edge n) : (endpoints e).card = 2 := by
  apply Sym2.card_toFinset_of_not_isDiag
  have he := e.property
  change e.val ∈ (⊤ : SimpleGraph (Fin n)).edgeSet at he
  rw [SimpleGraph.edgeSet_top] at he
  exact he

/-- An unordered edge is determined by its set of endpoints. -/
theorem endpoints_injective {n : ℕ} : Function.Injective (endpoints (n := n)) := by
  intro e f h
  apply Subtype.ext
  apply Sym2.ext
  intro v
  simp only [← Sym2.mem_toFinset]
  change (v ∈ endpoints e) ↔ (v ∈ endpoints f)
  rw [h]

/-- Isolation of e forbids every edge crossing from its endpoints to any other vertex. -/
noncomputable def forbidden {n : ℕ} (e : Edge n) : Finset (Edge n) :=
  between (endpoints e) (endpoints e)ᶜ
    (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_compl.mp h') h)

/-- Exactly 2(n−2) potential edges are absent when a given edge is isolated. -/
theorem forbidden_card {n : ℕ} (e : Edge n) : (forbidden e).card = 2 * (n - 2) := by
  rw [forbidden, between_card, Finset.card_compl, Fintype.card_fin, endpoints_card]

/-- The isolated edge is itself available and never belongs to its forbidden set. -/
theorem self_not_forbidden {n : ℕ} (e : Edge n) : e ∉ forbidden e := by
  intro he
  obtain ⟨_, v, hv, hv'⟩ := mem_between.mp he
  exact (Finset.mem_compl.mp hv) (Sym2.mem_toFinset.mpr hv')

/-- Two distinct edges sharing a vertex preclude one another's isolation. -/
theorem shared_forbidden {n : ℕ} {e f : Edge n} (hne : e ≠ f)
    (hshare : ¬ Disjoint (endpoints e) (endpoints f)) :
    f ∈ forbidden e := by
  classical
  obtain ⟨u, hu, hu'⟩ := Finset.not_disjoint_iff.mp hshare
  have hsubset : ¬ endpoints f ⊆ endpoints e := by
    intro h
    apply hne
    apply endpoints_injective
    exact (Finset.eq_of_subset_of_card_le h (by rw [endpoints_card, endpoints_card])).symm
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hsubset
  exact mem_between.mpr ⟨⟨u, hu, Sym2.mem_toFinset.mp hu'⟩,
    ⟨v, Finset.mem_compl.mpr hv', Sym2.mem_toFinset.mp hv⟩⟩

/-- Disjoint endpoints exclude each edge from the forbidden set of the other. -/
theorem disjoint_not_forbidden {n : ℕ} {e f : Edge n}
    (hd : Disjoint (endpoints e) (endpoints f)) :
    f ∉ forbidden e := by
  intro hf
  obtain ⟨⟨u, hu, hu'⟩, _⟩ := mem_between.mp hf
  exact Finset.disjoint_left.mp hd hu (Sym2.mem_toFinset.mpr hu')

/-- For disjoint edges the shared forbidden edges are exactly the four
cross-connections of the two endpoint sets. -/
theorem inter_forbidden_card {n : ℕ} {e f : Edge n}
    (hd : Disjoint (endpoints e) (endpoints f)) :
    (forbidden e ∩ forbidden f).card = 4 := by
  have heq : forbidden e ∩ forbidden f = between (endpoints e) (endpoints f) hd := by
    ext a
    rw [Finset.mem_inter, mem_between]
    constructor
    · rintro ⟨he, hf⟩
      exact ⟨(mem_between.mp he).1, (mem_between.mp hf).1⟩
    · rintro ⟨⟨u, hu, hua⟩, ⟨v, hv, hva⟩⟩
      exact ⟨mem_between.mpr ⟨⟨u, hu, hua⟩,
        ⟨v, Finset.mem_compl.mpr (fun h => Finset.disjoint_left.mp hd h hv), hva⟩⟩,
        mem_between.mpr ⟨⟨v, hv, hva⟩,
          ⟨u, Finset.mem_compl.mpr (Finset.disjoint_left.mp hd hu), hua⟩⟩⟩
  rw [heq, between_card, endpoints_card, endpoints_card]

/-- A present edge with all other incident edges absent is an isolated component. -/
def isolated {n : ℕ} (e : Edge n) (g : Edge n → Bool) : Prop :=
  cylinder {e} (forbidden e) g

/-- Number of isolated edges in a graph with independently sampled coordinates. -/
noncomputable def isolatedCount {n : ℕ} (g : Edge n → Bool) : ℝ :=
  ∑ e : Edge n, indicator (isolated e g)

/-- The Bernoulli isolation probability of one potential edge in the complete graph. -/
theorem isolated_probability {n : ℕ} (ρ : ℝ) (hp₀ : 0 ≤ ρ) (hp₁ : ρ ≤ 1) (e : Edge n) :
    chance (erLaw n ρ hp₀ hp₁) (isolated e) = ρ * (1 - ρ) ^ (2 * (n - 2)) := by
  rw [show isolated e = cylinder {e} (forbidden e) by rfl]
  have hd : Disjoint ({e} : Finset (Edge n)) (forbidden e) := by simpa using self_not_forbidden e
  simpa [erLaw, forbidden_card] using cylinder_probability ρ hp₀ hp₁ {e} (forbidden e) hd

/-- Distinct intersecting potential edges cannot both be isolated. -/
theorem isolated_conflict {n : ℕ} (ρ : ℝ) (hp₀ : 0 ≤ ρ) (hp₁ : ρ ≤ 1)
    (e f : Edge n) (hne : e ≠ f) (hd : ¬ Disjoint (endpoints e) (endpoints f)) :
    chance (erLaw n ρ hp₀ hp₁) (fun g => isolated e g ∧ isolated f g) = 0 := by
  have hno (g : Edge n → Bool) : ¬ (isolated e g ∧ isolated f g) := by
    rintro ⟨he, hf⟩
    have hf₀ := he.2 f (shared_forbidden hne hd)
    have hf₁ := hf.1 f (Finset.mem_singleton.mpr rfl)
    simp [hf₀] at hf₁
  simp only [chance, indicator, hno, ite_false]
  exact mean_const _ _

/-- The joint isolation probability for disjoint edges includes exactly four
shared absent-edge coordinates. -/
theorem isolated_pair {n : ℕ} (ρ : ℝ) (hp₀ : 0 ≤ ρ) (hp₁ : ρ ≤ 1) (e f : Edge n)
    (hne : e ≠ f) (hd : Disjoint (endpoints e) (endpoints f)) :
    chance (erLaw n ρ hp₀ hp₁) (fun g => isolated e g ∧ isolated f g) =
      ρ ^ 2 * (1 - ρ) ^ (4 * (n - 2) - 4) := by
  have hdisj : Disjoint ({e, f} : Finset (Edge n)) (forbidden e ∪ forbidden f) := by
    simp [Finset.disjoint_insert_left, self_not_forbidden, disjoint_not_forbidden hd,
      disjoint_not_forbidden hd.symm]
  have heq : (fun g => isolated e g ∧ isolated f g) =
      cylinder {e, f} (forbidden e ∪ forbidden f) := by
    funext g
    apply propext
    simp only [isolated, cylinder, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    aesop
  have hc := Finset.card_union_add_card_inter (forbidden e) (forbidden f)
  rw [inter_forbidden_card hd, forbidden_card, forbidden_card] at hc
  have hn : (forbidden e ∪ forbidden f).card = 4 * (n - 2) - 4 := by omega
  rw [heq]
  simpa [erLaw, hne, hn] using cylinder_probability ρ hp₀ hp₁ {e, f} _ hdisj

/-- The isolation count has the exact expectation used in the sparse graph proof. -/
theorem isolated_mean {n : ℕ} (ρ : ℝ) (hp₀ : 0 ≤ ρ) (hp₁ : ρ ≤ 1) :
    mean (erLaw n ρ hp₀ hp₁) isolatedCount =
      (Fintype.card (Edge n) : ℝ) * (ρ * (1 - ρ) ^ (2 * (n - 2))) :=
  count_mean _ Finset.univ _ _ (fun e _ => isolated_probability ρ hp₀ hp₁ e)

/-- The isolation count has variance at most Lρ + 4L²ρ³, where L is the
number of potential edges. Intersecting-edge covariance is nonpositive. -/
theorem isolated_variance {n : ℕ} (hn : 4 ≤ n) (ρ : ℝ) (hp₀ : 0 ≤ ρ) (hp₁ : ρ ≤ 1) :
    let L := (Fintype.card (Edge n) : ℝ)
    let a := ρ * (1 - ρ) ^ (2 * (n - 2))
    mean (erLaw n ρ hp₀ hp₁) (fun g => (isolatedCount g - L * a) ^ 2) ≤
      L * ρ + L ^ 2 * (4 * ρ ^ 3) := by
  intro L a
  change mean (erLaw n ρ hp₀ hp₁)
    (fun g => ((∑ e : Edge n, indicator (isolated e g)) - L * a) ^ 2) ≤ _
  apply count_variance_bound _ _ _ _ _ (by positivity) (isolated_probability ρ hp₀ hp₁)
  · have hpower : (1 - ρ) ^ (2 * (n - 2)) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have ha : a ≤ ρ := (mul_le_mul_of_nonneg_left hpower hp₀).trans_eq (mul_one ρ)
    nlinarith only [ha, sq_nonneg a]
  · intro e f hne
    by_cases hd : Disjoint (endpoints e) (endpoints f)
    · rw [isolated_pair ρ hp₀ hp₁ e f hne hd]
      let r := 4 * (n - 2) - 4
      have hexp : (2 * (n - 2)) * 2 = r + 4 := by dsimp [r]; omega
      have ha : a ^ 2 = (ρ * (1 - ρ) ^ (r + 4)) * ρ := by
        dsimp only [a]
        rw [mul_pow, ← pow_mul, hexp]
        ring
      rw [ha]
      exact disjoint_covariance ρ hp₀ hp₁ r
    · rw [isolated_conflict ρ hp₀ hp₁ e f hne hd]
      have h₁ : 0 ≤ 4 * ρ ^ 3 := by positivity
      nlinarith only [h₁, sq_nonneg a]

end ShortPath
