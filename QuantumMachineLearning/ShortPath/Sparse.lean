module

public import QuantumMachineLearning.ShortPath.Bernoulli
public import QuantumMachineLearning.ShortPath.Potential
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Prod

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ShortPath

/-- Potential edges are unordered, loop-free pairs of labeled vertices. -/
abbrev Edge (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeSet

/-- The balanced slice has two equal sides on the same 2m vertices. -/
abbrev Slice (m : ℕ) := {s : Finset (Fin (2 * m)) // s.card = m}

instance (m : ℕ) : Nonempty (Slice m) :=
  ⟨⟨Finset.univ.map (Fin.castLEEmb (show m ≤ 2 * m by omega)), by simp⟩⟩

/-- The complete bipartite edges between two disjoint sets. -/
noncomputable def between {n : ℕ} (a b : Finset (Fin n)) (hd : Disjoint a b) : Finset (Edge n) := by
  classical
  exact (a.attach.product b.attach).image fun p =>
    ⟨s(p.1.val, p.2.val), by
      rw [SimpleGraph.mem_edgeSet]
      exact fun h => Finset.disjoint_left.mp hd (h ▸ p.1.prop) p.2.prop⟩

/-- The sides give an injective representation of their crossing unordered edges. -/
theorem between_card {n : ℕ} (a b : Finset (Fin n)) (hd : Disjoint a b) :
    (between a b hd).card = a.card * b.card := by
  classical
  rw [between, Finset.product_eq_sprod, Finset.card_image_of_injOn, Finset.card_product, Finset.card_attach,
    Finset.card_attach]
  intro x _ y _ hEq
  have hpair := Sym2.eq_iff.mp (congrArg Subtype.val hEq)
  rcases hpair with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  · exact (Finset.disjoint_left.mp hd (h₁ ▸ x.1.prop) y.2.prop).elim

/-- An edge is in the bipartite edge set exactly when it meets both sides. -/
theorem mem_between {n : ℕ} {a b : Finset (Fin n)} {hd : Disjoint a b} {e : Edge n} :
    e ∈ between a b hd ↔
      (∃ u ∈ a, u ∈ e.val) ∧ (∃ v ∈ b, v ∈ e.val) := by
  classical
  unfold between
  constructor
  · intro he
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
    exact ⟨⟨p.1.val, p.1.prop, Sym2.mem_iff.mpr (Or.inl rfl)⟩,
      ⟨p.2.val, p.2.prop, Sym2.mem_iff.mpr (Or.inr rfl)⟩⟩
  · rintro ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp hd (h ▸ hu) hv
    refine Finset.mem_image.mpr ⟨(⟨u, hu⟩, ⟨v, hv⟩), by simp [Finset.product_eq_sprod], ?_⟩
    exact Subtype.ext ((Sym2.mem_and_mem_iff huv).mp ⟨hu', hv'⟩).symm

/-- The two sides of a balanced cut specify precisely the edges across it. -/
noncomputable def crossEdges {m : ℕ} (x : Slice m) : Finset (Edge (2 * m)) :=
  between x.val x.valᶜ (Finset.disjoint_left.mpr fun _ h h' => (Finset.mem_compl.mp h') h)

/-- A balanced cut crosses m² potential edges. -/
theorem crossEdges_card {m : ℕ} (x : Slice m) : (crossEdges x).card = m ^ 2 := by
  rw [crossEdges, between_card, Finset.card_compl, Fintype.card_fin, x.prop,
    show 2 * m - m = m by omega, pow_two]

/-- The cut score counts present edges among the m² crossing edge bits. -/
noncomputable def cutScore {m : ℕ} (g : Edge (2 * m) → Bool) (x : Slice m) : ℝ :=
  edgeCountOn (crossEdges x) g

/-- The law of G(n,p) on labeled simple graphs in edge-coordinate form. -/
noncomputable def erLaw (n : ℕ) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    FiniteLaw (Edge n → Bool) := by
  classical
  exact bernoulliGraph (Edge n) ρ hρ₀ hρ₁

noncomputable section

open Classical

/-- The low-energy mass is the uniform fraction of cuts above the given threshold. -/
def tailFraction {m : ℕ} [Nonempty (Slice m)] (g : Edge (2 * m) → Bool) (t : ℝ) : ℝ :=
  chance (uniform (Slice m)) (fun x => t ≤ cutScore g x)

/-- Raising the threshold can only shrink the upper-tail mass. -/
theorem tailFraction_mono {m : ℕ} [Nonempty (Slice m)] (g : Edge (2 * m) → Bool)
    {a b : ℝ} (hab : a ≤ b) : tailFraction g b ≤ tailFraction g a :=
  chance_mono _ fun _ h => hab.trans h

/-- Averaging the exact per-cut Bernoulli estimate and applying Markov over graphs
gives the quenched low-energy mass bound of S173. -/
theorem sparse_low_mass (m : ℕ) [Nonempty (Slice m)]
    (ρ : ℝ) (hp₀ : 0 ≤ ρ) (hp₁ : ρ ≤ 1) (D α : ℝ)
    (hD : 0 < D) (hα : 0 < α) (hαD : α ≤ 2 * D) (hμ : (m : ℝ) ^ 2 * ρ ≤ D * (2 * m)) :
    let c := α ^ 2 / (4 * D)
    let t := (m : ℝ) ^ 2 * ρ + α * (2 * m)
    chance (erLaw (2 * m) ρ hp₀ hp₁) (fun g => Real.exp (-c * m) < tailFraction g t) ≤
      Real.exp (-c * m) := by
  intro c t
  have hcut (x : Slice m) :
      chance (erLaw (2 * m) ρ hp₀ hp₁) (fun g => t ≤ cutScore g x) ≤
        Real.exp (-c * (2 * m)) := by
    have hcard : ((crossEdges x).card : ℝ) = (m : ℝ) ^ 2 := by exact_mod_cast crossEdges_card x
    simpa only [erLaw, cutScore, hcard, c, t] using
      edge_tail (crossEdges x) ρ hp₀ hp₁ D (2 * m) α hD hα hαD
        (hcard ▸ hμ)
  have havg : mean (erLaw (2 * m) ρ hp₀ hp₁) (fun g => tailFraction g t) ≤
      Real.exp (-c * (2 * m)) := by
    unfold tailFraction chance
    rw [mean_swap]
    exact (mean_mono _ hcut).trans_eq (mean_const _ _)
  have hnn (g : Edge (2 * m) → Bool) : 0 ≤ tailFraction g t := by
    unfold tailFraction chance
    rw [← mean_const (uniform (Slice m)) 0]
    apply mean_mono
    intro x
    by_cases h : t ≤ cutScore g x <;> simp [indicator, h]
  refine (chance_mono _ (fun _ h => h.le)).trans
    ((chance_markov _ _ hnn (Real.exp_pos _)).trans
    ((div_le_div_of_nonneg_right havg (Real.exp_pos _).le).trans_eq ?_))
  rw [← Real.exp_sub]
  congr 1
  ring

/-- The isolated-edge completion score yields a gap of at least I/3 above the
unrestricted balanced mean, with m ≥ 2. -/
theorem isolated_gap (m E I M : ℝ) (hm : 2 ≤ m) (hI : 0 ≤ I)
    (hcompletion : I + (E - I) * (m / (2 * m - 1)) ≤ M) :
    I / 3 ≤ M - E * (m / (2 * m - 1)) := by
  have hden : 0 < 2 * m - 1 := by linarith
  have hratio : m / (2 * m - 1) ≤ (2 / 3 : ℝ) := (div_le_iff₀ hden).2 (by linarith)
  nlinarith only [hcompletion, mul_le_mul_of_nonneg_left hratio hI]

/-- Linear separation from the mean transfers the same deterministic tail
cutoff to both shifts of the S173 algorithm. -/
theorem both_thresholds (M μ μ₀ E D κ n : ℝ)
    (hD : 0 < D) (hκ : 0 < κ) (hn : 0 < n) (hME : M ≤ E)
    (hE : E ≤ D * n) (hgap : κ * n / 3 ≤ M - μ) (hmean : |μ - μ₀| ≤ κ * n / 12) :
    let centered := threshold μ (1 / 2) M
    let raw := threshold 0 (κ / (12 * D)) M
    μ < centered ∧ μ < raw ∧ μ₀ + κ / 12 * n ≤ centered ∧ μ₀ + κ / 12 * n ≤ raw := by
  intro centered raw
  have hκn := mul_pos hκ hn
  have hμ := (abs_le.mp hmean).1
  have hloss : κ / (12 * D) * M ≤ κ * n / 12 := by
    calc
      _ ≤ κ / (12 * D) * (D * n) :=
        mul_le_mul_of_nonneg_left (hME.trans hE) (by positivity)
      _ = _ := by field_simp
  dsimp [centered, raw, threshold]
  constructor
  · linarith
  constructor
  · nlinarith only [hgap, hloss, hκn]
  constructor
  · linarith
  · nlinarith only [hgap, hloss, hμ, hκn]

/-- With the explicit S173 drift and potential choices, both gains are exactly
linear in m. -/
theorem sparse_gains (c D κ m : ℝ) (hD : 0 < D) (hκ : 0 < κ) (hm : 0 < m) :
    (c / (6 * D)) / (8 / m) = c * m / (48 * D) ∧
    (c / (6 * D)) / (4 / ((κ / (12 * D)) * m)) = c * (κ / (12 * D)) * m / (24 * D) := by
  constructor <;> field_simp <;> ring

/-- A linear second-moment bound and a linear deviation give an explicit
inverse-size failure bound. -/
theorem linear_deviation {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (F : Ω → ℝ) (μ A k n : ℝ) (hk : 0 < k) (hn : 0 < n)
    (hvar : mean p (fun g => (F g - μ) ^ 2) ≤ A * n) :
    chance p (fun g => k * n ≤ |F g - μ|) ≤ A / (k ^ 2 * n) := by
  refine (chance_chebyshev p F μ (mul_pos hk hn)).trans ?_
  calc
    _ ≤ A * n / (k * n) ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = _ := by field_simp

/-- Given the isolated-edge completion inequality and the graph moment
estimates, both short-path thresholds separate with one explicit failure bound. -/
theorem sparse_separation (m : ℕ) [Nonempty (Slice m)] (hm : 2 ≤ m)
    (ρ : ℝ) (hp₀ : 0 ≤ ρ) (hp₁ : ρ ≤ 1) (D κ : ℝ)
    (hD : 0 < D) (hκ : 0 < κ) (hαD : κ / 12 ≤ 2 * D)
    (hμ₀ : (m : ℝ) ^ 2 * ρ ≤ D * (2 * m))
    (E I M : (Edge (2 * m) → Bool) → ℝ) (e₀ i₀ AI AE Aμ : ℝ)
    (hME : ∀ g, M g ≤ E g) (hI₀ : ∀ g, 0 ≤ I g)
    (hcompletion : ∀ g, I g + (E g - I g) * ((m : ℝ) / (2 * m - 1)) ≤ M g)
    (hEmean : e₀ + 2 * m ≤ D * (2 * m)) (hImean : 2 * κ * (2 * m) ≤ i₀)
    (hEv : mean (erLaw (2 * m) ρ hp₀ hp₁) (fun g => (E g - e₀) ^ 2) ≤ AE * (2 * m))
    (hIv : mean (erLaw (2 * m) ρ hp₀ hp₁) (fun g => (I g - i₀) ^ 2) ≤ AI * (2 * m))
    (hμv : mean (erLaw (2 * m) ρ hp₀ hp₁)
      (fun g => (E g * ((m : ℝ) / (2 * m - 1)) - (m : ℝ) ^ 2 * ρ) ^ 2) ≤ Aμ * (2 * m)) :
    let μ := fun g => E g * ((m : ℝ) / (2 * m - 1))
    let τc := fun g => threshold (μ g) (1 / 2) (M g)
    let τu := fun g => threshold 0 (κ / (12 * D)) (M g)
    let c := (κ / 12) ^ 2 / (4 * D)
    chance (erLaw (2 * m) ρ hp₀ hp₁) (fun g =>
      ¬ (μ g < τc g ∧ μ g < τu g ∧ tailFraction g (τc g) ≤ Real.exp (-c * m) ∧
        tailFraction g (τu g) ≤ Real.exp (-c * m))) ≤
    AI / (κ ^ 2 * (2 * m)) + AE / (2 * m) +
      (Aμ / ((κ / 12) ^ 2 * (2 * m)) + Real.exp (-c * m)) := by
  intro μ τc τu c
  let n : ℝ := 2 * m
  let p := erLaw (2 * m) ρ hp₀ hp₁
  let μ₀ := (m : ℝ) ^ 2 * ρ
  let α := κ / 12
  let t := μ₀ + α * n
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 < n := by dsimp [n]; linarith
  have hα : 0 < α := by dsimp [α]; positivity
  let badI := fun (g : Edge (2 * m) → Bool) => κ * n ≤ |I g - i₀|
  let badE := fun (g : Edge (2 * m) → Bool) => n ≤ |E g - e₀|
  let badμ := fun (g : Edge (2 * m) → Bool) => α * n ≤ |μ g - μ₀|
  let badQ := fun (g : Edge (2 * m) → Bool) => Real.exp (-c * m) < tailFraction g t
  have hbadI := linear_deviation p I i₀ AI κ n hκ hn hIv
  have hbadE : chance p badE ≤ AE / n := by
    simpa [badE] using linear_deviation p E e₀ AE 1 n (by norm_num) hn hEv
  have hbadμ := linear_deviation p μ μ₀ Aμ α n hα hn hμv
  have hbadQ : chance p badQ ≤ Real.exp (-c * m) :=
    sparse_low_mass m ρ hp₀ hp₁ D α hD hα hαD hμ₀
  have hcontain : ∀ g,
      ¬ (μ g < τc g ∧ μ g < τu g ∧ tailFraction g (τc g) ≤ Real.exp (-c * m) ∧
        tailFraction g (τu g) ≤ Real.exp (-c * m)) →
        (badI g ∨ badE g) ∨ (badμ g ∨ badQ g) := by
    intro g hg
    by_contra hnone
    push Not at hnone
    have hI := (abs_lt.mp (not_le.mp hnone.1.1)).1
    have hE := (abs_lt.mp (not_le.mp hnone.1.2)).2
    have hμ := (not_le.mp hnone.2.1).le
    have hQ := not_lt.mp hnone.2.2
    have hgap := isolated_gap m (E g) (I g) (M g) hm' (hI₀ g) (hcompletion g)
    have hκn : κ * n / 3 ≤ M g - μ g := by
      change I g / 3 ≤ M g - μ g at hgap
      nlinarith only [hgap, hI, hImean]
    have hμbound : |μ g - μ₀| ≤ κ * n / 12 := by
      change |μ g - μ₀| ≤ α * n at hμ
      dsimp [α] at hμ
      linarith only [hμ]
    obtain ⟨hc, hu, htc, htu⟩ := both_thresholds (M g) (μ g) μ₀ (E g) D κ n
      hD hκ hn (hME g) (by linarith [hEmean]) hκn hμbound
    exact hg ⟨hc, hu, (tailFraction_mono g htc).trans hQ, (tailFraction_mono g htu).trans hQ⟩
  refine (chance_mono p hcontain).trans ((chance_or p _ _).trans ?_)
  exact add_le_add ((chance_or p badI badE).trans (add_le_add hbadI hbadE))
    ((chance_or p badμ badQ).trans (add_le_add hbadμ hbadQ))

end

end ShortPath
