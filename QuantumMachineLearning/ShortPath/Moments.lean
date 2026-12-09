module

public import QuantumMachineLearning.ShortPath.Bernoulli

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ShortPath

/-- A cylinder event specifies finitely many present and absent edges. -/
def cylinder {E : Type*} (on off : Finset E) (g : E → Bool) : Prop :=
  (∀ e ∈ on, g e = true) ∧ (∀ e ∈ off, g e = false)

/-- The exact probability of simultaneous edge presence and absence. -/
theorem cylinder_probability {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (on off : Finset E) (hd : Disjoint on off) :
    chance (bernoulliGraph E ρ hρ₀ hρ₁) (cylinder on off) =
      ρ ^ on.card * (1 - ρ) ^ off.card := by
  classical
  let f (e : E) (b : Bool) : ℝ :=
    if e ∈ on then (if b then 1 else 0) else if e ∈ off then (if b then 0 else 1) else 1
  have hfactor (g : E → Bool) : indicator (cylinder on off g) = ∏ e, f e (g e) := by
    by_cases hg : cylinder on off g
    · rw [show indicator (cylinder on off g) = 1 by simp [indicator, hg]]
      symm
      apply Finset.prod_eq_one
      intro e _
      by_cases he : e ∈ on
      · simp [f, he, hg.1 e he]
      · by_cases h : e ∈ off
        · simp [f, he, h, hg.2 e h]
        · simp [f, he, h]
    · rw [show indicator (cylinder on off g) = 0 by simp [indicator, hg]]
      symm
      have hent : (∃ e ∈ on, g e = false) ∨ (∃ e ∈ off, g e = true) := by
        simpa only [cylinder, not_and_or, not_forall, Bool.not_eq_true, Bool.not_eq_false,
          not_imp, exists_prop] using hg
      rcases hent with ⟨e, he, hb⟩ | ⟨e, he, hb⟩
      · exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f, he, hb])
      · have hnot : e ∉ on := fun h => Finset.disjoint_left.mp hd h he
        exact Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f, hnot, he, hb])
  rw [chance, funext hfactor, mean_product ρ hρ₀ hρ₁ f]
  have h (e : E) : ρ * f e true + (1 - ρ) * f e false =
      (if e ∈ on then ρ else 1) * (if e ∈ off then 1 - ρ else 1) := by
    by_cases he : e ∈ on
    · have he' : e ∉ off := fun ht => Finset.disjoint_left.mp hd he ht
      simp [f, he, he']
    · by_cases ht : e ∈ off <;> simp [f, he, ht]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
  simp

/-- Subtracting a constant commutes with expectation under a normalized law. -/
theorem mean_sub_const {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (f : Ω → ℝ) (c : ℝ) :
    mean p (fun x => f x - c) = mean p f - c := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.total, one_mul]

/-- Centering both factors of a product subtracts the product of their means. -/
theorem centered_product {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (f g : Ω → ℝ)
    (a b : ℝ) (hf : mean p f = a) (hg : mean p g = b) :
    mean p (fun x => (f x - a) * (g x - b)) =
      mean p (fun x => f x * g x) - a * b := by
  have hid (x : Ω) : p.weight x * ((f x - a) * (g x - b)) =
      p.weight x * (f x * g x) - (p.weight x * f x) * b -
        a * (p.weight x * g x) + p.weight x * (a * b) := by ring
  simp only [mean, hid, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, p.total, one_mul]
  change mean p (fun x => f x * g x) - mean p f * b - a * mean p g + a * b = _
  rw [hf, hg]
  simp only [mean]
  ring

/-- The second centered moment of a count is the sum of the pairwise covariances. -/
theorem count_variance {Ω E : Type*} [Fintype Ω] (p : FiniteLaw Ω) (s : Finset E)
    (event : E → Ω → Prop) (a : ℝ) (hmean : ∀ e ∈ s, chance p (event e) = a) :
    mean p (fun g => ((∑ e ∈ s, indicator (event e g)) - (s.card : ℝ) * a) ^ 2) =
      ∑ e ∈ s, ∑ f ∈ s, (chance p (fun g => event e g ∧ event f g) - a ^ 2) := by
  classical
  have hc (x : Ω) :
      ((∑ e ∈ s, indicator (event e x)) - (s.card : ℝ) * a) ^ 2 =
        ∑ e ∈ s, ∑ f ∈ s, ((indicator (event e x) - a) * (indicator (event f x) - a)) := by
    have hn : (∑ _e ∈ s, a) = (s.card : ℝ) * a := by simp [nsmul_eq_mul]
    rw [← hn, ← Finset.sum_sub_distrib, pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [funext hc, mean_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [centered_product p _ _ a a (hmean e he) (hmean f hf), pow_two]
  congr 2
  ext x
  by_cases h₁ : event e x <;> by_cases h₂ : event f x <;> simp [indicator, h₁, h₂]

/-- For 0 ≤ ρ ≤ 1, the correction for four shared absent-edge constraints is
at most 4ρ. -/
theorem four_shared (ρ : ℝ) :
    1 - (1 - ρ) ^ 4 ≤ 4 * ρ := by
  have h := mul_nonneg (sq_nonneg ρ) (show 0 ≤ (ρ - 2) ^ 2 + 2 by positivity)
  nlinarith only [h]

/-- The joint-isolation covariance of two disjoint edges is at most 4ρ³. -/
theorem disjoint_covariance (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (r : ℕ) :
    ρ ^ 2 * (1 - ρ) ^ r - (ρ * (1 - ρ) ^ (r + 4)) * ρ ≤ 4 * ρ ^ 3 := by
  have ha : 0 ≤ (1 - ρ) ^ r := pow_nonneg (sub_nonneg.mpr hρ₁) _
  have hb : (1 - ρ) ^ r ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hρ₁) (by linarith)
  have hdiff : ρ ^ 2 * (1 - ρ) ^ r - ρ * (1 - ρ) ^ (r + 4) * ρ =
      (ρ ^ 2 * (1 - ρ) ^ r) * (1 - (1 - ρ) ^ 4) := by rw [pow_add]; ring
  rw [hdiff]
  calc
    _ ≤ (ρ ^ 2 * (1 - ρ) ^ r) * (4 * ρ) :=
      mul_le_mul_of_nonneg_left (four_shared ρ) (mul_nonneg (sq_nonneg _) ha)
    _ ≤ ρ ^ 2 * 1 * (4 * ρ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The expectation of a count with a common marginal is its number of
summands times the marginal. -/
theorem count_mean {Ω E : Type*} [Fintype Ω] (p : FiniteLaw Ω) (s : Finset E)
    (event : E → Ω → Prop) (a : ℝ) (hmean : ∀ e ∈ s, chance p (event e) = a) :
    mean p (fun g => ∑ e ∈ s, indicator (event e g)) = (s.card : ℝ) * a := by
  rw [mean_sum]
  calc
    _ = ∑ _e ∈ s, a := Finset.sum_congr rfl hmean
    _ = _ := by simp [nsmul_eq_mul]

/-- A bound on diagonal and off-diagonal covariances yields a direct count
variance bound. -/
theorem count_variance_bound {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq E]
    (p : FiniteLaw Ω) (event : E → Ω → Prop) (a diag off : ℝ) (hoff : 0 ≤ off)
    (hmean : ∀ e, chance p (event e) = a) (hdiag : a - a ^ 2 ≤ diag)
    (hpair : ∀ e f, e ≠ f → chance p (fun g => event e g ∧ event f g) - a ^ 2 ≤ off) :
    mean p (fun g => ((∑ e : E, indicator (event e g)) - (Fintype.card E : ℝ) * a) ^ 2) ≤
      (Fintype.card E : ℝ) * diag + (Fintype.card E : ℝ) ^ 2 * off := by
  rw [← Finset.card_univ, count_variance p Finset.univ event a (fun e _ => hmean e)]
  calc
    _ ≤ ∑ e : E, ∑ f : E, ((if e = f then diag else 0) + off) := by
      apply Finset.sum_le_sum
      intro e _
      apply Finset.sum_le_sum
      intro f _
      by_cases h : e = f
      · subst f
        simp only [and_self, hmean, ite_true]
        linarith only [hdiag, hoff]
      · simpa [h] using hpair e f h
    _ = _ := by
      simp [Finset.sum_add_distrib, nsmul_eq_mul]
      ring

/-- A specified edge coordinate has the original Bernoulli marginal. -/
theorem edge_marginal {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (e : E) :
    chance (bernoulliGraph E ρ hρ₀ hρ₁) (fun g => g e = true) = ρ := by
  have h := cylinder_probability ρ hρ₀ hρ₁ ({e} : Finset E) ∅ (by simp)
  have heq : cylinder ({e} : Finset E) ∅ = (fun g => g e = true) :=
    funext (fun g => propext (by simp [cylinder]))
  simpa [heq] using h

/-- Two distinct edge coordinates are simultaneously present with probability ρ². -/
theorem edge_pair {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {e f : E} (hef : e ≠ f) :
    chance (bernoulliGraph E ρ hρ₀ hρ₁) (fun g => g e = true ∧ g f = true) = ρ ^ 2 := by
  have h := cylinder_probability ρ hρ₀ hρ₁ ({e, f} : Finset E) ∅ (by simp)
  have heq : cylinder ({e, f} : Finset E) ∅ = (fun g => g e = true ∧ g f = true) :=
    funext (fun g => propext (by simp [cylinder, Finset.mem_insert]))
  simpa [heq, hef] using h

/-- The centered second moment of the total number of present edges is
at most the expected number of present edges. -/
theorem total_edges_variance {E : Type*} [Fintype E] [DecidableEq E]
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    mean (bernoulliGraph E ρ hρ₀ hρ₁)
      (fun g => (edgeCountOn Finset.univ g - (Fintype.card E : ℝ) * ρ) ^ 2) ≤
      (Fintype.card E : ℝ) * ρ := by
  have h := count_variance_bound (bernoulliGraph E ρ hρ₀ hρ₁) (fun e g => g e = true)
    ρ ρ 0 le_rfl (edge_marginal ρ hρ₀ hρ₁) (by nlinarith only [sq_nonneg ρ])
    (fun _ _ hne => by rw [edge_pair ρ hρ₀ hρ₁ hne, sub_self])
  have heq (g : E → Bool) :
      edgeCountOn Finset.univ g = ∑ e, indicator (g e = true) := by
    apply Finset.sum_congr rfl
    intro e _
    cases g e <;> simp [indicator]
  simpa only [heq, mul_zero, add_zero] using h

end ShortPath
