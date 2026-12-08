module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.SaturationLower
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Confidence for the uniform finite sign gap

The variance estimate and the second-moment probability lower bound use the
same finite sample law as the exact optimizer and the saturation estimate.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- Expectations over an independent record split into its first observation and tail. -/
private theorem recordMean_cons {X : Type} [Fintype X] {n : ℕ} (p : FinDist X)
    (f : (Fin (n + 1) → X) → ℝ) :
    recordMean p f = p.expect (fun x => recordMean p (fun s => f (Fin.cons x s))) := by
  unfold recordMean FinDist.expect
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  change p.probOf (Fin.cons x s) * f (Fin.cons x s) =
    p.prob x * (p.probOf s * f (Fin.cons x s))
  simp only [FinDist.probOf, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]

/-- The weights of a product probability are nonnegative. -/
private theorem weight_nonneg {X : Type} [Fintype X] {n : ℕ} (p : FinDist X) (s : Fin n → X) :
    0 ≤ p.probOf s :=
  Finset.prod_nonneg fun i _ => p.nonneg (s i)

/-- Averaging over a record preserves a uniform difference bound. -/
private theorem recordMean_abs_sub_le {X : Type} [Fintype X] {n : ℕ} (p : FinDist X)
    (f g : (Fin n → X) → ℝ) (c : ℝ) (h : ∀ s, |f s - g s| ≤ c) :
    |recordMean p f - recordMean p g| ≤ c := by
  calc
    _ = |∑ s, p.probOf s * (f s - g s)| := by
      simp [recordMean, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ s, |p.probOf s * (f s - g s)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, p.probOf s * |f s - g s| := by
      simp [abs_mul, abs_of_nonneg (weight_nonneg p _)]
    _ ≤ ∑ s : Fin n → X, p.probOf s * c :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (weight_nonneg p s)
    _ = c := by rw [← Finset.sum_mul, p.sum_probOf, one_mul]

/-- For a finite random variable of diameter at most `c`, variance is at most `c²/4`. -/
private theorem expect_sq_le_of_diameter {X : Type} [Fintype X] (p : FinDist X)
    (f : X → ℝ) (c : ℝ) (h : ∀ x y, |f x - f y| ≤ c) :
    p.expect (fun x => f x ^ 2) ≤ (p.expect f) ^ 2 + c ^ 2 / 4 := by
  have hn : (Finset.univ : Finset X).Nonempty := by
    by_contra! he
    have hzero := p.sum_one
    rw [he, Finset.sum_empty] at hzero
    norm_num at hzero
  obtain ⟨x₀, _, hmin⟩ := Finset.exists_min_image Finset.univ f hn
  let a := f x₀
  have hp (x : X) : f x ^ 2 ≤ (2 * a + c) * f x - a * (a + c) := by
    have hl : a ≤ f x := hmin x (Finset.mem_univ x)
    have hu : f x ≤ a + c := by
      linarith [(le_abs_self (f x - f x₀)).trans (h x x₀)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have havg : p.expect (fun x => f x ^ 2) ≤ (2 * a + c) * p.expect f - a * (a + c) := by
    calc
      _ ≤ ∑ x, p.prob x * ((2 * a + c) * f x - a * (a + c)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hp x) (p.nonneg x)
      _ = _ := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_mul, p.sum_one, one_mul]
        congr 1
        rw [FinDist.expect, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
  nlinarith [sq_nonneg (p.expect f - a - c / 2)]

/-- A bounded replacement change of `c` implies a variance bound of `n c²/4`
under `n` independent observations. -/
public theorem recordMean_sq_le_of_bounded_changes {X : Type} [Fintype X]
    (p : FinDist X) {n : ℕ} (f : (Fin n → X) → ℝ) (c : ℝ)
    (hd : ∀ (i : Fin n) (s t : Fin n → X), (∀ j, j ≠ i → s j = t j) → |f s - f t| ≤ c) :
    recordMean p (fun s => f s ^ 2) ≤ (recordMean p f) ^ 2 + (n : ℝ) * c ^ 2 / 4 := by
  induction n with
  | zero =>
    have h (s : Fin 0 → X) : s = Fin.elim0 := Subsingleton.elim _ _
    simp [recordMean, h, FinDist.probOf]
  | succ n ih =>
    let g (x : X) := recordMean p (fun s => f (Fin.cons x s))
    have hg (x y : X) : |g x - g y| ≤ c := by
      apply recordMean_abs_sub_le
      intro s
      apply hd 0
      intro j hj
      refine Fin.cases ?_ (fun i => ?_) j hj
      · exact fun h => (h rfl).elim
      · intro _
        simp
    have ht (x : X) :
        recordMean p (fun s => (f (Fin.cons x s)) ^ 2) ≤ g x ^ 2 + (n : ℝ) * c ^ 2 / 4 := by
      refine ih (fun s => f (Fin.cons x s)) ?_
      intro i s t hi
      apply hd i.succ
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · intro hk
        simpa using hi k (fun he => hk (congrArg Fin.succ he))
    rw [recordMean_cons p f, recordMean_cons p (fun s => f s ^ 2)]
    change p.expect (fun x => recordMean p (fun s => f (Fin.cons x s) ^ 2)) ≤
      (p.expect g) ^ 2 + ((n + 1 : ℕ) : ℝ) * c ^ 2 / 4
    calc
      _ ≤ p.expect (fun x => g x ^ 2 + (n : ℝ) * c ^ 2 / 4) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ht x) (p.nonneg x)
      _ = p.expect (fun x => g x ^ 2) + (n : ℝ) * c ^ 2 / 4 := by
        unfold FinDist.expect
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [← Finset.sum_mul, p.sum_one, one_mul]
      _ ≤ _ := by
        push_cast
        linarith [expect_sq_le_of_diameter p g c hg]

/-- Paley–Zygmund at half the mean for a nonnegative function under the independent record law. -/
public theorem halfMean_prob_lower {X : Type} [Fintype X] {n : ℕ} (p : FinDist X)
    (f : (Fin n → X) → ℝ) (hf : ∀ s, 0 ≤ f s) :
    ((recordMean p f) / 2) ^ 2 ≤
      p.probEvent (fun s => recordMean p f / 2 ≤ f s) * recordMean p (fun s => f s ^ 2) := by
  let μ := recordMean p f
  let good : Finset (Fin n → X) := Finset.univ.filter (fun s => μ / 2 ≤ f s)
  let w (s : Fin n → X) := p.probOf s
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun s _ => mul_nonneg (weight_nonneg p s) (hf s)
  have hmass : ∑ s ∈ good, w s ≤ 1 := by
    rw [← p.sum_probOf n]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => weight_nonneg p s)
  have hgood : μ / 2 ≤ ∑ s ∈ good, w s * f s := by
    have hpt (s : Fin n → X) :
        w s * f s ≤ (if s ∈ good then w s * f s else 0) + w s * (μ / 2) := by
      by_cases h : s ∈ good
      · simpa [h] using mul_nonneg (weight_nonneg p s) (by linarith : 0 ≤ μ / 2)
      · have hh : f s ≤ μ / 2 := le_of_not_ge (fun hl => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
        simpa [h] using mul_le_mul_of_nonneg_left hh (weight_nonneg p s)
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hpt s)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, show (∑ s, w s) = 1 from p.sum_probOf n,
      one_mul] at hs
    have he : (∑ s, if s ∈ good then w s * f s else 0) = ∑ s ∈ good, w s * f s := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [he] at hs
    change μ ≤ _ at hs
    linarith
  have hCS : (∑ s ∈ good, w s * f s) ^ 2 ≤
      (∑ s ∈ good, w s) * (∑ s ∈ good, w s * f s ^ 2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun s _ => weight_nonneg p s
    · exact fun s _ => mul_nonneg (weight_nonneg p s) (sq_nonneg _)
    · intro s _
      ring_nf
      exact le_rfl
  change (μ / 2) ^ 2 ≤ (∑ s ∈ good, w s) * ∑ s, w s * f s ^ 2
  calc
    _ ≤ (∑ s ∈ good, w s * f s) ^ 2 :=
      (sq_le_sq₀ (by linarith) (Finset.sum_nonneg fun s _ =>
        mul_nonneg (weight_nonneg p s) (hf s))).mpr hgood
    _ ≤ _ := hCS.trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s _ _ =>
        mul_nonneg (weight_nonneg p s) (sq_nonneg _))
      (Finset.sum_nonneg fun s _ => weight_nonneg p s))

/-- Each labelled observation contributes one unit in absolute value across all addresses. -/
private theorem sum_abs_addressScore {X A : Type} [Fintype A] [DecidableEq A]
    (address : X → A) (orient : X → Bool) (z : X × Bool) :
    (∑ a, |addressScore address orient a z|) = 1 := by
  rw [Finset.sum_eq_single (address z.1)]
  · cases h₁ : z.2 <;> cases h₂ : orient z.1 <;> norm_num [addressScore, signValue, h₁, h₂]
  · intro a _ ha
    simp [addressScore, Ne.symm ha]
  · simp

/-- Replacing one observation changes the attainable uniform gap by at most `1/n`. -/
public theorem sampleGap_bounded_replacement {X A : Type} [Fintype A] [DecidableEq A]
    {n : ℕ} (hn : 0 < n) (address : X → A) (orient : X → Bool)
    (i : Fin n) (s t : Fin n → X × Bool) (h : ∀ j, j ≠ i → s j = t j) :
    |sampleGap address orient s - sampleGap address orient t| ≤ 1 / (n : ℝ) := by
  let count (w : Fin n → X × Bool) (a : A) := ∑ j, addressScore address orient a (w j)
  have hd (a : A) : count s a - count t a =
      addressScore address orient a (s i) - addressScore address orient a (t i) := by
    unfold count
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro j _ hj
      rw [h j hj, sub_self]
    · simp
  have hpoint (a : A) : abs (|count s a| - |count t a|) ≤
      |addressScore address orient a (s i)| + |addressScore address orient a (t i)| := by
    calc
      _ ≤ |count s a - count t a| := abs_abs_sub_abs_le _ _
      _ = |addressScore address orient a (s i) - addressScore address orient a (t i)| :=
        congrArg abs (hd a)
      _ ≤ _ := abs_sub _ _
  have habs : abs ((∑ a, |count s a|) - ∑ a, |count t a|) ≤ 2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a, abs (|count s a| - |count t a|) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (|addressScore address orient a (s i)| +
          |addressScore address orient a (t i)|) := Finset.sum_le_sum fun a _ => hpoint a
      _ = 2 := by rw [Finset.sum_add_distrib, sum_abs_addressScore, sum_abs_addressScore]; norm_num
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  change |(∑ a, |count s a|) / (2 * (n : ℝ)) -
    (∑ a, |count t a|) / (2 * (n : ℝ))| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (show 0 < 2 * (n : ℝ) by positivity)]
  calc
    _ ≤ 2 / (2 * (n : ℝ)) := div_le_div_of_nonneg_right habs (by positivity)
    _ = _ := by field_simp

/-- The normalized saturation profile sums over distinct active addresses. -/
@[expose] public noncomputable def saturationProfile {X A : Type} [Fintype X] [Fintype A]
    [DecidableEq A] (p : FinDist X) (address : X → A) (n : ℕ) : ℝ :=
  (∑ a, min ((n : ℝ) * addressMass p address a)
    (Real.sqrt ((n : ℝ) * addressMass p address a))) / (n : ℝ)

/-- The masses of the distinct active addresses account for every observation. -/
private theorem sum_addressMass {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (p : FinDist X) (address : X → A) : (∑ a, addressMass p address a) = 1 := by
  unfold addressMass
  rw [Finset.sum_comm]
  simpa using p.sum_one

/-- The saturation profile is at least the one-address scale. -/
public theorem saturationProfile_minimal {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    (p : FinDist X) (address : X → A) {n : ℕ} (hn : 0 < n) :
    1 / Real.sqrt (n : ℝ) ≤ saturationProfile p address n := by
  let μ (a : A) := (n : ℝ) * addressMass p address a
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hn'
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn)
  have hsum : (∑ a, μ a) = (n : ℝ) := by simp only [μ, ← Finset.mul_sum, sum_addressMass, mul_one]
  have hnonneg (a : A) : 0 ≤ μ a :=
    mul_nonneg hn'.le (Finset.sum_nonneg fun x _ => by split <;> first | exact p.nonneg x | exact le_rfl)
  have hterm (a : A) : μ a / Real.sqrt (n : ℝ) ≤ min (μ a) (Real.sqrt (μ a)) := by
    have hmax : μ a ≤ (n : ℝ) := hsum ▸ Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ a)
    apply le_min
    · apply (div_le_iff₀ hs).mpr
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hs1 (hnonneg a)
    · apply (div_le_iff₀ hs).mpr
      calc
        μ a = Real.sqrt (μ a) * Real.sqrt (μ a) := by rw [← sq, Real.sq_sqrt (hnonneg a)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmax) (Real.sqrt_nonneg _)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hterm a)
  rw [← Finset.sum_div, hsum] at h
  change 1 / Real.sqrt (n : ℝ) ≤ (∑ a, min (μ a) (Real.sqrt (μ a))) / (n : ℝ)
  rw [le_div_iff₀ hn']
  simpa only [div_mul_eq_mul_div, one_mul] using h

/-- With probability at least one twentieth, the same sample's attained generalization gap
is at least one eighth of the saturation profile. -/
public theorem saturationProfile_prob_lower {X A : Type} [Fintype X] [Fintype A]
    [DecidableEq A] (p : FinDist X) {n : ℕ} (hn : 0 < n)
    (address : X → A) (orient : X → Bool) :
    (1 : ℝ) / 20 ≤ (fairLabelLaw p).probEvent (fun s : Fin n → X × Bool =>
      saturationProfile p address n / 8 ≤ sampleGap address orient s) := by
  let f : (Fin n → X × Bool) → ℝ := sampleGap address orient
  let q := fairLabelLaw p
  let μ := recordMean q f
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos hn'
  have hg : ∀ s, 0 ≤ f s := fun s =>
    div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) (by positivity)
  have hmean : saturationProfile p address n / 4 ≤ μ := by
    have h := expected_sampleGap_lower p hn address orient
    unfold saturationProfile
    rw [div_div, mul_comm (n : ℝ)]
    exact h
  have hscale : 1 / Real.sqrt (n : ℝ) ≤ 4 * μ := by
    linarith [saturationProfile_minimal p address hn]
  have hμ : 0 < μ := by linarith [one_div_pos.mpr hs]
  have hprod : 1 ≤ (4 * μ) * Real.sqrt (n : ℝ) := (div_le_iff₀ hs).mp hscale
  have hsquare :=
    (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1)
      (mul_nonneg (by linarith : 0 ≤ 4 * μ) hs.le)).mpr hprod
  rw [mul_pow, Real.sq_sqrt hn'.le] at hsquare
  have hv : (1 : ℝ) / (4 * (n : ℝ)) ≤ 4 * μ ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * (n : ℝ))).mpr
    nlinarith
  have hmoment : recordMean q (fun s => f s ^ 2) ≤ 5 * μ ^ 2 := by
    have h := recordMean_sq_le_of_bounded_changes q f (1 / (n : ℝ))
      (sampleGap_bounded_replacement hn address orient)
    have heq : (n : ℝ) * (1 / (n : ℝ)) ^ 2 / 4 = 1 / (4 * (n : ℝ)) := by
      field_simp
    rw [heq] at h
    change recordMean q (fun s => f s ^ 2) ≤ _
    linarith
  let mass := q.probEvent (fun s => μ / 2 ≤ f s)
  have hp : 0 ≤ mass := Finset.sum_nonneg fun s _ => weight_nonneg q s
  have h := (halfMean_prob_lower q f hg).trans (mul_le_mul_of_nonneg_left hmoment hp)
  have hlow : (1 : ℝ) / 20 ≤ mass := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hμ)
    change (μ / 2) ^ 2 ≤ mass * (5 * μ ^ 2) at h
    nlinarith
  refine hlow.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs'
    have hmid := (Finset.mem_filter.mp hs').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hh : saturationProfile p address n / 8 ≤ μ / 2 := by linarith
      exact hh.trans hmid⟩
  · intro s _ _
    exact weight_nonneg q s

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
