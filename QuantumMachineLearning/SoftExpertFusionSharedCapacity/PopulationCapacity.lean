module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.FiniteAffineLaw
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.LossContraction
import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FiniteGapConfidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper and matching fixed-confidence lower bounds on finite populations

The upper bound permits selection on the training observations and general
bounded Lipschitz losses. For the lower bound, the input law and legal
joint predictions are fixed while the binary labels are sampled fairly.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Multiplying every prediction by a nonnegative scalar costs at most that factor
in the one-sided empirical signed complexity, including zero. -/
public theorem scaled_empirical_width {X S : Type} [Fintype S] [Nonempty S] (f : S → X → ℝ)
    (L : ℝ) (hL : 0 ≤ L) {n : ℕ} (x : Fin n → X) :
    empiricalSignedComplexity (Set.range fun s z => L*f s z) x ≤
      L * empiricalSignedComplexity (Set.range f) x := by
  classical
  unfold empiricalSignedComplexity
  rw [← mul_div_assoc, Finset.mul_expect]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.expect_le_expect
  intro σ _
  apply csSup_le ((Set.range_nonempty _).image _)
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
  have hb : BddAbove ((fun h : X → ℝ => ∑ i, fairSign (σ i)*h (x i)) '' Set.range f) :=
    ((Set.finite_range _).image _).bddAbove
  have h := le_csSup hb (show (∑ i, fairSign (σ i)*f t (x i)) ∈ _ from ⟨f t,⟨t,rfl⟩,rfl⟩)
  apply le_trans _ (mul_le_mul_of_nonneg_left h hL)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by dsimp; nlinarith only

/-- A finite labelled input space can already encode the observed label. Each coordinate
loss obeys its Lipschitz constraint at that same observation and the empirical supremum
uses the true shared parameter settings. -/
public theorem fused_population_upper {X S : Type} [Fintype X] [DecidableEq X]
    [Fintype S] [Nonempty S] (p : FinDist X) {n : ℕ} (hn : 0 < n) (w : X → ℝ)
    (first second : S → X → ℝ) (score_bound : ∀ s x, |fused w first second s x| ≤ 1)
    (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hl : ∀ s x, loss x (fused w first second s x) ∈ Set.Icc 0 1)
    (lip : ∀ x u v, |loss x u - loss x v| ≤ L*|u-v|) (t : ℝ) (ht : 0 < t) :
    p.probEvent (fun sample : Fin n → X => ∃ s, 2*L*recordMean p
      (fun xs : Fin n → X => empiricalSignedComplexity (Set.range (fused w first second)) xs) + t <
      p.expect (fun x => loss x (fused w first second s x)) -
        FinDist.avg (fun x => loss x (fused w first second s x)) sample) ≤
      Real.exp (-2*(n:ℝ)*t^2) := by
  classical
  let f := fused w first second
  let g := fun s x => loss x (f s x)
  have per (xs : Fin n → X) : empiricalSignedComplexity (Set.range g) xs ≤
      L * empiricalSignedComplexity (Set.range f) xs := by
    refine (empirical_loss_contraction (fun s x => L*f s x) g xs (B:=L) ?_ hl ?_).trans
      (scaled_empirical_width f L hL xs)
    · intro s x
      rw [abs_mul,abs_of_nonneg hL]
      exact mul_le_of_le_one_right hL (score_bound s x)
    · intro x s s'
      rw [← mul_sub,abs_mul,abs_of_nonneg hL]
      exact lip ..
  have avg := record_mono p per
  have scale (h : (Fin n → X) → ℝ) :
      recordMean p (fun s => L * h s) = L * recordMean p h := by
    unfold recordMean
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [scale] at avg
  apply le_trans _ (finite_uniform_risk_tail hn p g hl t ht)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · refine @Finset.monotone_filter_right _ _ _ _ _ (fun _ => Classical.propDecidable _) ?_
    rintro s _ ⟨θ,hθ⟩
    refine ⟨θ,?_⟩
    change 2 * recordMean p (fun s : Fin n → X => empiricalSignedComplexity (Set.range g) s) + t < _
    dsimp only [g,f] at avg ⊢
    linarith
  · intro s _ _
    exact Finset.prod_nonneg fun j _ => p.nonneg (s j)

/-- Record expectation of a constant uses the normalized product law. -/
private theorem record_const {X : Type} [Fintype X] (p : FinDist X) (n : ℕ) (a : ℝ) :
    recordMean (n:=n) p (fun _ => a) = a := by
  simp [recordMean, ← Finset.sum_mul, p.sum_probOf]

/-- Population variance on actual independent records, expressed as a centered second moment. -/
private theorem record_variance {X : Type} [Fintype X] (p : FinDist X) {n : ℕ}
    (G : (Fin n → X) → ℝ) :
    recordMean p (fun s => (G s - recordMean p G)^2) =
      recordMean p (fun s => G s ^ 2) - (recordMean p G)^2 := by
  let μ := recordMean p G
  have h (s : Fin n → X) : p.probOf s * (G s - μ)^2 =
      p.probOf s * (G s)^2 - 2*μ * (p.probOf s * G s) + p.probOf s * μ^2 := by ring
  change (∑ s, p.probOf s * (G s - μ)^2) = _ - μ^2
  rw [Finset.sum_congr rfl (fun s _ => h s), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, p.sum_probOf, one_mul]
  change recordMean p (fun s => G s ^ 2) - 2*μ*μ + μ^2 = recordMean p (fun s => G s ^ 2) - μ^2
  ring

/-- A large positive mean controls a lower quantile even when individual gain values can
have either sign. This is a one-sided Chebyshev argument on the actual record space. -/
private theorem large_mean_event {X : Type} [Fintype X] (p : FinDist X) {n : ℕ}
    (G : (Fin n → X) → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hvar : recordMean p (fun s => (G s - μ)^2) ≤ μ^2/16) :
    (3:ℝ)/4 ≤ p.probEvent (fun s => μ/2 ≤ G s) := by
  classical
  let I (s : Fin n → X) : ℝ := if μ/2 ≤ G s then 1 else 0
  have hb (s : Fin n → X) : (μ/2)^2 ≤ (G s - μ)^2 + I s*(μ/2)^2 := by
    by_cases h : μ/2 ≤ G s
    · simp [I,h,sq_nonneg]
    · have hg : μ/2 ≤ μ - G s := by linarith
      have h₁ := (sq_le_sq₀ (by positivity) (by linarith)).mpr hg
      simp only [I, h, ite_false, zero_mul, add_zero]
      nlinarith only [h₁]
  have H := record_mono p hb
  rw [record_const] at H
  have re : recordMean p (fun s => (G s-μ)^2 + I s*(μ/2)^2) =
       recordMean p (fun s => (G s-μ)^2) + recordMean p I * (μ/2)^2 := by
    simp only [recordMean,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul]
  rw [re] at H
  rw [record_event]
  change 3/4 ≤ recordMean p I
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hμ)).mp
  nlinarith only [H,hvar]

/-- Gain for the same finite parameter class changes by at most 1/n under replacement of
one labelled row. All population risks in this actual law equal one half. -/
private theorem affine_change {X S : Type} [Fintype X] [Fintype S] [Nonempty S]
    (p : FinDist X) (f : S → X → ℝ) (hf : ∀ θ x, |f θ x| ≤ 1) {n : ℕ}
    (i : Fin n) (s t : Fin n → X × Bool) (hs : ∀ j, j ≠ i → s j = t j) :
    |affineWorst f s - affineWorst f t| ≤ 1/(n:ℝ) := by
  let ell := fun θ (z : X × Bool) => affineLoss (f θ z.1) z.2
  have h := gap_change (fairLabelLaw p) ell
    (fun θ z => affineLoss_mem (hf θ z.1) z.2) i s t hs
  have hr (θ : S) : (fairLabelLaw p).expect (ell θ) = 1/2 := affine_population p (f θ)
  simpa only [hr,signTop, FinDist.avg,ell, affineWorst] using h

/-- For every finite input law and every nonempty finite set of bounded joint predictions,
one shared fair-label loss attains the population width plus the sampling baseline with
fixed probability. The coefficient 1/120 and the probability 1/24 hold at every n>0. -/
public theorem affine_population_lower {X S : Type} [Fintype X] [Fintype S] [Nonempty S]
    (p : FinDist X) (f : S → X → ℝ) (hf : ∀ θ x, |f θ x| ≤ 1) {n : ℕ} (hn : 0 < n) :
    let B := recordMean p (fun x : Fin n → X => empiricalSignedComplexity (Set.range f) x)
    (1:ℝ)/24 ≤ (fairLabelLaw p).probEvent (fun s : Fin n → X × Bool =>
      (B + 1/Real.sqrt n)/120 ≤ affineWorst f s) := by
  classical
  let B := recordMean p (fun x : Fin n → X => empiricalSignedComplexity (Set.range f) x)
  let μ := B/6
  let q := fairLabelLaw p
  let G := affineWorst (n:=n) f
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hnp
  have hrs := Real.sq_sqrt hnp.le
  have mean : recordMean q G = μ := affine_mean_width p f hn
  have mono {a b : ℝ} (hab : a ≤ b) : q.probEvent (fun s => b ≤ G s) ≤ q.probEvent (fun s => a ≤ G s) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab.trans (Finset.mem_filter.mp hs).2⟩
    · intro s _ _
      exact Finset.prod_nonneg fun j _ => q.nonneg (s j)
  change 1/24 ≤ q.probEvent (fun s => (B+1/Real.sqrt n)/120 ≤ G s)
  by_cases hB : B ≤ 12/Real.sqrt n
  · refine (baseline_affine_lower p f hf hn).trans (mono ?_)
    calc
      (B+1/Real.sqrt n)/120 ≤ (12/Real.sqrt n + 1/Real.sqrt n)/120 :=
        div_le_div_of_nonneg_right (add_le_add hB le_rfl) (by norm_num)
      _ = 13/(120*Real.sqrt n) := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hs : (2/3:ℝ)*Real.sqrt n ≤ Real.sqrt ((n:ℝ)/2) := by
          apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
          rw [mul_pow, hrs, Real.sq_sqrt (by positivity)]
          linarith
        nlinarith only [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 120*Real.sqrt (n:ℝ)),hrs]
  · have hx := (div_lt_iff₀ hr).mp (lt_of_not_ge hB)
    have hBp : 0 < B := lt_trans (div_pos (by norm_num) hr) (lt_of_not_ge hB)
    have hmup : 0 < μ := by dsimp [μ]; positivity
    have hov : 4 ≤ (n:ℝ)*μ^2 := by
      have h : 2 ≤ μ * Real.sqrt n := by dsimp [μ]; linarith
      have hh := (sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (by positivity)).mpr h
      rw [mul_pow,hrs] at hh
      nlinarith only [hh]
    have hvar := recordMean_sq_le_of_bounded_changes q G (1/(n:ℝ)) (affine_change p f hf)
    have hVar : recordMean q (fun s => (G s - μ)^2) ≤ μ^2/16 := by
      rw [← mean, record_variance, mean]
      have h₁ : (n:ℝ)*(1/(n:ℝ))^2/4 = 1/(4*n) := by field_simp
      rw [mean,h₁] at hvar
      have h₂ : 1/(4*(n:ℝ)) ≤ μ^2/16 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
        nlinarith only [hov]
      linarith
    refine (show (1:ℝ)/24 ≤ 3/4 by norm_num).trans
      ((large_mean_event q G μ hmup hVar).trans (mono ?_))
    have hbase : 1/Real.sqrt (n:ℝ) ≤ B := (div_le_div_of_nonneg_right
      (by norm_num : (1:ℝ)≤12) hr.le).trans (le_of_not_ge hB)
    dsimp [μ]
    linarith

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
