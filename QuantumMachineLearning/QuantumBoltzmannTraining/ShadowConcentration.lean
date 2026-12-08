module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!

# Concentration and union bound for the per-round moment estimates (Lemma 10a, Hoeffding form)

Research draft `closed-loop-calibration`,
Section 2.2 (Lemma 10a / Theorem 10). The draft's Lemma 10a uses Bernstein's inequality with the
shadow second moment `E X² = 3^w`; Mathlib currently provides Hoeffding's inequality, so this file
proves the **Hoeffding variant**: estimates bounded in `[a, b]` (for classical shadows of a weight-`k`
Pauli, `[-3^k, 3^k]`, so `((b - a)/2)² = 9^k`) and the resulting sample size
`N ≥ 2 c log(2m/δ) / t²` with `c = ((b - a)/2)²`, i.e. `9^k` in place of the draft's `3^k`.

Proved here:

* `abs_sum_centered_tail` — two-sided Hoeffding: for independent `X i ∈ [a, b]` a.s.,
  `μ.real {ω | ε ≤ |∑_{i<n} (X i ω - E X i)|} ≤ 2 exp (-ε² / (2 n c))`.
* `union_abs_sum_centered_tail` — union bound over `m` coordinates `j ∈ s` (independence is
  only assumed *within* each coordinate's sample sequence).
* `two_mul_card_exp_le` — sample-size arithmetic: `N ≥ 2 c log (2 m / δ) / t²` gives
  `2 m exp (-(N t)² / (2 N c)) ≤ δ`.
* `union_mean_dev_le` — combined: with that `N`, all `m` empirical means are within `t` of their
  expectations except with probability at most `δ`.
* `shadow_param` — for shadow estimates in `[-3^k, 3^k]` the parameter `c` equals `9^k`.

Not proved here: the Bernstein form (`3^k`), the classical-shadow variance identity, and the union
bound over rounds of Theorem 10 (an instance of `union_abs_sum_centered_tail` with index set
`rounds × coordinates`, given independence of fresh samples).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace QuantumMachineLearning.QuantumBoltzmannTraining.ShadowConcentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Hoeffding's lemma packaged: centered bounded variables are sub-Gaussian. -/
lemma centered_subG {X : Ω → ℝ} {a b : ℝ} (hm : Measurable X) (hb : ∀ ω, X ω ∈ Set.Icc a b) :
    HasSubgaussianMGF (fun ω ↦ X ω - μ[X]) ((‖b - a‖₊ / 2) ^ 2) μ :=
  hasSubgaussianMGF_of_mem_Icc hm.aemeasurable (Filter.Eventually.of_forall hb)

/-- **Two-sided Hoeffding inequality** for independent variables bounded in `[a, b]`. -/
theorem abs_sum_centered_tail {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) {a b : ℝ}
    (hm : ∀ i, Measurable (X i)) (hb : ∀ i ω, X i ω ∈ Set.Icc a b) (n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|}
      ≤ 2 * exp (-ε ^ 2 / (2 * n * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0))) := by
  set c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  -- centered and negated-centered families are independent
  have hY : iIndepFun (fun i ω ↦ X i ω - μ[X i]) μ := by
    have := h_indep.comp (fun i (x : ℝ) ↦ x - μ[X i]) (fun i ↦ measurable_id.sub_const _)
    simpa only [Function.comp_def] using this
  have hZ : iIndepFun (fun i ω ↦ -(X i ω - μ[X i])) μ := by
    have := h_indep.comp (fun i (x : ℝ) ↦ -(x - μ[X i]))
      (fun i ↦ (measurable_id.sub_const _).neg)
    simpa only [Function.comp_def] using this
  have hsubY : ∀ i < n, HasSubgaussianMGF (fun ω ↦ X i ω - μ[X i]) c μ :=
    fun i _ ↦ centered_subG (hm i) (hb i)
  have hsubZ : ∀ i < n, HasSubgaussianMGF (fun ω ↦ -(X i ω - μ[X i])) c μ :=
    fun i _ ↦ (centered_subG (μ := μ) (hm i) (hb i)).neg
  have h1 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hY hsubY hε
  have h2 := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hZ hsubZ hε
  have hsub : {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|}
      ⊆ {ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])}
        ∪ {ω | ε ≤ ∑ i ∈ Finset.range n, -(X i ω - μ[X i])} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs'.1 hω with h | h
    · right
      simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib]
      linarith
    · left; exact h
  calc μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|}
      ≤ μ.real ({ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])}
        ∪ {ω | ε ≤ ∑ i ∈ Finset.range n, -(X i ω - μ[X i])}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])}
        + μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, -(X i ω - μ[X i])} := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- **Union bound** over a finite set `s` of coordinates; each coordinate `j` has its own
independent sample sequence `X j`, all bounded in `[a, b]`. -/
theorem union_abs_sum_centered_tail {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    (h_indep : ∀ j, iIndepFun (X j) μ) {a b : ℝ} (hm : ∀ j i, Measurable (X j i))
    (hb : ∀ j i ω, X j i ω ∈ Set.Icc a b) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real (⋃ j ∈ s, {ω | ε ≤ |∑ i ∈ Finset.range n, (X j i ω - μ[X j i])|})
      ≤ s.card * (2 * exp (-ε ^ 2 / (2 * n * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0)))) := by
  calc _ ≤ ∑ j ∈ s, μ.real {ω | ε ≤ |∑ i ∈ Finset.range n, (X j i ω - μ[X j i])|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ s, 2 * exp (-ε ^ 2 / (2 * n * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0))) :=
        Finset.sum_le_sum fun j _ ↦ abs_sum_centered_tail (h_indep j) (hm j) (hb j) n hε
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **Sample-size arithmetic** of Lemma 10a (Hoeffding form): if `N ≥ 2 c log (2m/δ) / t²`
then `2 m exp (-(N t)² / (2 N c)) ≤ δ`. -/
theorem two_mul_card_exp_le {m N c t δ : ℝ} (hm : 0 < m) (hN : 0 < N) (hc : 0 < c)
    (ht : 0 < t) (hδ : 0 < δ) (hNge : 2 * c * log (2 * m / δ) / t ^ 2 ≤ N) :
    m * (2 * exp (-(N * t) ^ 2 / (2 * N * c))) ≤ δ := by
  have hexp : -(N * t) ^ 2 / (2 * N * c) = -(N * t ^ 2 / (2 * c)) := by
    field_simp
  have hlog : log (2 * m / δ) ≤ N * t ^ 2 / (2 * c) := by
    rw [div_le_iff₀ (by positivity)] at hNge
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hpos : 0 < 2 * m / δ := by positivity
  have h1 : 2 * m / δ ≤ exp (N * t ^ 2 / (2 * c)) := by
    calc 2 * m / δ = exp (log (2 * m / δ)) := (exp_log hpos).symm
      _ ≤ _ := exp_le_exp.2 hlog
  rw [hexp, exp_neg]
  have he : 0 < exp (N * t ^ 2 / (2 * c)) := exp_pos _
  rw [div_le_iff₀ hδ] at h1
  have : m * (2 * (exp (N * t ^ 2 / (2 * c)))⁻¹) = 2 * m / exp (N * t ^ 2 / (2 * c)) := by
    field_simp
  rw [this, div_le_iff₀ he]
  linarith

/-- **Lemma 10a (Hoeffding form), combined.** With `N ≥ 2 c log (2m/δ)/t²` independent
samples per coordinate (`c = ((b-a)/2)²`), the probability that some empirical mean deviates from
its expectation by at least `t` is at most `δ`. -/
theorem union_mean_dev_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {X : ι → ℕ → Ω → ℝ}
    (h_indep : ∀ j, iIndepFun (X j) μ) {a b : ℝ} (hab : a < b) (hm : ∀ j i, Measurable (X j i))
    (hb : ∀ j i ω, X j i ω ∈ Set.Icc a b) {N : ℕ} (hN : 0 < N) {t δ : ℝ} (ht : 0 < t)
    (hδ : 0 < δ)
    (hNge : 2 * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * log (2 * s.card / δ) / t ^ 2 ≤ N) :
    μ.real (⋃ j ∈ s, {ω | N * t ≤ |∑ i ∈ Finset.range N, (X j i ω - μ[X j i])|}) ≤ δ := by
  have hNt : (0 : ℝ) ≤ N * t := by positivity
  refine (union_abs_sum_centered_tail s h_indep hm hb N hNt).trans ?_
  have hcpos : (0 : ℝ) < ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) := by
    have : (0 : ℝ) < b - a := sub_pos.2 hab
    have : (0 : ℝ≥0) < ‖b - a‖₊ := by
      rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_zero, Real.norm_eq_abs]
      exact abs_pos.2 (ne_of_gt this)
    exact_mod_cast (by positivity : (0 : ℝ≥0) < (‖b - a‖₊ / 2) ^ 2)
  exact two_mul_card_exp_le (by exact_mod_cast hs.card_pos) (by exact_mod_cast hN) hcpos ht hδ
    hNge

/-- For single-shot classical-shadow estimates of a weight-`k` Pauli (values in `[-3^k, 3^k]`)
the Hoeffding parameter `((b - a)/2)²` is `9^k`. -/
lemma shadow_param (k : ℕ) :
    (((‖(3 : ℝ) ^ k - (-(3 : ℝ) ^ k)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 9 ^ k := by
  have h3 : (0 : ℝ) ≤ 3 ^ k := by positivity
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, sub_neg_eq_add,
    NNReal.coe_ofNat]
  rw [abs_of_nonneg (by linarith), show (9 : ℝ) = 3 ^ 2 by norm_num, ← pow_mul, pow_mul']
  ring

end QuantumMachineLearning.QuantumBoltzmannTraining.ShadowConcentration
