module

public import Mathlib.Probability.Moments.SubGaussian
public import QuantumMachineLearning.QuantumBoltzmannTraining.ClassicalCalibration
public import QuantumMachineLearning.QuantumBoltzmannTraining.BiasedCoordinateDescent

/-!

# Theorem 9 in the commuting (classical exponential-family) case

Research draft `closed-loop-calibration`,
Theorem 9 and Corollary 9a specialised to a finite configuration space `X`, features
`φ j : X → ℝ` with `|φ j x| ≤ M` (inverse temperature absorbed: `M = β` for `±1`-valued
features), and the loss `S(θ) = kl q (gibbs (energy φ h0 θ))`.

Proved here:

* `sum_mul_exp_le` — Hoeffding's lemma for a finite weight vector (via Mathlib's
  `hasSubgaussianMGF_of_mem_Icc`).
* `klLoss_coordSmooth` — `S` is coordinate-wise smooth with constant `M ^ 2` relative to the
  moment-difference gradient `klGrad j = E_q φ j - E_{gibbs θ} φ j`.
* `klLoss_nonneg` — `S ≥ 0` (Gibbs' inequality), so `fmin = 0`.
* `klLoss_zero_le_log_card` — at `θ = 0`, `h0 = 0`: `S(0) ≤ log |X|` (`= n log 2` for `n` bits).
* `gs_moment_guarantee` — for any GS-CD(τ) run with per-coordinate oracle bias `≤ B < τ / 2`
  there is a round `r ≤ ⌊S(θ₀) / (τ (τ - 2B) / (2M²))⌋₊` at which the test passes, and there
  every moment error `|E_q φ j - E_{gibbs θ_r} φ j| ≤ τ + B`.

Not covered: the non-commuting (quantum) case; the probabilistic oracle (Theorem 10).
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

open Finset MeasureTheory ProbabilityTheory

/-- Hoeffding's lemma for a finite probability vector and a `[-1, 1]`-valued function. -/
theorem sum_mul_exp_le_of_abs_le_one {X : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (c : X → ℝ) (hc : ∀ x, |c x| ≤ 1) (t : ℝ) :
    ∑ x, p x * Real.exp (t * c x) ≤ Real.exp (t * ∑ x, p x * c x + t ^ 2 / 2) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ => trivial⟩
  let μ : Measure X := ∑ x, ENNReal.ofReal (p x) • Measure.dirac x
  have hsing : ∀ x, μ.real {x} = p x := by
    intro x
    simp only [μ, measureReal_def, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      Measure.dirac_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · simp [hp x]
    · intro y _ hy; simp [Set.indicator, hy]
    · simp
  have hint : ∀ g : X → ℝ, ∫ x, g x ∂μ = ∑ x, p x * g x := by
    intro g
    have hfin : IsFiniteMeasure μ := by
      constructor
      simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.sum_lt_top.mpr (fun x _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (measure_lt_top _ _))
    rw [integral_fintype (Integrable.of_finite)]
    simp [hsing]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => hp x), hp1, ENNReal.ofReal_one]
  have hm : AEMeasurable c μ := (Measurable.of_discrete).aemeasurable
  have hb : ∀ᵐ x ∂μ, c x ∈ Set.Icc (-1 : ℝ) 1 :=
    Filter.Eventually.of_forall (fun x => abs_le.mp (hc x))
  have hsg := hasSubgaussianMGF_of_mem_Icc hm hb
  have h := hsg.mgf_le t
  have hpar : (((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 := by
    norm_num [nnnorm, Real.nnnorm_of_nonneg]
  rw [hpar, mgf, hint, hint] at h
  have e : ∑ x, p x * Real.exp (t * c x) =
      Real.exp (t * ∑ x, p x * c x) * ∑ x, p x * Real.exp (t * (c x - ∑ y, p y * c y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [show t * c x = t * (∑ y, p y * c y) + t * (c x - ∑ y, p y * c y) by ring, Real.exp_add]
    ring
  rw [e, Real.exp_add]
  have : ∑ x, p x * Real.exp (t * (c x - ∑ y, p y * c y)) ≤ Real.exp (t ^ 2 / 2) := by
    simpa using h
  exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le

/-- Hoeffding's lemma for a finite probability vector and an `[-M, M]`-valued function. -/
theorem sum_mul_exp_le {X : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (c : X → ℝ) (M : ℝ) (hM : 0 < M) (hc : ∀ x, |c x| ≤ M) (t : ℝ) :
    ∑ x, p x * Real.exp (t * c x) ≤ Real.exp (t * ∑ x, p x * c x + M ^ 2 * t ^ 2 / 2) := by
  have hc' : ∀ x, |c x / M| ≤ 1 := fun x => by
    rw [abs_div, abs_of_pos hM, div_le_one hM]; exact hc x
  have h := sum_mul_exp_le_of_abs_le_one p hp hp1 (fun x => c x / M) hc' (t * M)
  have e1 : ∀ x, t * M * (c x / M) = t * c x := fun x => by field_simp
  have e2 : t * M * ∑ x, p x * (c x / M) = t * ∑ x, p x * c x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    field_simp
  simp only [e1] at h
  rw [e2] at h
  calc _ ≤ _ := h
    _ = _ := by ring_nf

variable {X ι : Type*} [Fintype X] [Fintype ι] [DecidableEq ι]

/-- Loss `S(θ) = kl q (gibbs (energy φ h0 θ))`. -/
noncomputable def klLoss (q : X → ℝ) (φ : ι → X → ℝ) (h0 : X → ℝ) (θ : ι → ℝ) : ℝ :=
  kl q (gibbs (energy φ h0 θ))

/-- Moment-difference gradient `E_q φ j - E_{gibbs θ} φ j`. -/
noncomputable def klGrad (q : X → ℝ) (φ : ι → X → ℝ) (h0 : X → ℝ) (θ : ι → ℝ) (j : ι) : ℝ :=
  expect q (φ j) - expect (gibbs (energy φ h0 θ)) (φ j)

omit [Fintype X] in
theorem energy_add_single (φ : ι → X → ℝ) (h0 : X → ℝ) (θ : ι → ℝ) (j : ι) (t : ℝ) (x : X) :
    energy φ h0 (θ + Pi.single j t) x = energy φ h0 θ x + t * φ j x := by
  simp only [energy, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

omit [DecidableEq ι] in
/-- Partition function along a coordinate: `Z(E + t c) = Z(E) * ∑ gibbs E x * exp (-t c x)`. -/
theorem partition_add_mul [Nonempty X] (E c : X → ℝ) (t : ℝ) :
    partition (fun x => E x + t * c x) =
      partition E * ∑ x, gibbs E x * Real.exp ((-t) * c x) := by
  unfold gibbs partition
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hZ : (∑ y, Real.exp (-E y)) ≠ 0 :=
    (Finset.sum_pos (fun y _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  rw [show -(E x + t * c x) = -E x + (-t) * c x by ring, Real.exp_add]
  field_simp

/-- The commuting loss is coordinate-wise smooth with constant `M ^ 2`. -/
theorem klLoss_coordSmooth [Nonempty X] (q : X → ℝ) (hq1 : ∑ x, q x = 1) (φ : ι → X → ℝ)
    (h0 : X → ℝ) (M : ℝ) (hM : 0 < M) (hφ : ∀ j x, |φ j x| ≤ M) :
    CoordSmooth (klLoss q φ h0) (klGrad q φ h0) (M ^ 2) := by
  intro θ j t
  set E := energy φ h0 θ with hE
  have hE' : energy φ h0 (θ + Pi.single j t) = fun x => E x + t * φ j x := by
    funext x; exact energy_add_single φ h0 θ j t x
  unfold klLoss klGrad
  rw [hE', kl_gibbs q hq1, kl_gibbs q hq1, partition_add_mul E (φ j) t]
  have hg0 : ∀ x, 0 ≤ gibbs E x := fun x => (gibbs_pos E x).le
  have hH := sum_mul_exp_le (gibbs E) hg0 (sum_gibbs E) (φ j) M hM (hφ j) (-t)
  have hS : 0 < ∑ x, gibbs E x * Real.exp ((-t) * φ j x) :=
    Finset.sum_pos (fun x _ => mul_pos (gibbs_pos E x) (Real.exp_pos _)) Finset.univ_nonempty
  have hlog : Real.log (∑ x, gibbs E x * Real.exp ((-t) * φ j x)) ≤
      (-t) * ∑ x, gibbs E x * φ j x + M ^ 2 * (-t) ^ 2 / 2 := by
    have := Real.log_le_log hS hH
    rwa [Real.log_exp] at this
  rw [Real.log_mul (partition_pos E).ne' hS.ne']
  have hexp : expect q (fun x => E x + t * φ j x) = expect q E + t * expect q (φ j) := by
    unfold expect
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  rw [hexp]
  unfold expect at hlog ⊢
  nlinarith [hlog]

omit [DecidableEq ι] in
/-- Gibbs' inequality for the loss: `klLoss ≥ 0`. -/
theorem klLoss_nonneg [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1)
    (φ : ι → X → ℝ) (h0 : X → ℝ) (θ : ι → ℝ) : 0 ≤ klLoss q φ h0 θ :=
  kl_nonneg_gibbs q hq hq1 _

omit [DecidableEq ι] in
/-- Initial gap at `θ = 0`, `h0 = 0`: `S(0) ≤ log |X|`. -/
theorem klLoss_zero_le_log_card [Nonempty X] (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (φ : ι → X → ℝ) :
    klLoss q φ (fun _ => 0) 0 ≤ Real.log (Fintype.card X) := by
  unfold klLoss
  rw [kl_gibbs q hq1]
  have hE : energy φ (fun _ => 0) 0 = fun _ => 0 := by
    funext x; simp [energy]
  have hZ : partition (fun _ : X => (0 : ℝ)) = Fintype.card X := by
    simp [partition]
  have hexp : expect q (fun _ : X => (0 : ℝ)) = 0 := by simp [expect]
  rw [hE, hZ, hexp]
  have hneg : ∑ x, q x * Real.log (q x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x _
    have hle : q x ≤ 1 := by
      rw [← hq1]
      exact Finset.single_le_sum (fun y _ => hq y) (Finset.mem_univ x)
    exact mul_nonpos_of_nonneg_of_nonpos (hq x) (Real.log_nonpos (hq x) hle)
  linarith

/-- Theorem 9, commuting case: every GS-CD(τ) run on `klLoss` with per-coordinate oracle bias
`≤ B`, `2B < τ`, step `1/M²`, stops within `⌊S(θ₀) / (τ (τ - 2B) / (2M²))⌋₊` rounds, and at
that round every moment error is at most `τ + B`. -/
theorem gs_moment_guarantee [Nonempty X] [Nonempty ι] (q : X → ℝ) (hq : ∀ x, 0 ≤ q x)
    (hq1 : ∑ x, q x = 1) (φ : ι → X → ℝ) (h0 : X → ℝ) (M B τ : ℝ) (hM : 0 < M)
    (hφ : ∀ j x, |φ j x| ≤ M) (hτ : 2 * B < τ)
    (R : GSRun (klLoss q φ h0) (klGrad q φ h0) (M ^ 2) B) :
    ∃ r ≤ ⌊klLoss q φ h0 (R.θ 0) / (τ * (τ - 2 * B) / (2 * M ^ 2))⌋₊,
      R.Stops τ r ∧
        ∀ j, |expect q (φ j) - expect (gibbs (energy φ h0 (R.θ r))) (φ j)| ≤ τ + B := by
  have hs := klLoss_coordSmooth q hq1 φ h0 M hM hφ
  have hL : 0 < M ^ 2 := by positivity
  obtain ⟨r, hr, hstop⟩ := R.exists_stop_le (fmin := 0) hs hL hτ
    (fun θ => klLoss_nonneg q hq hq1 φ h0 θ)
  refine ⟨r, by simpa using hr, hstop, fun j => ?_⟩
  exact abs_grad_le_of_stop (g := klGrad q φ h0 (R.θ r)) hstop (R.bias r) j

end QuantumMachineLearning.QuantumBoltzmannTraining
