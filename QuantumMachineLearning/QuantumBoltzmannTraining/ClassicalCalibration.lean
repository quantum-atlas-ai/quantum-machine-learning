module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!

# Calibration identities for finite exponential families (commuting case)

This module formalizes the *commuting* (classical, diagonal-Hamiltonian) case of the
closed-loop calibration identities in
`closed-loop-calibration`.

Setting: a finite configuration space `X`, features `φ : ι → X → ℝ`, an offset energy
`h0 : X → ℝ`, and the shifted Gibbs family `gibbs (energy φ h0 θ)` with
`energy φ h0 θ x = h0 x + ∑ j, θ j * φ j x` (inverse temperature absorbed into the energy).
`kl p q = ∑ x, p x * (log (p x) - log (q x))` is the Kullback–Leibler divergence.

Proved here:

* `kl_nonneg_gibbs` — Gibbs' inequality against a Gibbs law.
* `abs_expect_sub_le` — bias transfer `|E_p f - E_q f| ≤ B * ∑ |p - q|`.
* `gibbs_energy_inSpan` — an offset inside `span {1, φ}` is a reparametrization
  (in-span miscalibration does not change the realised family).
* `kl_pythagoras` — Pythagorean identity at a moment-matching parameter of the shifted family.
* `excess_eq_kl_add` and `excess_eq_sub_kl` — the two exact forms of the excess
  `kl p σ̂ - kl p ρ` between a moment-matched shifted model `σ̂` and a moment-matched
  unshifted model `ρ`.
* `kl_add_kl_eq` and `excess_le_two_mul_of_realizable` — symmetrized identity and the bound
  `0 ≤ kl ρ σ̂ ≤ E_ρ h0 - E_σ̂ h0 ≤ 2 B` for a realisable target.

Not covered: the non-commuting (quantum) statements, existence of moment-matching
parameters, convergence of the training loop, and strict positivity of the excess.
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

open Finset

variable {X ι : Type*} [Fintype X] [Fintype ι]

/-- Partition function `∑ x, exp (-E x)` of an energy function. -/
noncomputable def partition (E : X → ℝ) : ℝ := ∑ x, Real.exp (-E x)

/-- Gibbs law `exp (-E x) / partition E`. -/
noncomputable def gibbs (E : X → ℝ) (x : X) : ℝ := Real.exp (-E x) / partition E

/-- Expectation `∑ x, p x * f x` of `f` under the weight vector `p`. -/
def expect (p f : X → ℝ) : ℝ := ∑ x, p x * f x

/-- Kullback–Leibler divergence `∑ x, p x * (log (p x) - log (q x))`. -/
noncomputable def kl (p q : X → ℝ) : ℝ := ∑ x, p x * (Real.log (p x) - Real.log (q x))

/-- Shifted linear energy `h0 x + ∑ j, θ j * φ j x`. -/
def energy (φ : ι → X → ℝ) (h0 : X → ℝ) (θ : ι → ℝ) (x : X) : ℝ :=
  h0 x + ∑ j, θ j * φ j x

/-- `p` and `q` have the same feature moments. -/
def MomentsMatch (φ : ι → X → ℝ) (p q : X → ℝ) : Prop :=
  ∀ j, expect p (φ j) = expect q (φ j)

/-- The partition function is positive on a nonempty space. -/
theorem partition_pos [Nonempty X] (E : X → ℝ) : 0 < partition E := by
  unfold partition
  exact Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs weights are positive. -/
theorem gibbs_pos [Nonempty X] (E : X → ℝ) (x : X) : 0 < gibbs E x :=
  div_pos (Real.exp_pos _) (partition_pos E)

/-- Gibbs weights sum to one. -/
theorem sum_gibbs [Nonempty X] (E : X → ℝ) : ∑ x, gibbs E x = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (partition_pos E).ne'

/-- `log (gibbs E x) = -E x - log (partition E)`. -/
theorem log_gibbs [Nonempty X] (E : X → ℝ) (x : X) :
    Real.log (gibbs E x) = -E x - Real.log (partition E) := by
  unfold gibbs
  rw [Real.log_div (Real.exp_pos _).ne' (partition_pos E).ne', Real.log_exp]

/-- Gibbs laws are invariant under adding a constant to the energy. -/
theorem gibbs_add_const [Nonempty X] (E : X → ℝ) (c : ℝ) :
    gibbs (fun x => E x + c) = gibbs E := by
  funext x
  have hZ : partition (fun x => E x + c) = Real.exp (-c) * partition E := by
    unfold partition
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Real.exp_add]
    ring_nf
  unfold gibbs
  rw [hZ]
  have h1 : Real.exp (-(E x + c)) = Real.exp (-c) * Real.exp (-E x) := by
    rw [← Real.exp_add]; ring_nf
  rw [h1, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- An offset lying in `span {1, φ}` only reparametrizes the family:
`gibbs (energy φ (a0 + ∑ a_j φ_j) θ) = gibbs (energy φ 0 (θ + a))`. -/
theorem gibbs_energy_inSpan [Nonempty X] (φ : ι → X → ℝ) (a0 : ℝ) (a θ : ι → ℝ) :
    gibbs (energy φ (fun x => a0 + ∑ j, a j * φ j x) θ) =
      gibbs (energy φ (fun _ => 0) (θ + a)) := by
  have : energy φ (fun x => a0 + ∑ j, a j * φ j x) θ =
      fun x => energy φ (fun _ => 0) (θ + a) x + a0 := by
    funext x
    simp only [energy, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  rw [this, gibbs_add_const]

/-- Gibbs' inequality: `0 ≤ kl p (gibbs E)` for a probability vector `p`. -/
theorem kl_nonneg_gibbs [Nonempty X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (E : X → ℝ) : 0 ≤ kl p (gibbs E) := by
  have key : ∀ x, p x - gibbs E x ≤ p x * (Real.log (p x) - Real.log (gibbs E x)) := by
    intro x
    have hq := gibbs_pos E x
    rcases (hp x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp; exact hq.le
    · have hl := Real.log_le_sub_one_of_pos (div_pos hq hpos)
      rw [Real.log_div hq.ne' hpos.ne'] at hl
      have : p x * (Real.log (gibbs E x) - Real.log (p x)) ≤ p x * (gibbs E x / p x - 1) :=
        mul_le_mul_of_nonneg_left hl hpos.le
      have e : p x * (gibbs E x / p x - 1) = gibbs E x - p x := by
        field_simp
      rw [e, mul_sub] at this
      rw [mul_sub]
      linarith
  have hsum : ∑ x, (p x - gibbs E x) = 0 := by
    rw [Finset.sum_sub_distrib, hp1, sum_gibbs, sub_self]
  unfold kl
  rw [← hsum]
  exact Finset.sum_le_sum fun x _ => key x

/-- Bias transfer: `|E_p f - E_q f| ≤ B * ∑ |p - q|` when `|f| ≤ B`. -/
theorem abs_expect_sub_le (p q f : X → ℝ) (B : ℝ) (hf : ∀ x, |f x| ≤ B) :
    |expect p f - expect q f| ≤ B * ∑ x, |p x - q x| := by
  unfold expect
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)

/-- Expectation of a shifted linear energy. -/
theorem expect_energy (φ : ι → X → ℝ) (h0 : X → ℝ) (θ : ι → ℝ) (p : X → ℝ) :
    expect p (energy φ h0 θ) = expect p h0 + ∑ j, θ j * expect p (φ j) := by
  unfold expect energy
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- `kl p (gibbs E) = ∑ p log p + E_p E + log Z` for a probability vector `p`. -/
theorem kl_gibbs [Nonempty X] (p : X → ℝ) (hp1 : ∑ x, p x = 1) (E : X → ℝ) :
    kl p (gibbs E) = (∑ x, p x * Real.log (p x)) + expect p E + Real.log (partition E) := by
  unfold kl expect
  simp only [log_gibbs]
  have : ∀ x, p x * (Real.log (p x) - (-E x - Real.log (partition E))) =
      p x * Real.log (p x) + p x * E x + p x * Real.log (partition E) := fun x => by ring
  simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, hp1, one_mul]

/-- Negative entropy of a Gibbs law: `∑ g log g = -E_g E - log Z`. -/
theorem negEntropy_gibbs [Nonempty X] (E : X → ℝ) :
    ∑ x, gibbs E x * Real.log (gibbs E x) =
      -expect (gibbs E) E - Real.log (partition E) := by
  unfold expect
  simp only [log_gibbs, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, sum_gibbs, one_mul]

/-- Moment-matched linear part: `∑ θ_j E_p φ_j = ∑ θ_j E_q φ_j`. -/
theorem linear_moments_eq (φ : ι → X → ℝ) (p q : X → ℝ) (h : MomentsMatch φ p q)
    (θ : ι → ℝ) : ∑ j, θ j * expect p (φ j) = ∑ j, θ j * expect q (φ j) :=
  Finset.sum_congr rfl fun j _ => by rw [h j]

/-- Pythagorean identity in the shifted family: if `σ̂ = gibbs (energy φ h0 θh)` matches the
feature moments of the probability vector `p`, then for every `θ`,
`kl p σ_θ = kl p σ̂ + kl σ̂ σ_θ`. -/
theorem kl_pythagoras [Nonempty X] (φ : ι → X → ℝ) (h0 : X → ℝ) (p : X → ℝ)
    (hp1 : ∑ x, p x = 1) (θh θ : ι → ℝ)
    (hm : MomentsMatch φ p (gibbs (energy φ h0 θh))) :
    kl p (gibbs (energy φ h0 θ)) =
      kl p (gibbs (energy φ h0 θh)) +
        kl (gibbs (energy φ h0 θh)) (gibbs (energy φ h0 θ)) := by
  set s := gibbs (energy φ h0 θh)
  rw [kl_gibbs p hp1, kl_gibbs p hp1, kl_gibbs s (sum_gibbs _), negEntropy_gibbs,
    expect_energy, expect_energy, expect_energy, expect_energy,
    linear_moments_eq φ p s hm θ, linear_moments_eq φ p s hm θh]
  ring

/-- Exact excess, first form. If `ρ = gibbs (energy φ 0 θo)` matches the feature moments of the
probability vector `p`, then for every shifted model `σ = gibbs (energy φ h0 θh)`,
`kl p σ - kl p ρ = kl ρ σ + (E_p h0 - E_ρ h0)`. -/
theorem excess_eq_kl_add [Nonempty X] (φ : ι → X → ℝ) (h0 : X → ℝ) (p : X → ℝ)
    (hp1 : ∑ x, p x = 1) (θo θh : ι → ℝ)
    (hρ : MomentsMatch φ p (gibbs (energy φ (fun _ => 0) θo))) :
    kl p (gibbs (energy φ h0 θh)) - kl p (gibbs (energy φ (fun _ => 0) θo)) =
      kl (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh)) +
        (expect p h0 - expect (gibbs (energy φ (fun _ => 0) θo)) h0) := by
  set r := gibbs (energy φ (fun _ => 0) θo)
  have hz : ∀ q : X → ℝ, expect q (fun _ => (0 : ℝ)) = 0 := fun q => by simp [expect]
  rw [kl_gibbs p hp1, kl_gibbs p hp1, kl_gibbs r (sum_gibbs _), negEntropy_gibbs,
    expect_energy, expect_energy, expect_energy, expect_energy, hz, hz,
    linear_moments_eq φ p r hρ θo, linear_moments_eq φ p r hρ θh]
  ring

/-- Exact excess, second form. If the shifted model `σ = gibbs (energy φ h0 θh)` matches the
feature moments of the probability vector `p`, then for every unshifted model
`ρ = gibbs (energy φ 0 θo)`, `kl p σ - kl p ρ = (E_p h0 - E_σ h0) - kl σ ρ`. -/
theorem excess_eq_sub_kl [Nonempty X] (φ : ι → X → ℝ) (h0 : X → ℝ) (p : X → ℝ)
    (hp1 : ∑ x, p x = 1) (θo θh : ι → ℝ)
    (hσ : MomentsMatch φ p (gibbs (energy φ h0 θh))) :
    kl p (gibbs (energy φ h0 θh)) - kl p (gibbs (energy φ (fun _ => 0) θo)) =
      (expect p h0 - expect (gibbs (energy φ h0 θh)) h0) -
        kl (gibbs (energy φ h0 θh)) (gibbs (energy φ (fun _ => 0) θo)) := by
  have hz : ∀ q : X → ℝ, expect q (fun _ => (0 : ℝ)) = 0 := fun q => by simp [expect]
  rw [kl_gibbs p hp1, kl_gibbs p hp1, kl_gibbs _ (sum_gibbs (energy φ h0 θh)), negEntropy_gibbs,
    expect_energy, expect_energy, expect_energy, expect_energy,
    linear_moments_eq φ p _ hσ θo, linear_moments_eq φ p _ hσ θh]
  simp only [hz]
  ring

/-- Symmetrized identity: if `ρ = gibbs (energy φ 0 θo)` and `σ = gibbs (energy φ h0 θh)` have the
same feature moments, then `kl ρ σ + kl σ ρ = E_ρ h0 - E_σ h0`. -/
theorem kl_add_kl_eq [Nonempty X] (φ : ι → X → ℝ) (h0 : X → ℝ) (θo θh : ι → ℝ)
    (hm : MomentsMatch φ (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh))) :
    kl (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh)) +
        kl (gibbs (energy φ h0 θh)) (gibbs (energy φ (fun _ => 0) θo)) =
      expect (gibbs (energy φ (fun _ => 0) θo)) h0 - expect (gibbs (energy φ h0 θh)) h0 := by
  set r := gibbs (energy φ (fun _ => 0) θo)
  set s := gibbs (energy φ h0 θh)
  have hz : ∀ q : X → ℝ, expect q (fun _ => (0 : ℝ)) = 0 := fun q => by simp [expect]
  rw [kl_gibbs r (sum_gibbs _), kl_gibbs s (sum_gibbs _), negEntropy_gibbs, negEntropy_gibbs,
    expect_energy, expect_energy, expect_energy, expect_energy, hz, hz,
    linear_moments_eq φ r s hm θo, linear_moments_eq φ r s hm θh]
  ring

/-- Realisable target. If the target is `ρ = gibbs (energy φ 0 θo)` itself, the shifted model
`σ = gibbs (energy φ h0 θh)` matches its feature moments and `|h0| ≤ B`, then the excess
`kl ρ σ` (the optimum `kl ρ ρ` is zero) satisfies `0 ≤ kl ρ σ ≤ E_ρ h0 - E_σ h0 ≤ 2 B`. -/
theorem excess_le_two_mul_of_realizable [Nonempty X] (φ : ι → X → ℝ) (h0 : X → ℝ)
    (θo θh : ι → ℝ) (B : ℝ) (hB : ∀ x, |h0 x| ≤ B)
    (hm : MomentsMatch φ (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh))) :
    0 ≤ kl (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh)) ∧
      kl (gibbs (energy φ (fun _ => 0) θo)) (gibbs (energy φ h0 θh)) ≤
        expect (gibbs (energy φ (fun _ => 0) θo)) h0 - expect (gibbs (energy φ h0 θh)) h0 ∧
      expect (gibbs (energy φ (fun _ => 0) θo)) h0 - expect (gibbs (energy φ h0 θh)) h0 ≤
        2 * B := by
  set r := gibbs (energy φ (fun _ => 0) θo)
  set s := gibbs (energy φ h0 θh)
  have h1 : 0 ≤ kl r s :=
    kl_nonneg_gibbs r (fun x => (gibbs_pos _ x).le) (sum_gibbs _) _
  have h2 : 0 ≤ kl s r :=
    kl_nonneg_gibbs s (fun x => (gibbs_pos _ x).le) (sum_gibbs _) _
  have hsym := kl_add_kl_eq φ h0 θo θh hm
  refine ⟨h1, by linarith, ?_⟩
  have hb : ∀ q : X → ℝ, (∀ x, 0 ≤ q x) → ∑ x, q x = 1 → |expect q h0| ≤ B := by
    intro q hq hq1
    unfold expect
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ x, |q x * h0 x| ≤ ∑ x, q x * B := Finset.sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg (hq x)]
          exact mul_le_mul_of_nonneg_left (hB x) (hq x)
      _ = B := by rw [← Finset.sum_mul, hq1, one_mul]
  have hr := hb r (fun x => (gibbs_pos _ x).le) (sum_gibbs _)
  have hs := hb s (fun x => (gibbs_pos _ x).le) (sum_gibbs _)
  have := abs_le.mp hr
  have := abs_le.mp hs
  linarith

end QuantumMachineLearning.QuantumBoltzmannTraining
