module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace ShortPath

/-- A normalized nonnegative mass function on a finite outcome space. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

/-- Expectation under a finite probability law. -/
def mean {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (f : Ω → ℝ) : ℝ :=
  ∑ x, p.weight x * f x

/-- The real-valued indicator used in finite averaging. -/
noncomputable def indicator (event : Prop) : ℝ := by
  classical
  exact if event then 1 else 0

/-- The probability of a finite event. -/
noncomputable def chance {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (event : Ω → Prop) : ℝ :=
  mean p fun x => indicator (event x)

/-- Pointwise order passes to finite expectations. -/
theorem mean_mono {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) {f g : Ω → ℝ}
    (h : ∀ x, f x ≤ g x) : mean p f ≤ mean p g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

/-- Constant random variables have their constant value as expectation. -/
theorem mean_const {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (c : ℝ) :
    mean p (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

/-- A finite sum of random variables can be averaged term by term. -/
theorem mean_sum {Ω ι : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) :
    mean p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, mean p (f i) := by
  simp only [mean, Finset.mul_sum]
  exact Finset.sum_comm

/-- The mass of an event decreases with event inclusion. -/
theorem chance_mono {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) {P Q : Ω → Prop}
    (h : ∀ x, P x → Q x) : chance p P ≤ chance p Q := by
  classical
  apply mean_mono
  intro x
  by_cases hP : P x
  · simp [indicator, hP, h x hP]
  · by_cases hQ : Q x <;> simp [indicator, hP, hQ]

/-- The elementary two-event union bound for a common finite law. -/
theorem chance_or {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (P Q : Ω → Prop) :
    chance p (fun x => P x ∨ Q x) ≤ chance p P + chance p Q := by
  classical
  simp only [chance, mean, ← Finset.sum_add_distrib, ← mul_add]
  apply Finset.sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (p.nonneg x)
  by_cases hP : P x <;> by_cases hQ : Q x <;> simp [indicator, hP, hQ]

/-- Finite Markov inequality with a non-strict event at a positive threshold. -/
theorem chance_markov {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    chance p (fun x => t ≤ f x) ≤ mean p f / t := by
  classical
  apply (le_div_iff₀ ht).2
  rw [chance, mean, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg x)
  by_cases hx : t ≤ f x
  · simp [indicator, hx]
  · simpa [indicator, hx] using hf x

/-- Finite Chebyshev inequality around any deterministic center. -/
theorem chance_chebyshev {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω)
    (f : Ω → ℝ) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    chance p (fun x => t ≤ |f x - μ|) ≤ mean p (fun x => (f x - μ) ^ 2) / t ^ 2 := by
  refine (chance_mono p ?_).trans (chance_markov p _ (fun _ => sq_nonneg _) (by positivity))
  intro x hx
  have h := pow_le_pow_left₀ ht.le hx 2
  rwa [sq_abs] at h

/-- The uniform law on a nonempty finite set. -/
noncomputable def uniform (X : Type*) [Fintype X] [Nonempty X] : FiniteLaw X where
  weight := fun _ => (Fintype.card X : ℝ)⁻¹
  nonneg := fun _ => by positivity
  total := by
    have h : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt h]

/-- Swapping the order of two finite independent averages. -/
theorem mean_swap {Ω X : Type*} [Fintype Ω] [Fintype X] (p : FiniteLaw Ω)
    (q : FiniteLaw X) (f : Ω → X → ℝ) :
    mean p (fun x => mean q (f x)) = mean q (fun y => mean p (fun x => f x y)) := by
  simp only [mean, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

end ShortPath
