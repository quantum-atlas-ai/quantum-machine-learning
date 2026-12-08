module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FiniteSignFusion
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent signed-count moments

The exact second and fourth moments are computed under the law of independent
sample records, with no approximation to the occupancy distribution.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity
namespace IndependentCount

variable {X : Type} [Fintype X]

/-- Expectation on the actual independent record law. -/
@[expose] public def recordMean {n : ℕ} (p : FinDist X) (f : (Fin n → X) → ℝ) : ℝ :=
  ∑ s, p.probOf s * f s

/-- The sum of the per-record contributions of one addressed coordinate. -/
@[expose] public def recordSum {n : ℕ} (f : X → ℝ) (s : Fin n → X) : ℝ :=
  ∑ i, f (s i)

private theorem recordMean_add {n : ℕ} (p : FinDist X) (u v : (Fin n → X) → ℝ) :
    recordMean p (fun s => u s + v s) = recordMean p u + recordMean p v := by
  simp only [recordMean, mul_add, Finset.sum_add_distrib]

private theorem recordMean_smul {n : ℕ} (p : FinDist X) (u : (Fin n → X) → ℝ) (a : ℝ) :
    recordMean p (fun s => a * u s) = a * recordMean p u := by
  unfold recordMean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

private theorem recordMean_one (n : ℕ) (p : FinDist X) :
    recordMean (n := n) p (fun _ => 1) = 1 := by
  simpa only [recordMean, mul_one] using p.sum_probOf n

/-- Independence of the initial contribution and the tail under the actual product law. -/
private theorem recordMean_head_tail {n : ℕ} (p : FinDist X) (f : X → ℝ)
    (g : (Fin n → X) → ℝ) :
    recordMean p (fun s : Fin (n + 1) → X => f (s 0) * g (Fin.tail s)) =
      p.expect f * recordMean p g := by
  calc
    _ = ∑ z : X × (Fin n → X), (p.prob z.1 * f z.1) * (p.probOf z.2 * g z.2) := by
      unfold recordMean
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => X)).symm
      intro s
      change p.probOf s * (f (s 0) * g (Fin.tail s)) =
        (p.prob (s 0) * f (s 0)) * (p.probOf (Fin.tail s) * g (Fin.tail s))
      rw [show p.probOf s = p.prob (s 0) * p.probOf (Fin.tail s) from Fin.prod_univ_succ _]
      ring
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, FinDist.expect, recordMean, Finset.sum_mul]

private theorem recordMean_tail {n : ℕ} (p : FinDist X) (g : (Fin n → X) → ℝ) :
    recordMean p (fun s : Fin (n + 1) → X => g (Fin.tail s)) = recordMean p g := by
  simpa only [one_mul, FinDist.expect, mul_one, p.sum_one] using
    recordMean_head_tail p (fun _ => 1) g

private theorem recordMean_head {n : ℕ} (p : FinDist X) (f : X → ℝ) :
    recordMean p (fun s : Fin (n + 1) → X => f (s 0)) = p.expect f := by
  simpa only [mul_one, recordMean_one] using
    recordMean_head_tail p f (fun _ : Fin n → X => 1)

omit [Fintype X] in
private theorem recordSum_succ {n : ℕ} (f : X → ℝ) (s : Fin (n + 1) → X) :
    recordSum f s = f (s 0) + recordSum f (Fin.tail s) :=
  Fin.sum_univ_succ fun i => f (s i)

/-- Summing centered contributions preserves a zero first moment. -/
public theorem recordSum_mean_zero (p : FinDist X) (f : X → ℝ) (h : p.expect f = 0) (n : ℕ) :
    recordMean (n := n) p (recordSum f) = 0 := by
  induction n with
  | zero => simp [recordMean, recordSum]
  | succ n ih =>
    change recordMean p (fun s : Fin (n + 1) → X => recordSum f s) = 0
    simp_rw [recordSum_succ]
    rw [recordMean_add, recordMean_head p f, recordMean_tail p (recordSum f), h, ih, add_zero]

/-- The second moment of a centered independent sum is the sum of its second moments. -/
public theorem recordSum_sq (p : FinDist X) (f : X → ℝ) (h : p.expect f = 0) (n : ℕ) :
    recordMean (n := n) p (fun s => recordSum f s ^ 2) =
      (n : ℝ) * p.expect (fun x => f x ^ 2) := by
  induction n with
  | zero => simp [recordMean, recordSum]
  | succ n ih =>
    simp_rw [recordSum_succ, show ∀ a b : ℝ, (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 by
      intro a b; ring]
    rw [recordMean_add, recordMean_add, recordMean_smul,
      recordMean_head (n := n) p (fun x => f x ^ 2), recordMean_head_tail p f (recordSum f),
      recordMean_tail p (fun s => recordSum f s ^ 2), h, ih]
    push_cast
    ring

/-- In the fourth moment of the independent centered sum, only single-coordinate and paired
terms survive. -/
public theorem recordSum_fourth (p : FinDist X) (f : X → ℝ) (h : p.expect f = 0) (n : ℕ) :
    recordMean (n := n) p (fun s => recordSum f s ^ 4) =
      (n : ℝ) * p.expect (fun x => f x ^ 4) +
        3 * (n : ℝ) * ((n : ℝ) - 1) * (p.expect (fun x => f x ^ 2)) ^ 2 := by
  induction n with
  | zero => simp [recordMean, recordSum]
  | succ n ih =>
    simp_rw [recordSum_succ, show ∀ a b : ℝ, (a + b) ^ 4 =
      a ^ 4 + 4 * (a ^ 3 * b) + 6 * (a ^ 2 * b ^ 2) + 4 * (a * b ^ 3) + b ^ 4 by
        intro a b; ring]
    rw [recordMean_add, recordMean_add, recordMean_add, recordMean_add,
      recordMean_smul, recordMean_smul, recordMean_smul,
      recordMean_head (n := n) p (fun x => f x ^ 4),
      recordMean_head_tail p (fun x => f x ^ 3) (recordSum f),
      recordMean_head_tail p (fun x => f x ^ 2) (fun s : Fin n → X => recordSum f s ^ 2),
      recordMean_head_tail p f (fun s : Fin n → X => recordSum f s ^ 3),
      recordMean_tail p (fun s : Fin n → X => recordSum f s ^ 4),
      recordSum_mean_zero p f h n, recordSum_sq p f h n, h, ih]
    push_cast
    ring

/-- When the coordinate is visited with mass `q` and contributes an independent fair sign,
its fourth moment is bounded by the occupancy mean plus three times its square. -/
public theorem recordSum_fourth_le (p : FinDist X) (f : X → ℝ) (q : ℝ)
    (h : p.expect f = 0) (hsq : p.expect (fun x => f x ^ 2) = q)
    (hfour : p.expect (fun x => f x ^ 4) = q) (n : ℕ) :
    recordMean (n := n) p (fun s => recordSum f s ^ 4) ≤ (n : ℝ) * q + 3 * ((n : ℝ) * q) ^ 2 := by
  rw [recordSum_fourth p f h n, hsq, hfour]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith [mul_nonneg hn (sq_nonneg q)]

/-- Attach an independent fair label to every input sampled from the population. -/
@[expose] public noncomputable def fairLabelLaw (p : FinDist X) : FinDist (X × Bool) where
  prob z := p.prob z.1 / 2
  nonneg z := div_nonneg (p.nonneg z.1) (by norm_num)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [← p.sum_one]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- The probability that the given parameter address is used by an input. -/
@[expose] public def addressMass {A : Type*} [DecidableEq A] (p : FinDist X)
    (address : X → A) (a : A) : ℝ :=
  ∑ x, if address x = a then p.prob x else 0

/-- A single labelled observation's contribution to the addressed signed count. -/
@[expose] public def addressScore {A : Type*} [DecidableEq A] (address : X → A)
    (orient : X → Bool) (a : A) (z : X × Bool) : ℝ :=
  if address z.1 = a then signValue z.2 * signValue (orient z.1) else 0

/-- Under a fair independent label, the address contribution is centered. -/
private theorem addressScore_mean {A : Type*} [DecidableEq A] (p : FinDist X)
    (address : X → A) (orient : X → Bool) (a : A) :
    (fairLabelLaw p).expect (addressScore address orient a) = 0 := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro x _
  rw [Fintype.sum_bool]
  by_cases hx : address x = a
  · cases ho : orient x <;> simp [fairLabelLaw, addressScore, hx, signValue, ho]
  · simp [addressScore, hx]

/-- Any strictly positive even power of the address contribution detects a visit to the address. -/
private theorem addressScore_even_moment {A : Type*} [DecidableEq A] (p : FinDist X)
    (address : X → A) (orient : X → Bool) (a : A) (k : ℕ) (hk : 0 < k) :
    (fairLabelLaw p).expect (fun z => addressScore address orient a z ^ (2 * k)) =
      addressMass p address a := by
  unfold FinDist.expect addressMass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_bool]
  have hk' : k ≠ 0 := Nat.ne_of_gt hk
  cases h : orient x <;> by_cases hx : address x = a <;>
    simp [fairLabelLaw, addressScore, hx, h, signValue, hk', pow_mul]

/-- The exact second and fourth moment bounds for the count used by the empirical optimizer,
under arbitrary fixed input orientations and coordinate sharing. -/
public theorem signedCount_second_and_fourth {A : Type*} [DecidableEq A] (p : FinDist X)
    (address : X → A) (orient : X → Bool) (a : A) (n : ℕ) :
    let μ := (n : ℝ) * addressMass p address a
    let count (s : Fin n → X × Bool) :=
      signedCount address orient (fun i => (s i).1) (fun i => (s i).2) a
    recordMean (fairLabelLaw p) (fun s => count s ^ 2) = μ ∧
      recordMean (fairLabelLaw p) (fun s => count s ^ 4) ≤ μ + 3 * μ ^ 2 := by
  let f := addressScore address orient a
  have h := addressScore_mean p address orient a
  have hsq : (fairLabelLaw p).expect (fun z => f z ^ 2) = addressMass p address a := by
    simpa only [Nat.mul_one] using addressScore_even_moment p address orient a 1 (by decide)
  have hfour : (fairLabelLaw p).expect (fun z => f z ^ 4) = addressMass p address a :=
    addressScore_even_moment p address orient a 2 (by decide)
  change (recordMean (fairLabelLaw p) (fun s => recordSum f s ^ 2) =
      (n : ℝ) * addressMass p address a) ∧
    (recordMean (fairLabelLaw p) (fun s => recordSum f s ^ 4) ≤
      (n : ℝ) * addressMass p address a + 3 * ((n : ℝ) * addressMass p address a) ^ 2)
  exact ⟨by rw [recordSum_sq _ f h n, hsq],
    recordSum_fourth_le _ f (addressMass p address a) h hsq hfour n⟩

end IndependentCount
end QuantumMachineLearning.HybridExpertFusionSampleComplexity
