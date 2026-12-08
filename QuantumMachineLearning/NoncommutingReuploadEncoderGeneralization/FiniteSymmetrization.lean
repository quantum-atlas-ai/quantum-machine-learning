module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ScalarContraction
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# From an independent finite population to the signed supremum

The two training records can be swapped independently at each sample index.
Their joint mass is invariant under all such coordinate exchanges, even for
non-uniform input probabilities.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Classical

variable {X Θ : Type} [Fintype X] [Nonempty Θ]

/-- Exact expectation over a pair of independent records. -/
@[expose] public noncomputable def pairMean {n : ℕ} (p : FinDist X)
    (f : ((Fin n → X) × (Fin n → X)) → ℝ) : ℝ :=
  ∑ q, (p.probOf q.1 * p.probOf q.2) * f q

/-- Swap the two observations at precisely those indices bearing a negative sign. -/
@[expose] public def swapPair {n : ℕ} (σ : Fin n → Bool) :
    ((Fin n → X) × (Fin n → X)) ≃ ((Fin n → X) × (Fin n → X)) where
  toFun q := (fun i => if σ i then q.1 i else q.2 i, fun i => if σ i then q.2 i else q.1 i)
  invFun q := (fun i => if σ i then q.1 i else q.2 i, fun i => if σ i then q.2 i else q.1 i)
  left_inv q := by ext i <;> cases h : σ i <;> simp [h]
  right_inv q := by ext i <;> cases h : σ i <;> simp [h]

/-- Invariance of the joint record law under every coordinatewise sign swap. -/
public theorem pairMean_swap {n : ℕ} (p : FinDist X) (σ : Fin n → Bool)
    (f : ((Fin n → X) × (Fin n → X)) → ℝ) :
    pairMean p (fun q => f (swapPair σ q)) = pairMean p f := by
  let e := swapPair (X := X) σ
  have hm (q : (Fin n → X) × (Fin n → X)) :
      p.probOf (e q).1 * p.probOf (e q).2 = p.probOf q.1 * p.probOf q.2 := by
    unfold FinDist.probOf
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases h : σ i <;> simp [e, swapPair, h, mul_comm]
  unfold pairMean
  have h := e.sum_comp (fun q => (p.probOf q.1 * p.probOf q.2) * f q)
  simpa only [hm] using h

omit [Nonempty Θ] in
/-- A sign swap changes the unsigned ghost gap into the indicated signed
difference for each model; no supremum is moved inside a sample average. -/
public theorem signed_ghost_identity {n : ℕ} (p : FinDist X) (σ : Fin n → Bool)
    (f : Θ → X → ℝ) :
    pairMean p (fun q => signTop (fun θ => ∑ i, fairSign (σ i) * (f θ (q.2 i) - f θ (q.1 i)))) =
    pairMean (n := n) p (fun q => signTop (fun θ => ∑ i, (f θ (q.2 i) - f θ (q.1 i)))) := by
  rw [← pairMean_swap p σ (fun q => signTop (fun θ => ∑ i, (f θ (q.2 i) - f θ (q.1 i))))]
  congr 1
  funext q
  congr 1
  funext θ
  apply Finset.sum_congr rfl
  intro i _
  cases h : σ i <;> simp [swapPair, fairSign, h]

/-- An independent ghost record bounds the expected population-minus-empirical
supremum for any nonempty bounded loss class. -/
public theorem ghostGap_upper {n : ℕ} (hn : 0 < n) (p : FinDist X) (f : Θ → X → ℝ)
    (hf : ∀ θ x, f θ x ∈ Set.Icc 0 1) :
    (∑ s : Fin n → X, p.probOf s *
      signTop (fun θ => p.expect (f θ) - FinDist.avg (f θ) s)) ≤
    pairMean (n := n) p (fun q => signTop (fun θ => FinDist.avg (f θ) q.2 - FinDist.avg (f θ) q.1)) := by
  classical
  have prob (s : Fin n → X) : 0 ≤ p.probOf s :=
    Finset.prod_nonneg fun i _ => p.nonneg (s i)
  have range (θ : Θ) (s : Fin n → X) : FinDist.avg (f θ) s ∈ Set.Icc 0 1 := by
    unfold FinDist.avg
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun i _ => (hf θ (s i)).1) (Nat.cast_nonneg _)
    · apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mpr
      simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
        (fun i _ => (hf θ (s i)).2))
  unfold pairMean
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro s _
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (prob s)
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨θ,rfl⟩
  change p.expect (f θ) - FinDist.avg (f θ) s ≤ _
  rw [← p.expect_avg (f θ) hn]
  have hc : (∑ t : Fin n → X, p.probOf t * FinDist.avg (f θ) s) =
      FinDist.avg (f θ) s := by rw [← Finset.sum_mul, p.sum_probOf, one_mul]
  conv_lhs => rhs; rw [← hc]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (prob t)
  apply le_csSup (s := Set.range (fun a => FinDist.avg (f a) t - FinDist.avg (f a) s)) _ ⟨θ,rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨u,rfl⟩
  linarith [(range u t).2, (range u s).1]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
