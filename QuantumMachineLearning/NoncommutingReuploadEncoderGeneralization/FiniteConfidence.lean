module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.FiniteRisk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# One-sided confidence bound for a loss chosen on the training record

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SketchArith.SketchBuild
open scoped BigOperators Classical

variable {X Θ : Type} [Fintype X] [DecidableEq X] [Nonempty Θ]

omit [DecidableEq X] in
/-- One observation changes the loss average by at most the reciprocal sample size,
including when the supremum over all parameter choices is not attained. -/
public theorem gap_change {n : ℕ} (p : FinDist X) (f : Θ → X → ℝ)
    (hf : ∀ θ x, f θ x ∈ Set.Icc 0 1) (i : Fin n) (s t : Fin n → X)
    (hs : ∀ j, j ≠ i → s j = t j) :
    |signTop (fun θ => p.expect (f θ) - FinDist.avg (f θ) s) -
      signTop (fun θ => p.expect (f θ) - FinDist.avg (f θ) t)| ≤ 1/(n:ℝ) := by
  have bound (w : Fin n → X) :
      BddAbove (Set.range fun θ => p.expect (f θ) - FinDist.avg (f θ) w) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨θ,rfl⟩
    have hpop : p.expect (f θ) ≤ 1 := by
      calc
        _ ≤ ∑ x, p.prob x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf θ x).2 (p.nonneg _)
        _ = _ := by simp [p.sum_one]
    have hav : 0 ≤ FinDist.avg (f θ) w := div_nonneg
      (Finset.sum_nonneg fun j _ => (hf θ (w j)).1) (Nat.cast_nonneg _)
    linarith
  have side (s t : Fin n → X) (h : ∀ j, j ≠ i → s j = t j) :
      signTop (fun θ => p.expect (f θ) - FinDist.avg (f θ) s) ≤
      signTop (fun θ => p.expect (f θ) - FinDist.avg (f θ) t) + 1/(n:ℝ) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨θ,rfl⟩
    have htop : p.expect (f θ) - FinDist.avg (f θ) t ≤
        signTop (fun a => p.expect (f a) - FinDist.avg (f a) t) := le_csSup (bound t) ⟨θ,rfl⟩
    have hcoord := finite_avg_coordinate_difference n (f θ) t s i (fun j hj => (h j hj).symm)
    have hobs : f θ (t i)-f θ (s i) ≤ 1 := by linarith [(hf θ (t i)).2, (hf θ (s i)).1]
    have hu := div_le_div_of_nonneg_right hobs (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
    dsimp only
    linarith
  have hst := side s t hs
  have hts := side t s fun j hj => (hs j hj).symm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Population risk minus training risk simultaneously for every member of a
bounded measurable loss class on a finite population, with the actual
Rademacher complexity averaged over an iid record from precisely that law. -/
public theorem finite_uniform_risk_tail {n : ℕ} (hn : 0 < n) (p : FinDist X)
    (f : Θ → X → ℝ) (hf : ∀ θ x, f θ x ∈ Set.Icc 0 1) (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ θ,
      2 * sampleMean p (fun t : Fin n → X => empiricalSignedComplexity (Set.range f) t) + u <
        p.expect (f θ) - FinDist.avg (f θ) s) ≤ Real.exp (-2 * (n:ℝ) * u^2) := by
  let g := fun s : Fin n → X => signTop (fun θ => p.expect (f θ) - FinDist.avg (f θ) s)
  let c := fun _ : Fin n => 1/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hden : (∑ i, c i ^ 2) = 1/(n:ℝ) := by
    simp [c, nsmul_eq_mul]
    field_simp
  have hpos : 0 < ∑ i, c i ^ 2 := hden ▸ by positivity
  have ht := (finite_product_bounded_differences_tail X n (fun _ => p) g c u
    (fun _ => by dsimp [c]; positivity) hpos hu (gap_change p f hf)).1
  let μ := sampleMean p g
  change p.probEvent (fun s : Fin n → X => μ+u ≤ g s) ≤ _ at ht
  rw [hden, show -2 * u^2 / (1/(n:ℝ)) = -2*(n:ℝ)*u^2 by field_simp] at ht
  apply le_trans _ ht
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨θ,hθ⟩ := (Finset.mem_filter.mp hs).2
    have hb : BddAbove (Set.range fun θ => p.expect (f θ) - FinDist.avg (f θ) s) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨a,rfl⟩
      have h1 : p.expect (f a) ≤ 1 := by
        calc
          _ ≤ ∑ x, p.prob x*1 := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hf a x).2 (p.nonneg _)
          _ = _ := by simp [p.sum_one]
      have h2 : 0 ≤ FinDist.avg (f a) s := div_nonneg
        (Finset.sum_nonneg fun j _ => (hf a (s j)).1) hn'.le
      linarith
    have hu' : p.expect (f θ) - FinDist.avg (f θ) s ≤ g s := le_csSup hb ⟨θ,rfl⟩
    have hm := mean_gap_le_twice_complexity hn p f hf
    change μ ≤ _ at hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
