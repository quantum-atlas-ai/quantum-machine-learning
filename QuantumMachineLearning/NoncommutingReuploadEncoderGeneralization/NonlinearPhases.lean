module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.AbsoluteContraction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import QuantumMachineLearning.HybridNeuralEncoderGeneralization.SignedWalkLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# A trainable degree-k phase from any bounded scalar encoder class

A phase may select a different signed row at each occurrence, or tie rows
between occurrences. The absolute signed supremum of the resulting sine
and cosine features is estimated on the very same sample.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

variable {H Θ : Type*} [Nonempty H] [Nonempty Θ]

/-- All possible signed degree-k phases; signed repetitions include repeated
use of one encoder at multiple occurrences. -/
@[expose] public noncomputable def degreePhase {n k : ℕ} (val : Fin n → H → ℝ)
    (i : Fin n) (w : Fin k → Bool × H) : ℝ :=
  ∑ j, fairSign (w j).1 * val i (w j).2

omit [Nonempty H] in
/-- The phase amplitude is bounded on the record for every choice of rows. -/
public theorem degreePhase_abs {n k : ℕ} (val : Fin n → H → ℝ) {M : ℝ}
    (hv : ∀ i h, |val i h| ≤ M) (i : Fin n) (w : Fin k → Bool × H) :
    |degreePhase val i w| ≤ (k : ℝ)*M := by
  unfold degreePhase
  calc
    _ ≤ ∑ j, |fairSign (w j).1 * val i (w j).2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, M := Finset.sum_le_sum fun j _ => by
      have hs : |fairSign (w j).1| = 1 := by cases h : (w j).1 <;> norm_num [fairSign]
      simpa [abs_mul, hs] using hv i (w j).2
    _ = _ := by simp [nsmul_eq_mul]

/-- Degree charges add across trainable rows without counting the number of
available parameters. Both sides use an absolute signed supremum. -/
public theorem degreePhase_width {n k : ℕ} (val : Fin n → H → ℝ) {M : ℝ}
    (hv : ∀ i h, |val i h| ≤ M) :
    absoluteWidth (degreePhase (k := k) val) ≤ (k:ℝ)*absoluteWidth val := by
  unfold absoluteWidth
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro σ _
  let S := fun h => ∑ i, fairSign (σ i)*val i h
  have bounded : BddAbove (Set.range fun h => |S h|) := by
    refine ⟨∑ _ : Fin n, M, ?_⟩
    rintro _ ⟨h,rfl⟩
    apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    cases s : σ i <;> simpa [s,fairSign] using hv i h
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w,rfl⟩
  have he : (∑ i, fairSign (σ i)*degreePhase val i w) = ∑ j, fairSign (w j).1 * S (w j).2 := by
    simp only [degreePhase,S,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  change |∑ i, fairSign (σ i)*degreePhase val i w| ≤ _
  rw [he]
  calc
    _ ≤ ∑ j, |fairSign (w j).1 * S (w j).2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin k, signTop (fun h => |S h|) := by
      apply Finset.sum_le_sum
      intro j _
      have h : |S (w j).2| ≤ signTop (fun a => |S a|) := le_csSup bounded ⟨(w j).2,rfl⟩
      cases e : (w j).1 <;> simpa [fairSign,e] using h
    _ = _ := by simp [nsmul_eq_mul,S]

/-- Subtracting a constant from cosine isolates the deterministic sign sum.
The cost of restoring that term is at most the root of the sample size. -/
public theorem cosine_centering {n : ℕ} (v : Fin n → Θ → ℝ) :
    absoluteWidth (fun i θ => Real.cos (v i θ)) ≤
      Real.sqrt n + absoluteWidth (fun i θ => Real.cos (v i θ)-1) := by
  let S := fun (σ : Fin n → Bool) => ∑ i, fairSign (σ i)
  have hb (σ : Fin n → Bool) :
      BddAbove (Set.range fun θ => |∑ i, fairSign (σ i)*(Real.cos (v i θ)-1)|) := by
    refine ⟨∑ _ : Fin n, (2:ℝ),?_⟩
    rintro _ ⟨θ,rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hc := abs_le.mp (Real.abs_cos_le_one (v i θ))
    have hs : |fairSign (σ i)| = 1 := by cases h : σ i <;> norm_num [fairSign]
    rw [abs_mul,hs,one_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have point (σ : Fin n → Bool) :
      signTop (fun θ => |∑ i, fairSign (σ i)*Real.cos (v i θ)|) ≤ |S σ| +
        signTop (fun θ => |∑ i, fairSign (σ i)*(Real.cos (v i θ)-1)|) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨θ,rfl⟩
    have idn : (∑ i, fairSign (σ i)*Real.cos (v i θ)) = S σ +
        ∑ i, fairSign (σ i)*(Real.cos (v i θ)-1) := by
      simp only [S,mul_sub,mul_one,Finset.sum_sub_distrib]; ring
    change |∑ i, fairSign (σ i)*Real.cos (v i θ)| ≤ _
    rw [idn]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (le_csSup (hb σ) ⟨θ,rfl⟩))
  have hmean : (𝔼 σ, |S σ|) ≤ Real.sqrt n := by
    have hh := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : Fin n → Bool => |signedCount σ|) (fun _ => (1:ℝ))
    simp only [mul_one,sq_abs,one_pow,Fintype.expect_one,mean_signedCount_sq] at hh
    change (𝔼 σ : Fin n → Bool, |signedCount σ|) ≤ Real.sqrt n
    exact le_of_sq_le_sq (hh.trans_eq (Real.sq_sqrt (Nat.cast_nonneg n)).symm)
      (Real.sqrt_nonneg _)
  refine (Finset.expect_le_expect (s := Finset.univ) (fun σ _ => point σ)).trans ?_
  rw [Finset.expect_add_distrib]
  exact add_le_add hmean le_rfl

/-- Joint real and imaginary phase envelopes for all signed words of one
degree, priced only by the scalar angle class on the given record. -/
public theorem degreeTrig_width {n k : ℕ} (val : Fin n → H → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ i h, |val i h| ≤ M) :
    absoluteWidth (fun i (w : Fin k → Bool × H) => Real.cos (degreePhase val i w)) +
      absoluteWidth (fun i (w : Fin k → Bool × H) => Real.sin (degreePhase val i w)) ≤
      Real.sqrt n + 4*k*absoluteWidth val := by
  let v := fun i (w : Fin k → Bool × H) => degreePhase val i w
  have hb := degreePhase_abs (k := k) val hv
  have cw := absoluteWidth_contraction v (show 0 ≤ (k:ℝ)*M by positivity) hb
    (fun x => Real.cos x-1) (by simp) (fun a b => by simpa using Real.abs_cos_sub_cos_le a b)
  have sw := absoluteWidth_contraction v (show 0 ≤ (k:ℝ)*M by positivity) hb Real.sin
    Real.sin_zero Real.abs_sin_sub_sin_le
  have w := degreePhase_width (k := k) val hv
  have c := cosine_centering v
  dsimp only [v] at cw sw c
  linarith

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
