module

public import QuantumInfo.States.Mixed.TraceDistance
public import QuantumInfo.ForMathlib.HermitianMat.Proj
public import QuantumInfo.Measurements.POVM
import Mathlib.Tactic.Linarith

/-!
# Pairwise tests for quantum hypothesis selection

Section 5.2 of arXiv:2011.10908v1 compares candidates using Helstrom effects.
Only the tests whose pairs contain the candidate are needed for its score.
We use the half-trace-norm convention of the source.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.ImprovedQuantumData20

open scoped InnerProductSpace RealInnerProductSpace ComplexOrder

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The Born weight of a Hermitian effect in the given mixed state. -/
def hypothesisBorn (ρ : MState I) (E : HermitianMat I ℂ) : ℝ := ⟪E, ρ.M⟫_ℝ

/-- The Born weight is monotone in the effect for every fixed state. -/
theorem hypothesisBorn_mono (ρ : MState I) {E F : HermitianMat I ℂ} (h : E ≤ F) :
    hypothesisBorn ρ E ≤ hypothesisBorn ρ F :=
  HermitianMat.inner_mono' ρ.nonneg h

/-- The Born weight of a finite sum of effects is the sum of the weights. -/
theorem hypothesisBorn_finset_sum {K : Type} (ρ : MState I)
    (s : Finset K) (E : K → HermitianMat I ℂ) :
    hypothesisBorn ρ (∑ j ∈ s, E j) = ∑ j ∈ s, hypothesisBorn ρ (E j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hypothesisBorn]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj, hypothesisBorn, HermitianMat.inner_add_left] at ih ⊢
    rw [ih]

/-- The identity measurement effect occurs with probability one. -/
@[simp] theorem hypothesisBorn_one (ρ : MState I) : hypothesisBorn ρ 1 = 1 := by
  rw [hypothesisBorn, HermitianMat.one_inner, ρ.tr]

/-- Realize an effect and its complement as an actual two-outcome measurement. -/
def hypothesisBinaryMeasurement (E : HermitianMat I ℂ) (hE : 0 ≤ E) (hE₁ : E ≤ 1) :
    POVM Bool I where
  mats b := if b then E else 1 - E
  nonneg b := by
    cases b
    · exact sub_nonneg.mpr hE₁
    · exact hE
  normalized := by simp

/-- The true outcome has exactly the Born weight of the designated effect. -/
@[simp] theorem hypothesisBinaryMeasurement_true (ρ : MState I) (E : HermitianMat I ℂ)
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) :
    (((hypothesisBinaryMeasurement E hE hE₁).measure ρ) true : ℝ) = hypothesisBorn ρ E := rfl

/-- The positive spectral projection of the difference of two candidates. -/
def hypothesisHelstrom (ρ σ : MState I) : HermitianMat I ℂ :=
  (ρ.M - σ.M).cfc (fun t => if 0 < t then 1 else 0)

/-- The spectral comparison is a physical binary measurement effect. -/
theorem hypothesisHelstrom_effect (ρ σ : MState I) :
    0 ≤ hypothesisHelstrom ρ σ ∧ hypothesisHelstrom ρ σ ≤ 1 := by
  let A := ρ.M - σ.M
  change 0 ≤ A.cfc (fun t => if 0 < t then 1 else 0) ∧ _ ≤ _
  refine ⟨?_, ?_⟩
  · rw [HermitianMat.cfc_nonneg_iff]
    intro i
    split <;> norm_num
  · change A.cfc (fun t => if 0 < t then 1 else 0) ≤ 1
    rw [← sub_nonneg, ← one_smul ℝ (1 : HermitianMat I ℂ), ← HermitianMat.cfc_const A 1,
      ← HermitianMat.cfc_sub_apply, HermitianMat.cfc_nonneg_iff]
    intro i
    split <;> norm_num

private theorem positivePart_trace_distance (ρ σ : MState I) :
    ((ρ.M - σ.M)⁺).trace = TrDistance ρ σ := by
  let A := ρ.M - σ.M
  have hzero : ∑ i, A.H.eigenvalues i = 0 := by
    rw [HermitianMat.sum_eigenvalues_eq_trace]
    simp [A, HermitianMat.trace_sub]
  have hscalar (x : ℝ) : max x 0 = (|x| + x) / 2 := by
    by_cases hx : 0 ≤ x
    · rw [max_eq_left hx, abs_of_nonneg hx]
      ring
    · have hle := le_of_not_ge hx
      rw [max_eq_right hle, abs_of_nonpos hle]
      ring
  rw [HermitianMat.posPart_eq_cfc_max, HermitianMat.trace_cfc_eq]
  change (∑ i, max (A.H.eigenvalues i) 0) = (1 / 2 : ℝ) * A.mat.traceNorm
  rw [Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H]
  change (∑ i, max (A.H.eigenvalues i) 0) = (1 / 2 : ℝ) * ∑ i, |A.H.eigenvalues i|
  simp_rw [hscalar]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hzero, add_zero]
  ring

/-- The candidate-pair test attains their trace distance as a difference of Born weights. -/
theorem hypothesisHelstrom_exact (ρ σ : MState I) :
    hypothesisBorn ρ (hypothesisHelstrom ρ σ) - hypothesisBorn σ (hypothesisHelstrom ρ σ) =
      TrDistance ρ σ := by
  let A := ρ.M - σ.M
  let f : ℝ → ℝ := fun t => if 0 < t then 1 else 0
  have hmat : (A.cfc f).mat * A.mat = A⁺.mat := by
    calc
      _ = (A.cfc f).mat * (A.cfc id).mat := by rw [HermitianMat.cfc_id]
      _ = (A.cfc (fun t => f t * id t)).mat := by rw [HermitianMat.mat_cfc_mul_apply]
      _ = _ := by
        rw [HermitianMat.posPart_eq_cfc_lt]
        apply congrArg (fun g : ℝ → ℝ => (A.cfc g).mat)
        funext t
        by_cases ht : 0 < t <;> simp [f, ht]
  unfold hypothesisBorn
  rw [← HermitianMat.inner_sub_left]
  change ⟪A.cfc f, A⟫_ℝ = _
  rw [HermitianMat.inner_eq_re_trace, hmat, ← HermitianMat.trace_eq_re_trace,
    positivePart_trace_distance]

private theorem hypothesisBorn_sub_le (ρ σ : MState I) (E : HermitianMat I ℂ)
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) :
    hypothesisBorn ρ E - hypothesisBorn σ E ≤ TrDistance ρ σ := by
  let A := ρ.M - σ.M
  unfold hypothesisBorn
  rw [← HermitianMat.inner_sub_left]
  change ⟪E, A⟫_ℝ ≤ _
  calc
    _ ≤ ⟪E, A⁺⟫_ℝ := HermitianMat.inner_mono hE (HermitianMat.posPart_le A)
    _ ≤ ⟪1, A⁺⟫_ℝ := HermitianMat.inner_mono' (HermitianMat.posPart_nonneg A) hE₁
    _ = _ := by rw [HermitianMat.one_inner, positivePart_trace_distance]

private theorem hypothesisDistance_symm (ρ σ : MState I) : TrDistance ρ σ = TrDistance σ ρ := by
  unfold TrDistance
  rw [← Matrix.traceNorm_neg (ρ.m - σ.m), neg_sub]

/-- Every physical binary measurement changes its acceptance weight by at most the trace distance. -/
theorem hypothesisBorn_abs_sub_le (ρ σ : MState I) (E : HermitianMat I ℂ)
    (hE : 0 ≤ E) (hE₁ : E ≤ 1) :
    |hypothesisBorn ρ E - hypothesisBorn σ E| ≤ TrDistance ρ σ := by
  rw [abs_le]
  refine ⟨?_, hypothesisBorn_sub_le ρ σ E hE hE₁⟩
  have h := hypothesisBorn_sub_le σ ρ E hE hE₁
  rw [hypothesisDistance_symm σ ρ] at h
  linarith

private theorem hypothesis_trace_triangle (ρ σ τ : MState I) :
    TrDistance ρ τ ≤ TrDistance ρ σ + TrDistance σ τ := by
  have h := Matrix.traceNorm_add_le (ρ.m - σ.m) (σ.m - τ.m)
  rw [show ρ.m - σ.m + (σ.m - τ.m) = ρ.m - τ.m by abel] at h
  unfold TrDistance
  linarith

variable {K : Type} [Fintype K]

/-- The largest absolute deviation against comparisons involving candidate k. -/
def hypothesisScore (ρ : MState I) (σ : K → MState I) (k : K) : ℝ :=
  Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ fun j =>
    let E := hypothesisHelstrom (σ j) (σ k)
    |hypothesisBorn ρ E - hypothesisBorn (σ k) E|

/-- A candidate's comparison score is bounded by its distance to the unknown state. -/
theorem hypothesisScore_le_distance (ρ : MState I) (σ : K → MState I) (k : K) :
    hypothesisScore ρ σ k ≤ TrDistance ρ (σ k) := by
  apply Finset.sup'_le
  intro j _
  exact hypothesisBorn_abs_sub_le _ _ _ (hypothesisHelstrom_effect (σ j) (σ k)).1
    (hypothesisHelstrom_effect (σ j) (σ k)).2

/-- A candidate with a small score is close to the unknown state, given any
nearby reference candidate. Both bounds use the same actual pairwise tests. -/
theorem distance_le_hypothesisScore (ρ : MState I) (σ : K → MState I) (j k : K) :
    TrDistance ρ (σ k) ≤ 2 * TrDistance ρ (σ j) + hypothesisScore ρ σ k := by
  let E := hypothesisHelstrom (σ j) (σ k)
  have hE := hypothesisHelstrom_effect (σ j) (σ k)
  have h1 := hypothesisBorn_abs_sub_le (σ j) ρ E hE.1 hE.2
  rw [hypothesisDistance_symm (σ j) ρ] at h1
  have h2 : |hypothesisBorn ρ E - hypothesisBorn (σ k) E| ≤ hypothesisScore ρ σ k :=
    Finset.le_sup' (fun l => |hypothesisBorn ρ (hypothesisHelstrom (σ l) (σ k)) -
      hypothesisBorn (σ k) (hypothesisHelstrom (σ l) (σ k))|) (Finset.mem_univ j)
  have h3 : hypothesisBorn (σ j) E - hypothesisBorn (σ k) E = TrDistance (σ j) (σ k) :=
    hypothesisHelstrom_exact _ _
  linarith [hypothesis_trace_triangle ρ (σ j) (σ k),
    (le_abs_self _).trans h1, (le_abs_self _).trans h2]

end
end
end QuantumMachineLearning.Papers.ImprovedQuantumData20
