module

public import QuantumMachineLearning.QuantumParameterGeneration.ProductSpinKernel

/-!
# Exact box certificates for heterogeneous product-spin sources

The original-record density contrast from `ProductSpinKernel` is convex in
each unknown mean separately. Consequently its maximum over a closed box is
attained at a vertex. This certifies the finite enumeration used by the
heterogeneous-source learner; statistical coverage of its box is a separate
assumption here. No coordinate-independence assumption is silently inferred
from marginal confidence intervals.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration
open scoped Classical

private theorem kernel_update_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (i : ι) (z : ℝ) :
    spinProductKernel (Function.update a i z) b =
      (1 + z * b i) * ∏ j ∈ Finset.univ.erase i, (1 + a j * b j) := by
  unfold spinProductKernel
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem kernel_update_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (i : ι) (z : ℝ) :
    spinProductKernel (Function.update a i z) (Function.update a i z) =
      (1 + z * z) * ∏ j ∈ Finset.univ.erase i, (1 + a j * a j) := by
  unfold spinProductKernel
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp only [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Separate convexity is valid for every real mean, including degenerate
boxes. The physical interval `[-1,1]` is needed for probability semantics,
but not for this algebraic certificate. -/
theorem spinKernelContrast_coordinate_convex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (i : ι) (l h t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    spinKernelContrast (Function.update a i ((1-t)*l+t*h)) b ≤
      (1-t) * spinKernelContrast (Function.update a i l) b +
        t * spinKernelContrast (Function.update a i h) b := by
  have hp : 0 ≤ ∏ j ∈ Finset.univ.erase i, (1 + a j * a j) := by
    apply Finset.prod_nonneg
    intro j _
    nlinarith [sq_nonneg (a j)]
  have hd : 0 ≤ t * (1-t) * (h-l)^2 *
      (∏ j ∈ Finset.univ.erase i, (1 + a j * a j)) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1))
      (sq_nonneg (h-l))) hp
  unfold spinKernelContrast
  simp only [kernel_update_self]
  simp only [kernel_update_left]
  nlinarith

private theorem contrast_le_one_endpoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (i : ι) (l h : ℝ) (hl : l ≤ a i) (hh : a i ≤ h) :
    spinKernelContrast a b ≤ spinKernelContrast (Function.update a i l) b ∨
      spinKernelContrast a b ≤ spinKernelContrast (Function.update a i h) b := by
  by_cases he : l = h
  · have ha : a i = l := by linarith
    left
    have hu : Function.update a i l = a := by
      ext j
      by_cases hj : j = i
      · subst j; simp [ha]
      · simp [Function.update_of_ne hj]
    rw [hu]
  · have hpos : 0 < h-l := by
      apply lt_of_le_of_ne (by linarith)
      intro hz
      exact he (by linarith)
    let t := (a i-l)/(h-l)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hpos.le
    have ht1 : t ≤ 1 := by
      dsimp [t]
      apply (div_le_one hpos).mpr
      linarith
    have hv : (1-t)*l+t*h = a i := by
      dsimp [t]
      field_simp [ne_of_gt hpos]
      ring
    have hc := spinKernelContrast_coordinate_convex a b i l h t ht0 ht1
    rw [hv, Function.update_eq_self] at hc
    have h1 := mul_le_mul_of_nonneg_left
      (le_max_left (spinKernelContrast (Function.update a i l) b)
        (spinKernelContrast (Function.update a i h) b)) (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left
      (le_max_right (spinKernelContrast (Function.update a i l) b)
        (spinKernelContrast (Function.update a i h) b)) ht0
    apply le_max_iff.mp
    nlinarith

/-- Some endpoint assignment dominates any specified point in the box. -/
theorem spinKernelContrast_exists_box_vertex {ι : Type*} [Fintype ι]
    (lo hi a b : ι → ℝ) (ha : ∀ i, lo i ≤ a i ∧ a i ≤ hi i) :
    ∃ v : ι → Bool,
      spinKernelContrast a b ≤ spinKernelContrast (fun i => if v i then hi i else lo i) b := by
  classical
  have step (s : Finset ι) : ∀ a : ι → ℝ,
      (∀ i, lo i ≤ a i ∧ a i ≤ hi i) →
      ∃ c : ι → ℝ, (∀ i ∈ s, c i = lo i ∨ c i = hi i) ∧
        (∀ i ∉ s, c i = a i) ∧ spinKernelContrast a b ≤ spinKernelContrast c b := by
    induction s using Finset.induction_on with
    | empty =>
      intro a _
      exact ⟨a, by simp, by simp, le_rfl⟩
    | @insert i s his ih =>
      intro a ha
      obtain he | he := contrast_le_one_endpoint a b i (lo i) (hi i) (ha i).1 (ha i).2
      · let d := Function.update a i (lo i)
        have hd : ∀ j, lo j ≤ d j ∧ d j ≤ hi j := by
          intro j
          by_cases hj : j = i
          · subst j; simp only [d, Function.update_self]; exact ⟨le_rfl, (ha i).1.trans (ha i).2⟩
          · simpa [d, Function.update_of_ne hj] using ha j
        obtain ⟨c, hc, hc', hk⟩ := ih d hd
        refine ⟨c, ?_, ?_, he.trans hk⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with hji | hj
          · subst j; left; simpa [d] using hc' i his
          · exact hc j hj
        · intro j hj
          have hj' : j ≠ i ∧ j ∉ s := by simpa only [Finset.mem_insert, not_or] using hj
          simpa [d, Function.update_of_ne hj'.1] using hc' j hj'.2
      · let d := Function.update a i (hi i)
        have hd : ∀ j, lo j ≤ d j ∧ d j ≤ hi j := by
          intro j
          by_cases hj : j = i
          · subst j; simp only [d, Function.update_self]; exact ⟨(ha i).1.trans (ha i).2, le_rfl⟩
          · simpa [d, Function.update_of_ne hj] using ha j
        obtain ⟨c, hc, hc', hk⟩ := ih d hd
        refine ⟨c, ?_, ?_, he.trans hk⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with hji | hj
          · subst j; right; simpa [d] using hc' i his
          · exact hc j hj
        · intro j hj
          have hj' : j ≠ i ∧ j ∉ s := by simpa only [Finset.mem_insert, not_or] using hj
          simpa [d, Function.update_of_ne hj'.1] using hc' j hj'.2
  obtain ⟨c, hc, _, hk⟩ := step Finset.univ a ha
  refine ⟨fun i => decide (c i = hi i), ?_⟩
  have he : (fun i => if decide (c i = hi i) then hi i else lo i) = c := by
    ext i
    rcases hc i (Finset.mem_univ i) with h | h
    · by_cases he : lo i = hi i <;> simp [h, he]
    · simp [h]
  simpa only [he] using hk

/-- Checking every vertex bounds the actual squared density error throughout
the box. This statement has no probabilistic coverage hypothesis hidden in it. -/
theorem spinKernelContrast_le_of_vertices {ι : Type*} [Fintype ι]
    (lo hi a b : ι → ℝ) (ha : ∀ i, lo i ≤ a i ∧ a i ≤ hi i) (B : ℝ)
    (hv : ∀ v : ι → Bool,
      spinKernelContrast (fun i => if v i then hi i else lo i) b ≤ B) :
    spinKernelContrast a b ≤ B := by
  obtain ⟨v, h⟩ := spinKernelContrast_exists_box_vertex lo hi a b ha
  exact h.trans (hv v)

/-- The certificate controls the complete original probability vector with
the exact alphabet scaling, rather than a single-coordinate proxy. -/
theorem spinRecordProb_sq_dist_le_of_vertices {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool) × Y) (lo hi a b : ι → ℝ)
    (ha : ∀ i, lo i ≤ a i ∧ a i ≤ hi i) (B : ℝ)
    (hv : ∀ v : ι → Bool,
      spinKernelContrast (fun i => if v i then hi i else lo i) b ≤ B) :
    (∑ x, (spinRecordProb e a x - spinRecordProb e b x)^2) ≤
      B / spinRecordScale ι Y := by
  rw [spinRecordProb_sq_dist]
  apply div_le_div_of_nonneg_right (spinKernelContrast_le_of_vertices lo hi a b ha B hv)
  unfold spinRecordScale
  positivity

end Qatlib.QuantumParameterGeneration
