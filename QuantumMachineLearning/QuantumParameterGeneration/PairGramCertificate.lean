module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSamplingConfidence
public import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# The explicit rectangular Gram certificate

The finite-product proof below derives the implemented diagonal/off-diagonal
Gram envelope by a joint recurrence. It uses neither a presumed kernel bound
nor a physicality assumption on the points of the rectangle.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

/-- The same rational polynomial used by the pair certificate producer. -/
noncomputable def productGramBound {ι : Type*} (s : Finset ι)
    (A C D : ι → ℝ) : ℝ :=
  s.prod A * ((∑ i ∈ s, D i / A i) + (∑ i ∈ s, C i / A i) ^ 2 -
    ∑ i ∈ s, (C i / A i) ^ 2)

private theorem productGramBound_insert {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (i : ι) (hi : i ∉ s) (A C D : ι → ℝ) (hA : A i ≠ 0) :
    productGramBound (insert i s) A C D =
      A i * productGramBound s A C D + D i * s.prod A +
        2 * C i * (s.prod A * ∑ j ∈ s, C j / A j) := by
  unfold productGramBound
  rw [Finset.prod_insert hi]
  simp only [Finset.sum_insert hi]
  field_simp [hA]
  ring

private theorem productGram_joint {ι : Type*}
    (s : Finset ι) (α β γ A C D : ι → ℝ) :
    (∀ i ∈ s, 0 < A i) →
    (∀ i ∈ s, |α i| ≤ A i) →
    (∀ i ∈ s, |β i| ≤ A i) →
    (∀ i ∈ s, |γ i| ≤ A i) →
    (∀ i ∈ s, |α i - γ i| ≤ C i) →
    (∀ i ∈ s, |γ i - β i| ≤ C i) →
    (∀ i ∈ s, |α i - 2 * γ i + β i| ≤ D i) →
    |s.prod β| ≤ s.prod A ∧
    |s.prod γ - s.prod β| ≤ s.prod A * (∑ i ∈ s, C i / A i) ∧
    |s.prod α - 2 * s.prod γ + s.prod β| ≤ productGramBound s A C D := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _ _ _; norm_num [productGramBound]
  | @insert i s hi ih =>
    intro hA hα hβ hγ hαγ hγβ hd
    have ii : i ∈ insert i s := Finset.mem_insert_self i s
    have hAi : 0 ≤ A i := (hA i ii).le
    have hCi : 0 ≤ C i := (abs_nonneg _).trans (hαγ i ii)
    have hDi : 0 ≤ D i := (abs_nonneg _).trans (hd i ii)
    rcases ih (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun j hj => hα j (Finset.mem_insert_of_mem hj))
      (fun j hj => hβ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hγ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hαγ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hγβ j (Finset.mem_insert_of_mem hj))
      (fun j hj => hd j (Finset.mem_insert_of_mem hj)) with ⟨hp, he, hk⟩
    have p : |β i * s.prod β| ≤ A i * s.prod A := by
      rw [abs_mul]
      exact mul_le_mul (hβ i ii) hp (abs_nonneg _) hAi
    have e₁ : |γ i * (s.prod γ - s.prod β)| ≤
        A i * (s.prod A * ∑ j ∈ s, C j / A j) := by
      rw [abs_mul]
      exact mul_le_mul (hγ i ii) he (abs_nonneg _) hAi
    have e₂ : |(γ i - β i) * s.prod β| ≤ C i * s.prod A := by
      rw [abs_mul]
      exact mul_le_mul (hγβ i ii) hp (abs_nonneg _) hCi
    have k₁ : |α i * (s.prod α - 2 * s.prod γ + s.prod β)| ≤
        A i * productGramBound s A C D := by
      rw [abs_mul]
      exact mul_le_mul (hα i ii) hk (abs_nonneg _) hAi
    have k₂ : |(2 * (α i - γ i)) * (s.prod γ - s.prod β)| ≤
        2 * C i * (s.prod A * ∑ j ∈ s, C j / A j) := by
      rw [abs_mul]
      apply mul_le_mul _ he (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hαγ i ii) (by norm_num)
    have k₃ : |(α i - 2 * γ i + β i) * s.prod β| ≤ D i * s.prod A := by
      rw [abs_mul]
      exact mul_le_mul (hd i ii) hp (abs_nonneg _) hDi
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Finset.prod_insert hi] using p
    · calc
        |(insert i s).prod γ - (insert i s).prod β| =
            |γ i * (s.prod γ - s.prod β) + (γ i - β i) * s.prod β| := by
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          congr 1
          ring
        _ ≤ |γ i * (s.prod γ - s.prod β)| + |(γ i - β i) * s.prod β| := abs_add_le _ _
        _ ≤ A i * (s.prod A * ∑ j ∈ s, C j / A j) + C i * s.prod A :=
          add_le_add e₁ e₂
        _ = (insert i s).prod A * (∑ j ∈ insert i s, C j / A j) := by
          rw [Finset.prod_insert hi, Finset.sum_insert hi]
          have hAi0 : A i ≠ 0 := (hA i ii).ne'
          field_simp [hAi0]
          ring
    · calc
        |(insert i s).prod α - 2 * (insert i s).prod γ + (insert i s).prod β| =
            |α i * (s.prod α - 2 * s.prod γ + s.prod β) +
              (2 * (α i - γ i)) * (s.prod γ - s.prod β) +
              (α i - 2 * γ i + β i) * s.prod β| := by
          simp only [Finset.prod_insert hi]
          congr 1
          ring
        _ ≤ |α i * (s.prod α - 2 * s.prod γ + s.prod β) +
              (2 * (α i - γ i)) * (s.prod γ - s.prod β)| +
            |(α i - 2 * γ i + β i) * s.prod β| := abs_add_le _ _
        _ ≤ (|α i * (s.prod α - 2 * s.prod γ + s.prod β)| +
              |(2 * (α i - γ i)) * (s.prod γ - s.prod β)|) +
            |(α i - 2 * γ i + β i) * s.prod β| :=
          add_le_add (abs_add_le _ _) (le_refl _)
        _ ≤ (A i * productGramBound s A C D +
              2 * C i * (s.prod A * ∑ j ∈ s, C j / A j)) + D i * s.prod A :=
          add_le_add (add_le_add k₁ k₂) k₃
        _ = productGramBound (insert i s) A C D := by
          rw [productGramBound_insert s i hi A C D (hA i ii).ne']
          ring

/-- A signed finite-product Gram envelope derived by a simultaneous recurrence. -/
theorem productGram_abs_le {ι : Type*} (s : Finset ι) (α β γ A C D : ι → ℝ)
    (hA : ∀ i ∈ s, 0 < A i)
    (hα : ∀ i ∈ s, |α i| ≤ A i) (hβ : ∀ i ∈ s, |β i| ≤ A i)
    (hγ : ∀ i ∈ s, |γ i| ≤ A i)
    (hαγ : ∀ i ∈ s, |α i - γ i| ≤ C i)
    (hγβ : ∀ i ∈ s, |γ i - β i| ≤ C i)
    (hd : ∀ i ∈ s, |α i - 2 * γ i + β i| ≤ D i) :
    |s.prod α - 2 * s.prod γ + s.prod β| ≤ productGramBound s A C D :=
  (productGram_joint s α β γ A C D hA hα hβ hγ hαγ hγβ hd).2.2

/-- Component magnitude bound includes the fitted value, even outside the box. -/
def pairGramRadius (l r u : ℝ) : ℝ := max (max |l| |r|) |u|

/-- Exact endpoint maximum of the absolute displacement. -/
def pairGramDelta (l r u : ℝ) : ℝ := max |l-u| |r-u|

theorem pairGramRadius_nonneg (l r u : ℝ) : 0 ≤ pairGramRadius l r u :=
  (abs_nonneg u).trans (le_max_right _ _)

theorem pairGramDelta_nonneg (l r u : ℝ) : 0 ≤ pairGramDelta l r u :=
  (abs_nonneg (l-u)).trans (le_max_left _ _)

theorem pairGram_interval_bounds (l r x u : ℝ) (hl : l ≤ x) (hr : x ≤ r) :
    |x| ≤ pairGramRadius l r u ∧ |u| ≤ pairGramRadius l r u ∧
      |x-u| ≤ pairGramDelta l r u := by
  have habs : |x| ≤ max |l| |r| := by
    apply abs_le.mpr
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le l).trans hl)
    · exact hr.trans ((le_abs_self r).trans (le_max_right _ _))
  refine ⟨habs.trans (le_max_left _ _), le_max_right _ _, ?_⟩
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_max_left _ _)).trans
      ((neg_abs_le (l-u)).trans (sub_le_sub_right hl u))
  · exact (sub_le_sub_right hr u).trans
      ((le_abs_self (r-u)).trans (le_max_right _ _))



private theorem three_dot_abs_le (a b c u v w ra rb rc da db dc : ℝ)
    (ha : |a| ≤ ra) (hb : |b| ≤ rb) (hc : |c| ≤ rc)
    (hu : |u| ≤ da) (hv : |v| ≤ db) (hw : |w| ≤ dc) :
    |a*u+b*v+c*w| ≤ ra*da+rb*db+rc*dc := by
  have h₁ : |a*u| ≤ ra*da := by
    rw [abs_mul]
    exact mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h₂ : |b*v| ≤ rb*db := by
    rw [abs_mul]
    exact mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb)
  have h₃ : |c*w| ≤ rc*dc := by
    rw [abs_mul]
    exact mul_le_mul hc hw (abs_nonneg _) ((abs_nonneg _).trans hc)
  exact (abs_add_le _ _).trans
    ((add_le_add (abs_add_le _ _) (le_refl _)).trans
      (add_le_add (add_le_add h₁ h₂) h₃))

private theorem square_le_of_abs_le (x r : ℝ) (h : |x| ≤ r) :
    x^2 ≤ r^2 := by
  have hsq := mul_self_le_mul_self (abs_nonneg x) h
  simpa only [← pow_two, sq_abs] using hsq

def pairBoxGramA (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  pairFitEnergy (pairGramRadius la ra u) (pairGramRadius lb rb v) (pairGramRadius lc rc w)

def pairBoxGramC (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  pairGramRadius la ra u * pairGramDelta la ra u +
    pairGramRadius lb rb v * pairGramDelta lb rb v +
    pairGramRadius lc rc w * pairGramDelta lc rc w

def pairBoxGramD (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  (pairGramDelta la ra u)^2 + (pairGramDelta lb rb v)^2 + (pairGramDelta lc rc w)^2

theorem pairBoxGramA_pos (la ra lb rb lc rc u v w : ℝ) :
    0 < pairBoxGramA la ra lb rb lc rc u v w := by
  unfold pairBoxGramA pairFitEnergy
  positivity

/-- All six local estimates, including both ends of the Gram cross error. -/
theorem pairBoxGram_local_bounds (la ra lb rb lc rc a b c u v w : ℝ)
    (ha : la ≤ a ∧ a ≤ ra) (hb : lb ≤ b ∧ b ≤ rb) (hc : lc ≤ c ∧ c ≤ rc) :
    |pairFitEnergy a b c| ≤ pairBoxGramA la ra lb rb lc rc u v w ∧
    |pairFitEnergy u v w| ≤ pairBoxGramA la ra lb rb lc rc u v w ∧
    |1+a*u+b*v+c*w| ≤ pairBoxGramA la ra lb rb lc rc u v w ∧
    |pairFitEnergy a b c - (1+a*u+b*v+c*w)| ≤ pairBoxGramC la ra lb rb lc rc u v w ∧
    |(1+a*u+b*v+c*w) - pairFitEnergy u v w| ≤ pairBoxGramC la ra lb rb lc rc u v w ∧
    |pairFitEnergy a b c - 2*(1+a*u+b*v+c*w) + pairFitEnergy u v w| ≤
      pairBoxGramD la ra lb rb lc rc u v w := by
  rcases pairGram_interval_bounds la ra a u ha.1 ha.2 with ⟨har, hur, had⟩
  rcases pairGram_interval_bounds lb rb b v hb.1 hb.2 with ⟨hbr, hvr, hbd⟩
  rcases pairGram_interval_bounds lc rc c w hc.1 hc.2 with ⟨hcr, hwr, hcd⟩
  have cross := three_dot_abs_le a b c u v w
    (pairGramRadius la ra u) (pairGramRadius lb rb v) (pairGramRadius lc rc w)
    (pairGramRadius la ra u) (pairGramRadius lb rb v) (pairGramRadius lc rc w)
    har hbr hcr hur hvr hwr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by unfold pairFitEnergy; positivity)]
    unfold pairFitEnergy pairBoxGramA
    exact add_le_add (add_le_add (add_le_add (le_refl 1)
      (square_le_of_abs_le _ _ har)) (square_le_of_abs_le _ _ hbr))
      (square_le_of_abs_le _ _ hcr)
  · rw [abs_of_nonneg (by unfold pairFitEnergy; positivity)]
    unfold pairFitEnergy pairBoxGramA
    exact add_le_add (add_le_add (add_le_add (le_refl 1)
      (square_le_of_abs_le _ _ hur)) (square_le_of_abs_le _ _ hvr))
      (square_le_of_abs_le _ _ hwr)
  · have h := (abs_add_le (1:ℝ) (a*u+b*v+c*w)).trans
      (add_le_add (le_refl |(1:ℝ)|) cross)
    simpa only [abs_one, pairBoxGramA, pairFitEnergy, pow_two, add_assoc] using h
  · have h := three_dot_abs_le a b c (a-u) (b-v) (c-w)
      (pairGramRadius la ra u) (pairGramRadius lb rb v) (pairGramRadius lc rc w)
      (pairGramDelta la ra u) (pairGramDelta lb rb v) (pairGramDelta lc rc w)
      har hbr hcr had hbd hcd
    convert h using 1
    · unfold pairFitEnergy
      congr 1
      ring
    · rfl
  · have h := three_dot_abs_le u v w (a-u) (b-v) (c-w)
      (pairGramRadius la ra u) (pairGramRadius lb rb v) (pairGramRadius lc rc w)
      (pairGramDelta la ra u) (pairGramDelta lb rb v) (pairGramDelta lc rc w)
      hur hvr hwr had hbd hcd
    convert h using 1
    · unfold pairFitEnergy
      congr 1
      ring
    · rfl
  · have hid : pairFitEnergy a b c - 2*(1+a*u+b*v+c*w) + pairFitEnergy u v w =
        (a-u)^2+(b-v)^2+(c-w)^2 := by unfold pairFitEnergy; ring
    rw [hid, abs_of_nonneg (by positivity)]
    exact add_le_add (add_le_add (square_le_of_abs_le _ _ had)
      (square_le_of_abs_le _ _ hbd)) (square_le_of_abs_le _ _ hcd)

/-- Explicit rectangular Q, including the subtraction of same-block cross terms. -/
noncomputable def pairBoxGramBound {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) : ℝ :=
  productGramBound Finset.univ
    (fun i => pairBoxGramA (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))
    (fun i => pairBoxGramC (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))
    (fun i => pairBoxGramD (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))

/-- The implemented Q bounds every real triple in the complete rectangle. -/
theorem pairKernelContrast_abs_le_boxGram {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    |pairKernelContrast a b c u v w| ≤ pairBoxGramBound la ra lb rb lc rc u v w := by
  let A := fun i => pairBoxGramA (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i)
  let C := fun i => pairBoxGramC (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i)
  let D := fun i => pairBoxGramD (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i)
  have hlocal := fun i => pairBoxGram_local_bounds (la i) (ra i) (lb i) (rb i) (lc i) (rc i)
    (a i) (b i) (c i) (u i) (v i) (w i) (ha i) (hb i) (hc i)
  have h := productGram_abs_le Finset.univ
    (fun i => pairFitEnergy (a i) (b i) (c i))
    (fun i => pairFitEnergy (u i) (v i) (w i))
    (fun i => 1+a i*u i+b i*v i+c i*w i) A C D
    (fun i _ => pairBoxGramA_pos _ _ _ _ _ _ _ _ _)
    (fun i _ => (hlocal i).1) (fun i _ => (hlocal i).2.1)
    (fun i _ => (hlocal i).2.2.1) (fun i _ => (hlocal i).2.2.2.1)
    (fun i _ => (hlocal i).2.2.2.2.1) (fun i _ => (hlocal i).2.2.2.2.2)
  simpa only [pairKernelContrast, pairProductKernel, pairFitEnergy, pow_two,
    pairBoxGramBound, A, C, D] using h

theorem pairKernelContrast_le_boxGram {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    pairKernelContrast a b c u v w ≤ pairBoxGramBound la ra lb rb lc rc u v w :=
  (le_abs_self _).trans (pairKernelContrast_abs_le_boxGram la ra lb rb lc rc a b c u v w ha hb hc)



/-- Squaring the absolute endpoint maximum is exactly the producer's max of squares. -/
theorem pairGramDelta_sq (l r u : ℝ) :
    (pairGramDelta l r u)^2 = max ((l-u)^2) ((r-u)^2) := by
  rcases le_total |l-u| |r-u| with h | h
  · have hs : (l-u)^2 ≤ (r-u)^2 := by
      simpa only [sq_abs] using square_le_of_abs_le (l-u) |r-u| h
    rw [pairGramDelta, max_eq_right h, sq_abs, max_eq_right hs]
  · have hs : (r-u)^2 ≤ (l-u)^2 := by
      simpa only [sq_abs] using square_le_of_abs_le (r-u) |l-u| h
    rw [pairGramDelta, max_eq_left h, sq_abs, max_eq_left hs]

theorem pairBoxGramD_eq_boxD (la ra lb rb lc rc u v w : ℝ) :
    pairBoxGramD la ra lb rb lc rc u v w = pairBoxD la ra lb rb lc rc u v w := by
  unfold pairBoxGramD pairBoxD
  rw [pairGramDelta_sq, pairGramDelta_sq, pairGramDelta_sq]

theorem productGramBound_singleton {ι : Type*} (i : ι) (A C D : ι → ℝ)
    (hA : A i ≠ 0) : productGramBound {i} A C D = D i := by
  simp only [productGramBound, Finset.prod_singleton, Finset.sum_singleton]
  field_simp [hA]
  ring

/-- The explicit bound discharges, rather than assumes, the uniform-certificate obligation. -/
theorem pairUniformBoxCertificate_gram {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) :
    pairUniformBoxCertificate la ra lb rb lc rc u v w
      (pairBoxGramBound la ra lb rb lc rc u v w) :=
  fun a b c ha hb hc => pairKernelContrast_le_boxGram la ra lb rb lc rc a b c u v w ha hb hc

theorem pairUniformBoxCertificate_gramSafeMin {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) :
    pairUniformBoxCertificate la ra lb rb lc rc u v w
      (min (pairBoxGramBound la ra lb rb lc rc u v w)
        (pairBoxExpansionBound la ra lb rb lc rc u v w)) :=
  pairUniformBoxCertificate_safeMin la ra lb rb lc rc u v w _
    (pairUniformBoxCertificate_gram la ra lb rb lc rc u v w)

theorem pairKernelContrast_le_gramSafeMin {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    pairKernelContrast a b c u v w ≤
      min (pairBoxGramBound la ra lb rb lc rc u v w)
        (pairBoxExpansionBound la ra lb rb lc rc u v w) :=
  pairUniformBoxCertificate_gramSafeMin la ra lb rb lc rc u v w a b c ha hb hc

/-- RMS over every original record, with its full alphabet scale. -/
theorem pairRecordProb_rms_le_boxGram {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x-pairRecordProb e u v w x)^2) /
      (Fintype.card X : ℝ)) ≤
      Real.sqrt (pairBoxGramBound la ra lb rb lc rc u v w) / pairRecordScale ι Y :=
  pairRecordProb_rms_le_of_kernel_le e a b c u v w _
    (pairKernelContrast_le_boxGram la ra lb rb lc rc a b c u v w ha hb hc)

theorem pairRecordProb_rms_le_gramSafeMin {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x-pairRecordProb e u v w x)^2) /
      (Fintype.card X : ℝ)) ≤
      Real.sqrt (min (pairBoxGramBound la ra lb rb lc rc u v w)
        (pairBoxExpansionBound la ra lb rb lc rc u v w)) / pairRecordScale ι Y :=
  pairRecordProb_rms_le_of_kernel_le e a b c u v w _
    (pairKernelContrast_le_gramSafeMin la ra lb rb lc rc a b c u v w ha hb hc)

/-- A data-dependent safe minimum needs only its acceptance threshold and coverage. -/
theorem measure_pairAdaptiveBadReturn_le_gramSafeMin {Ω τ κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (la ra lb rb lc rc : Ω → τ → ι → ℝ) (u v w : Ω → τ → κ → ι → ℝ)
    (pick : Ω → Option (τ × κ)) (η : ℝ) (δ : ℝ≥0∞) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t, k) →
      min (pairBoxGramBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
        (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k))
        (pairBoxExpansionBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
          (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)) ≤ η^2)
    (hcoverage : μ (pairBoxGood a b c la ra lb rb lc rc)ᶜ ≤ δ) :
    μ (pairAdaptiveBadReturn e a b c u v w pick η) ≤ δ :=
  measure_pairAdaptiveBadReturn_le_safeMin μ e a b c la ra lb rb lc rc u v w
    (fun ω t k => pairBoxGramBound (la ω t) (ra ω t) (lb ω t) (rb ω t)
      (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)) pick η δ hη
    (fun ω t k _ => pairUniformBoxCertificate_gram (la ω t) (ra ω t) (lb ω t) (rb ω t)
      (lc ω t) (rc ω t) (u ω t k) (v ω t k) (w ω t k)) haccept hcoverage

/-- Bounded-sample concentration with the literal implemented Q/T safe minimum. -/
theorem measure_pairAdaptiveBadReturn_le_sampling_gramSafeMin {Ω κ ι X Y : Type*}
    [MeasurableSpace Ω] [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (e : X ≃ (ι → Bool × Bool) × Y)
    (Z : Fin 3 → ι → ℕ → Ω → ℝ) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (hindep : ∀ k i, iIndepFun (Z k i) μ)
    (hm : ∀ k i j, AEMeasurable (Z k i j) μ)
    (hb : ∀ k i j, ∀ᵐ ω ∂μ, Z k i j ω ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : ∀ k i j, ∫ ω, Z k i j ω ∂μ = θ k i)
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (u v w : Ω → Option (Fin 15) → κ → ι → ℝ)
    (pick : Ω → Option (Option (Fin 15) × κ)) (η : ℝ) (hη : 0 ≤ η)
    (haccept : ∀ ω t k, pick ω = some (t,k) →
      min (pairBoxGramBound
        (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
        (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
        (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
        (u ω t k) (v ω t k) (w ω t k))
        (pairBoxExpansionBound
          (pairScheduledLower (Z 0) r ω t) (pairScheduledUpper (Z 0) r ω t)
          (pairScheduledLower (Z 1) r ω t) (pairScheduledUpper (Z 1) r ω t)
          (pairScheduledLower (Z 2) r ω t) (pairScheduledUpper (Z 2) r ω t)
          (u ω t k) (v ω t k) (w ω t k)) ≤ η^2) :
    μ (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2) u v w pick η) ≤ (1/40:ℝ≥0∞) :=
  measure_pairAdaptiveBadReturn_le_gramSafeMin μ e (θ 0) (θ 1) (θ 2)
    (pairScheduledLower (Z 0) r) (pairScheduledUpper (Z 0) r)
    (pairScheduledLower (Z 1) r) (pairScheduledUpper (Z 1) r)
    (pairScheduledLower (Z 2) r) (pairScheduledUpper (Z 2) r)
    u v w pick η (1/40) hη haccept
    (measure_pairScheduledBox_failure_le μ Z θ r hindep hm hb hmean hθ hr)

end Qatlib.QuantumParameterGeneration
