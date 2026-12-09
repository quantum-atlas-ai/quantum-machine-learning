module

public import QuantumMachineLearning.Papers.MassiveData26.HierarchicalFrequencies
import Qatlib.Papers.QRegression21.MainResults.ExpectedLossExpansion
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Drift conditioned on one observed sample

In the hierarchical law of arXiv:2604.07639v2, a pair of positions have
symmetric cross moments and a nonnegative covariance for every shared
statistic. The sum of these positive forms bounds cross-address covariance
by the two diagonal repetition counts. This is the finite estimate of
equations (72)–(85) of Lemma C.6.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe_expect)
open Qatlib.Papers.QRegression21.MainResults (independentSampleLaw_expect_coord_mul)
open Qatlib.Papers.QRegression21.MainResults.FinDist (expect_add expect_sub expect_const_mul expect_finset_sum)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace HierarchicalSamples

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Swapping the two observables preserves a within-block cross moment,
by the exact common-situation sampling law. -/
theorem block_expect_pair_swap {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    (i j : Fin scales.prod) (f g : Z → ℝ) :
    H.blockLaw.expect (fun w => f (w i) * g (w j)) =
      H.blockLaw.expect (fun w => g (w i) * f (w j)) := by
  induction H with
  | leaf p =>
    rw [blockLaw, observe_expect, observe_expect]
    congr 1
    exact funext fun z => mul_comm (f z) (g z)
  | @level d scales p child ih =>
    obtain ⟨i', rfl⟩ := (finProdFinEquiv (m := d) (n := scales.prod)).surjective i
    obtain ⟨j', rfl⟩ := (finProdFinEquiv (m := d) (n := scales.prod)).surjective j
    apply (block_expect_pair_level p child i' j' f g).trans
    refine Eq.trans ?_ (block_expect_pair_level p child i' j' g f).symm
    congr 1
    funext a
    split_ifs
    · exact ih a i'.2 j'.2
    · exact mul_comm _ _

/-- The two-observable covariance in the chosen window, centered by the common marginal. -/
def windowCrossCovariance {scales : List ℕ} (H : HierarchicalSamples A Z scales) {cycles M : ℕ}
    (select : Fin M → Fin cycles × Fin scales.prod) (i j : Fin M) (f g : Z → ℝ) : ℝ :=
  (H.windowLaw select).expect (fun w => f (w i) * g (w j)) -
    H.marginal.expect f * H.marginal.expect g

/-- Different refresh blocks have cross covariance zero. A same-block pair
has the cross covariance computed in the original refresh block. -/
theorem window_cross_covariance_eq {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (select : Fin M → Fin cycles × Fin scales.prod) (i j : Fin M) (f g : Z → ℝ) :
    H.windowCrossCovariance select i j f g =
      if (select i).1 = (select j).1 then
        H.blockLaw.expect (fun w => f (w (select i).2) * g (w (select j).2)) -
          H.marginal.expect f * H.marginal.expect g
      else 0 := by
  rw [windowCrossCovariance, windowLaw, observe_expect]
  change (independentSampleLaw (fun _ : Fin cycles => H.blockLaw)).expect
    (fun blocks => f (blocks (select i).1 (select i).2) * g (blocks (select j).1 (select j).2)) -
      H.marginal.expect f * H.marginal.expect g = _
  by_cases h : (select i).1 = (select j).1
  · rw [ite_eq_left h, ← h]
    rw [independentSampleLaw_expect_coord _ (select i).1
      (fun w : Fin scales.prod → Z => f (w (select i).2) * g (w (select j).2))]
  · rw [ite_eq_right h, independentSampleLaw_expect_coord_mul _ h
      (fun w : Fin scales.prod → Z => f (w (select i).2)) (fun w => g (w (select j).2)),
      block_expect_coord, block_expect_coord, sub_self]

/-- The actual window covariance is symmetric in the two observables. -/
theorem window_cross_covariance_swap {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (select : Fin M → Fin cycles × Fin scales.prod) (i j : Fin M) (f g : Z → ℝ) :
    H.windowCrossCovariance select i j f g = H.windowCrossCovariance select i j g f := by
  rw [window_cross_covariance_eq, window_cross_covariance_eq,
    H.block_expect_pair_swap (select i).2 (select j).2 f g,
    mul_comm (H.marginal.expect f) (H.marginal.expect g)]

/-- On the diagonal in observable space, the cross covariance is the
same-statistic covariance already used for frequency estimation. -/
theorem window_cross_covariance_diag {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (select : Fin M → Fin cycles × Fin scales.prod) (i j : Fin M) (f : Z → ℝ) :
    H.windowCrossCovariance select i j f f =
      if (select i).1 = (select j).1 then H.blockCovariance f (select i).2 (select j).2 else 0 := by
  simpa only [windowCrossCovariance, pow_two] using H.window_covariance select f i j

/-- The covariance between one reference observation and the sum of window
observations, before dividing by the window length. -/
def windowCovarianceRow {scales : List ℕ} (H : HierarchicalSamples A Z scales) {cycles M : ℕ}
    (select : Fin M → Fin cycles × Fin scales.prod) (i : Fin M) (f g : Z → ℝ) : ℝ :=
  ∑ j : Fin M, H.windowCrossCovariance select i j f g

/-- A covariance row is nonnegative on every shared statistic. -/
theorem window_covariance_row_diag_nonneg {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (select : Fin M → Fin cycles × Fin scales.prod) (i : Fin M) (f : Z → ℝ) :
    0 ≤ H.windowCovarianceRow select i f f := by
  unfold windowCovarianceRow
  apply Finset.sum_nonneg
  intro j _
  rw [window_cross_covariance_diag]
  split_ifs
  · exact H.block_covariance_nonneg f _ _
  · exact le_rfl

/-- Expanding a linear combination exhibits the positive quadratic form
of a covariance row on two real observables. -/
private theorem window_covariance_row_add_smul {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (select : Fin M → Fin cycles × Fin scales.prod) (i : Fin M) (f g : Z → ℝ) (t : ℝ) :
    H.windowCovarianceRow select i (fun z => f z + t * g z) (fun z => f z + t * g z) =
      H.windowCovarianceRow select i g g * (t * t) +
        (2 * H.windowCovarianceRow select i f g) * t + H.windowCovarianceRow select i f f := by
  let C := H.windowCrossCovariance select
  have hpair (j : Fin M) : C i j (fun z => f z + t * g z) (fun z => f z + t * g z) =
      C i j g g * (t * t) + (2 * C i j f g) * t + C i j f f := by
    calc
      _ = C i j g g * (t * t) + t * (C i j f g + C i j g f) + C i j f f := by
        let p := H.windowLaw select
        have heq (w : Fin M → Z) :
            (f (w i) + t * g (w i)) * (f (w j) + t * g (w j)) =
              f (w i) * f (w j) + (t * (f (w i) * g (w j)) +
              (t * (g (w i) * f (w j)) + (t * t) * (g (w i) * g (w j)))) := by ring
        simp only [C, windowCrossCovariance, heq, expect_add, expect_const_mul]
        ring
      _ = _ := by rw [show C i j g f = C i j f g from H.window_cross_covariance_swap select i j g f]; ring
  change (∑ j, C i j (fun z => f z + t * g z) (fun z => f z + t * g z)) =
      (∑ j, C i j g g) * (t * t) + (2 * ∑ j, C i j f g) * t + ∑ j, C i j f f
  simp only [hpair, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]

/-- Cauchy–Schwarz for an aggregated row, obtained from its nonnegative quadratic form. -/
theorem window_covariance_row_cauchy {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (select : Fin M → Fin cycles × Fin scales.prod) (i : Fin M) (f g : Z → ℝ) :
    |H.windowCovarianceRow select i f g| ≤
      Real.sqrt (H.windowCovarianceRow select i f f * H.windowCovarianceRow select i g g) := by
  have hd (t : ℝ) : 0 ≤ H.windowCovarianceRow select i g g * (t * t) +
      (2 * H.windowCovarianceRow select i f g) * t + H.windowCovarianceRow select i f f := by
    rw [← H.window_covariance_row_add_smul select i f g t]
    exact H.window_covariance_row_diag_nonneg _ _ _
  have hd' := discrim_le_zero hd
  unfold discrim at hd'
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  nlinarith [hd']

/-- The summed cross-address covariance is bounded by the repetition number
times the geometric mean of the two address masses, as in Eq. (84). -/
theorem window_indicator_covariance_row_le {scales : List ℕ} [Nonempty Z]
    (H : HierarchicalSamples A Z scales) (i₀ : Fin scales.prod) {cycles M : ℕ}
    (select : Fin M ↪ Fin cycles × Fin scales.prod) (i : Fin M) (z z' : Z) :
    |H.windowCovarianceRow select i (fun v => if v = z then 1 else 0) (fun v => if v = z' then 1 else 0)| ≤
      H.repetitionNumber i₀ * Real.sqrt (H.marginal.prob z * H.marginal.prob z') := by
  let f (v : Z) : ℝ := if v = z then 1 else 0
  let g (v : Z) : ℝ := if v = z' then 1 else 0
  let R := H.repetitionNumber i₀
  have hf : H.windowCovarianceRow select i f f ≤ H.marginal.prob z * R := by
    simpa only [windowCovarianceRow, window_cross_covariance_diag, f] using H.window_covariance_row_le i₀ select z i
  have hg : H.windowCovarianceRow select i g g ≤ H.marginal.prob z' * R := by
    simpa only [windowCovarianceRow, window_cross_covariance_diag, g] using H.window_covariance_row_le i₀ select z' i
  have hR : 0 ≤ R := H.repetition_number_nonneg i₀
  change |H.windowCovarianceRow select i f g| ≤ R * _
  calc
    _ ≤ Real.sqrt (H.windowCovarianceRow select i f f * H.windowCovarianceRow select i g g) :=
      H.window_covariance_row_cauchy select i f g
    _ ≤ Real.sqrt ((H.marginal.prob z * R) * (H.marginal.prob z' * R)) := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul hf hg (H.window_covariance_row_diag_nonneg select i g)
        (mul_nonneg (H.marginal.nonneg z) hR)
    _ = _ := by
      rw [show (H.marginal.prob z * R) * (H.marginal.prob z' * R) =
        R ^ 2 * (H.marginal.prob z * H.marginal.prob z') by ring]
      rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR]

/-- The expected window frequency of an address, conditioned on the exact
reference observation from the same record. An impossible observation returns zero. -/
def referenceFrequency {scales : List ℕ} (H : HierarchicalSamples A Z scales) {cycles M : ℕ}
    (select : Fin M → Fin cycles × Fin scales.prod) (i : Fin M) (r z : Z) : ℝ :=
  (H.windowLaw select).expect
      (fun w => (if w i = r then (1 : ℝ) else 0) * FinDist.avg (fun v => if v = z then 1 else 0) w) /
    H.marginal.prob r

/-- Conditioning on a possible reference observation gives Eq. (73) before
taking an absolute value or averaging over the observed reference. -/
theorem reference_frequency_drift_eq {scales : List ℕ} (H : HierarchicalSamples A Z scales)
    {cycles M : ℕ} (hM : 0 < M) (select : Fin M → Fin cycles × Fin scales.prod)
    (i : Fin M) (r z : Z) (hr : H.marginal.prob r ≠ 0) :
    H.marginal.prob r * (H.referenceFrequency select i r z - H.marginal.prob z) =
      H.windowCovarianceRow select i (fun v => if v = r then 1 else 0) (fun v => if v = z then 1 else 0) / M := by
  let f (v : Z) : ℝ := if v = r then 1 else 0
  let g (v : Z) : ℝ := if v = z then 1 else 0
  let law := H.windowLaw select
  have hmul :
      law.expect (fun w => f (w i) * FinDist.avg g w) =
        (∑ j : Fin M, law.expect (fun w => f (w i) * g (w j))) / (M : ℝ) := by
    have heq (w : Fin M → Z) : f (w i) * FinDist.avg g w =
        (∑ j : Fin M, f (w i) * g (w j)) / M := by
      rw [FinDist.avg, ← mul_div_assoc, Finset.mul_sum]
    simp only [heq, div_eq_inv_mul, expect_const_mul, expect_finset_sum]
  have hf : H.marginal.expect f = H.marginal.prob r := expect_address_indicator H.marginal r
  have hg : H.marginal.expect g = H.marginal.prob z := expect_address_indicator H.marginal z
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  change H.marginal.prob r * (law.expect (fun w => f (w i) * FinDist.avg g w) /
    H.marginal.prob r - H.marginal.prob z) = H.windowCovarianceRow select i f g / (M : ℝ)
  rw [mul_sub, mul_div_cancel₀ _ hr, hmul]
  simp only [windowCovarianceRow, windowCrossCovariance, hf, hg, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hM']
  rfl

/-- For one observed reference value, its mass times the absolute frequency
drift is bounded by the repetition scale times the geometric mean of the
reference and target masses. Zero-probability reference values contribute zero. -/
theorem reference_frequency_weighted_drift_le {scales : List ℕ} [Nonempty Z]
    (H : HierarchicalSamples A Z scales) (i₀ : Fin scales.prod) {cycles M : ℕ}
    (hM : 0 < M) (select : Fin M ↪ Fin cycles × Fin scales.prod) (i : Fin M) (r z : Z) :
    H.marginal.prob r * |H.referenceFrequency select i r z - H.marginal.prob z| ≤
      H.repetitionNumber i₀ * Real.sqrt (H.marginal.prob r * H.marginal.prob z) / M := by
  by_cases hr : H.marginal.prob r = 0
  · simp [hr]
  · calc
      _ = |H.marginal.prob r * (H.referenceFrequency select i r z - H.marginal.prob z)| := by
        rw [abs_mul, abs_of_nonneg (H.marginal.nonneg r)]
      _ = |H.windowCovarianceRow select i (fun v => if v = r then 1 else 0)
          (fun v => if v = z then 1 else 0)| / (M : ℝ) := by
        rw [H.reference_frequency_drift_eq hM select i r z hr, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ))]
      _ ≤ _ := div_le_div_of_nonneg_right (H.window_indicator_covariance_row_le i₀ select i r z)
        (Nat.cast_nonneg M)

/-- Eq. (72) of C.6 for the actual observed reference sample of a selected
window. The maximum is over all possible address values, on the same record. -/
theorem reference_mean_max_drift_le {scales : List ℕ} [Nonempty Z]
    (H : HierarchicalSamples A Z scales) (i₀ : Fin scales.prod) {cycles M : ℕ}
    (hM : 0 < M) (select : Fin M ↪ Fin cycles × Fin scales.prod) (i : Fin M)
    {pmax : ℝ} (hpmax : 0 ≤ pmax) (hp : ∀ z : Z, H.marginal.prob z ≤ pmax) :
    H.marginal.expect (fun r => Finset.univ.sup' Finset.univ_nonempty
      (fun z => |H.referenceFrequency select i r z - H.marginal.prob z|)) ≤
        H.repetitionNumber i₀ / (M : ℝ) * Real.sqrt (pmax * Fintype.card Z) := by
  let p := H.marginal
  let R := H.repetitionNumber i₀
  have hR : 0 ≤ R := H.repetition_number_nonneg i₀
  have hpoint (r : Z) : p.prob r * Finset.univ.sup' Finset.univ_nonempty
      (fun z => |H.referenceFrequency select i r z - p.prob z|) ≤
        (R / (M : ℝ) * Real.sqrt pmax) * Real.sqrt (p.prob r) := by
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun z => |H.referenceFrequency select i r z - p.prob z|)
    rw [hz]
    calc
      _ ≤ R * Real.sqrt (p.prob r * p.prob z) / M := H.reference_frequency_weighted_drift_le i₀ hM select i r z
      _ ≤ R * Real.sqrt (p.prob r * pmax) / M := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left (hp z) (p.nonneg r))) hR
      _ = _ := by rw [Real.sqrt_mul (p.nonneg r)]; ring
  have hsqrt : (∑ r, Real.sqrt (p.prob r)) ≤ Real.sqrt (Fintype.card Z : ℝ) := by
    simpa only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, p.sum_one] using Real.sum_sqrt_mul_sqrt_le (f := fun _ : Z => (1 : ℝ))
        (g := p.prob) Finset.univ (fun _ => zero_le_one) p.nonneg
  calc
    _ ≤ ∑ r, (R / (M : ℝ) * Real.sqrt pmax) * Real.sqrt (p.prob r) :=
      Finset.sum_le_sum fun r _ => hpoint r
    _ ≤ (R / (M : ℝ) * Real.sqrt pmax) * Real.sqrt (Fintype.card Z : ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.sqrt_mul hpmax]


/-- The uniform-marginal specialization used by the vector state sketch. -/
theorem reference_mean_max_uniform_drift_le {scales : List ℕ} [Nonempty Z]
    (H : HierarchicalSamples A Z scales) (i₀ : Fin scales.prod) {cycles M : ℕ}
    (hM : 0 < M) (select : Fin M ↪ Fin cycles × Fin scales.prod) (i : Fin M)
    (hp : ∀ z : Z, H.marginal.prob z = (Fintype.card Z : ℝ)⁻¹) :
    H.marginal.expect (fun r => Finset.univ.sup' Finset.univ_nonempty
      (fun z => |H.referenceFrequency select i r z - H.marginal.prob z|)) ≤
        H.repetitionNumber i₀ / (M : ℝ) := by
  have hN : (Fintype.card Z : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h := H.reference_mean_max_drift_le i₀ hM select i
    (pmax := (Fintype.card Z : ℝ)⁻¹) (by positivity) (fun z => (hp z).le)
  rwa [inv_mul_cancel₀ hN, Real.sqrt_one, mul_one] at h


end HierarchicalSamples

end
end
end QuantumMachineLearning.Papers.MassiveData26
