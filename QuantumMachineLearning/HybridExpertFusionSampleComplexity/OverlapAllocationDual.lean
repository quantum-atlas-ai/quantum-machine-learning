module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapAllocationLower
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Upper certificates for overlapping expert allocations

A separable saturated profile admits supporting lines. Row prices majorize
the available block slopes. Their dual value bounds all supported allocations;
column contact and equality on every occupied edge certify an optimizer.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- The saturated column value at the normalized block capacity threshold. -/
@[expose] public noncomputable def columnProfile (threshold mass : ℝ) : ℝ :=
  min mass (Real.sqrt (mass * threshold))

/-- Intercept of a line majorizing the normalized profile, per unit threshold. -/
@[expose] public noncomputable def overlapIntercept (slope : ℝ) : ℝ :=
  if slope < 1 / 2 then 1 / (4 * slope) else 1 - slope

/-- A column below its capacity threshold contributes its full mass. -/
private theorem columnProfile_of_le {threshold mass : ℝ} (hm : 0 ≤ mass)
    (hmt : mass ≤ threshold) : columnProfile threshold mass = mass := by
  apply min_eq_left
  apply (Real.le_sqrt hm (mul_nonneg hm (hm.trans hmt))).2
  simpa only [pow_two] using mul_le_mul_of_nonneg_left hmt hm

/-- A column above its threshold contributes the square-root term. -/
private theorem columnProfile_of_ge {threshold mass : ℝ} (hm : 0 ≤ mass)
    (htm : threshold ≤ mass) : columnProfile threshold mass = Real.sqrt (mass * threshold) := by
  apply min_eq_right
  apply (Real.sqrt_le_left hm).2
  simpa only [pow_two] using mul_le_mul_of_nonneg_left htm hm

/-- Each allowed positive slope gives a global affine upper bound on the column profile. -/
public theorem columnProfile_le_affine {threshold mass slope : ℝ} (ht : 0 ≤ threshold)
    (hm : 0 ≤ mass) (hc : 0 < slope) (hc1 : slope ≤ 1) :
    columnProfile threshold mass ≤ slope * mass + threshold * overlapIntercept slope := by
  unfold overlapIntercept
  split
  · let u := Real.sqrt mass
    let v := Real.sqrt threshold
    have hyoung : u * v ≤ slope * u ^ 2 + v ^ 2 / (4 * slope) := by
      have hfour : 0 < 4 * slope := mul_pos (by norm_num) hc
      have h : (u * v - slope * u ^ 2) * (4 * slope) ≤ v ^ 2 := by
        nlinarith only [sq_nonneg (2 * slope * u - v)]
      linarith only [(le_div_iff₀ hfour).2 h]
    calc
      columnProfile threshold mass ≤ Real.sqrt (mass * threshold) := min_le_right _ _
      _ = u * v := Real.sqrt_mul hm threshold
      _ ≤ slope * u ^ 2 + v ^ 2 / (4 * slope) := hyoung
      _ = _ := by
        simp only [u, v, Real.sq_sqrt hm, Real.sq_sqrt ht, mul_one_div]
  next hc2 =>
    by_cases hmt : mass ≤ threshold
    · rw [columnProfile_of_le hm hmt]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hmt)]
    · have htm : threshold ≤ mass := le_of_not_ge hmt
      have ham : Real.sqrt (mass * threshold) ≤ (mass + threshold) / 2 := by
        apply (Real.sqrt_le_left (by positivity)).2
        nlinarith only [sq_nonneg (mass - threshold)]
      rw [columnProfile_of_ge hm htm]
      exact ham.trans (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_gt hc2)) (sub_nonneg.mpr htm)])

/-- The canonical slope is one in the saturated branch and the tangent slope
of the square root in the exposed branch. -/
@[expose] public noncomputable def overlapSlope (threshold mass : ℝ) : ℝ :=
  if mass ≤ threshold then 1 else Real.sqrt (threshold / mass) / 2

/-- At each column's own mass, the canonical slope makes the affine bound tight. -/
public theorem overlapSlope_contact {threshold mass : ℝ} (ht : 0 < threshold) (hm : 0 ≤ mass) :
    0 < overlapSlope threshold mass ∧ overlapSlope threshold mass ≤ 1 ∧
      columnProfile threshold mass =
        overlapSlope threshold mass * mass + threshold * overlapIntercept (overlapSlope threshold mass) := by
  unfold overlapSlope
  split
  next h =>
    rw [columnProfile_of_le hm h]
    norm_num [overlapIntercept]
  next h =>
    have htm : threshold < mass := lt_of_not_ge h
    have hm' : 0 < mass := ht.trans htm
    let q := Real.sqrt (threshold / mass)
    have hq0 : 0 < q := Real.sqrt_pos.2 (div_pos ht hm')
    have hq1 : q < 1 := by
      apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2
      simpa only [one_pow] using (div_lt_one hm').2 htm
    have hq2 : q ^ 2 = threshold / mass := Real.sq_sqrt (div_nonneg ht.le hm)
    have heq : threshold = q ^ 2 * mass := (div_eq_iff hm'.ne').1 hq2.symm
    have hsqrt : Real.sqrt (mass * threshold) = q * mass := by
      apply (Real.sqrt_eq_iff_eq_sq (mul_nonneg hm ht.le) (mul_nonneg hq0.le hm)).2
      rw [heq]
      ring
    change 0 < q / 2 ∧ q / 2 ≤ 1 ∧
      columnProfile threshold mass = q / 2 * mass + threshold * overlapIntercept (q / 2)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [columnProfile_of_ge hm htm.le, hsqrt, overlapIntercept, ite_eq_left (by linarith), heq]
    field_simp [hq0.ne']
    ring

variable {J G : Type} [Fintype J] [Fintype G]
variable {p : FinDist J} {incident : J → G → Prop}

/-- The normalized overlap objective of one feasible allocation. -/
@[expose] public noncomputable def overlapAllocationValue (threshold : G → ℝ)
    (w : SupportedAllocation p incident) : ℝ :=
  ∑ g, columnProfile (threshold g) ((allocatedBlockLaw w).prob g)

/-- Block slopes and majorizing row prices give this common upper value. -/
@[expose] public noncomputable def overlapDualValue (p : FinDist J)
    (threshold slope : G → ℝ) (price : J → ℝ) : ℝ :=
  (∑ j, p.prob j * price j) + ∑ g, threshold g * overlapIntercept (slope g)

/-- The block slope ledger equals the row-weight ledger, without an incidence assumption. -/
private theorem overlap_linear_ledger (w : SupportedAllocation p incident)
    (slope : G → ℝ) :
    (∑ g, slope g * (allocatedBlockLaw w).prob g) =
      ∑ j, ∑ g, w.weight j g * slope g := by
  simp only [allocatedBlockLaw, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_comm (slope _)]

/-- The computed dual value bounds the capacity of every feasible assignment on the graph. -/
public theorem overlapAllocationValue_le_dual (threshold slope : G → ℝ) (price : J → ℝ)
    (ht : ∀ g, 0 ≤ threshold g) (hc : ∀ g, 0 < slope g ∧ slope g ≤ 1)
    (hmajor : ∀ j g, incident j g → slope g ≤ price j)
    (w : SupportedAllocation p incident) :
    overlapAllocationValue threshold w ≤ overlapDualValue p threshold slope price := by
  calc
    _ ≤ ∑ g, (slope g * (allocatedBlockLaw w).prob g +
        threshold g * overlapIntercept (slope g)) := Finset.sum_le_sum
          (fun g _ => columnProfile_le_affine (ht g) ((allocatedBlockLaw w).nonneg g)
            (hc g).1 (hc g).2)
    _ = (∑ j, ∑ g, w.weight j g * slope g) +
        ∑ g, threshold g * overlapIntercept (slope g) := by
          rw [Finset.sum_add_distrib, overlap_linear_ledger]
    _ ≤ _ := by
      unfold overlapDualValue
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro j _
      rw [← w.row_sum j, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro g _
      rcases eq_or_lt_of_le (w.nonneg j g) with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hmajor j g (w.support j g h)) h.le

/-- Column and row contact make the upper certificate exact for this allocation. -/
public theorem overlapAllocationValue_eq_dual (threshold slope : G → ℝ) (price : J → ℝ)
    (w : SupportedAllocation p incident)
    (hcolumns : ∀ g, columnProfile (threshold g) ((allocatedBlockLaw w).prob g) =
      slope g * (allocatedBlockLaw w).prob g + threshold g * overlapIntercept (slope g))
    (hcontact : ∀ j g, 0 < w.weight j g → slope g = price j) :
    overlapAllocationValue threshold w = overlapDualValue p threshold slope price := by
  unfold overlapAllocationValue overlapDualValue
  simp_rw [hcolumns]
  rw [Finset.sum_add_distrib, overlap_linear_ledger]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← w.row_sum j, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g _
  rcases eq_or_lt_of_le (w.nonneg j g) with h | h
  · simp [← h]
  · rw [hcontact j g h]

/-- Canonical column slopes and tight row prices certify a globally maximizing allocation. -/
public theorem overlapAllocation_optimal_of_prices (threshold : G → ℝ) (price : J → ℝ)
    (ht : ∀ g, 0 < threshold g) (w : SupportedAllocation p incident)
    (hmajor : ∀ j g, incident j g →
      overlapSlope (threshold g) ((allocatedBlockLaw w).prob g) ≤ price j)
    (hcontact : ∀ j g, 0 < w.weight j g →
      overlapSlope (threshold g) ((allocatedBlockLaw w).prob g) = price j) :
    ∀ v : SupportedAllocation p incident,
      overlapAllocationValue threshold v ≤ overlapAllocationValue threshold w := by
  let slope := fun g => overlapSlope (threshold g) ((allocatedBlockLaw w).prob g)
  have hs g := overlapSlope_contact (ht g) ((allocatedBlockLaw w).nonneg g)
  intro v
  have hupper := overlapAllocationValue_le_dual threshold slope price
    (fun g => (ht g).le) (fun g => ⟨(hs g).1, (hs g).2.1⟩) hmajor v
  exact hupper.trans_eq (overlapAllocationValue_eq_dual threshold slope price
    w (fun g => (hs g).2.2) hcontact).symm


/-- The supporting slope decreases with mass per unit threshold, even across
the kink separating the linear and square-root branches. -/
public theorem overlapSlope_antitone_load {t u a b : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hb : 0 ≤ b) (hload : a / t ≤ b / u) :
    overlapSlope u b ≤ overlapSlope t a := by
  by_cases hsat : a ≤ t
  · change overlapSlope u b ≤ (if a ≤ t then 1 else Real.sqrt (t / a) / 2)
    rw [ite_eq_left hsat]
    exact (overlapSlope_contact hu hb).2.1
  · have h₁ : 1 < a / t := by
      apply (lt_div_iff₀ ht).2
      simpa using lt_of_not_ge hsat
    have h₂ : 1 < b / u := h₁.trans_le hload
    have hunsat : ¬ b ≤ u := by
      intro hh
      have hle : b / u ≤ 1 := (div_le_iff₀ hu).2 (by simpa only [one_mul] using hh)
      exact (not_lt_of_ge hle) h₂
    change (if b ≤ u then 1 else Real.sqrt (u / b) / 2) ≤
      (if a ≤ t then 1 else Real.sqrt (t / a) / 2)
    rw [ite_eq_right hsat, ite_eq_right hunsat]
    have hi := (inv_le_inv₀ (zero_lt_one.trans h₂) (zero_lt_one.trans h₁)).2 hload
    rw [inv_div, inv_div] at hi
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hi) (by norm_num)

/-- If occupied edges use a least-loaded incident block per unit dimension,
the same allocation maximizes the saturated capacity for every sample size. -/
public theorem overlapAllocation_optimal_at_all_sizes (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (hne : ∀ j, ∃ g, incident j g) (w : SupportedAllocation p incident)
    (hload : ∀ j g, 0 < w.weight j g → ∀ h, incident j h →
      (allocatedBlockLaw w).prob g / d g ≤ (allocatedBlockLaw w).prob h / d h)
    (N : ℝ) (hN : 0 < N) (v : SupportedAllocation p incident) :
    overlapAllocationValue (fun g => d g / N) v ≤
      overlapAllocationValue (fun g => d g / N) w := by
  let t := fun g => d g / N
  let slope := fun g => overlapSlope (t g) ((allocatedBlockLaw w).prob g)
  let blocks (j : J) : Finset G := Finset.univ.filter (incident j)
  have hexists (j : J) : (blocks j).Nonempty := by
    obtain ⟨g, hg⟩ := hne j
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩
  let prices := fun j => (blocks j).sup' (hexists j) slope
  have hmember (j : J) (g : G) (hg : incident j g) : g ∈ blocks j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩
  have hmajor (j : J) (g : G) (hg : incident j g) : slope g ≤ prices j :=
    Finset.le_sup' slope (hmember j g hg)
  refine overlapAllocation_optimal_of_prices t prices (fun g => div_pos (hd g) hN)
    w hmajor ?_ v
  intro j g hpositive
  refine le_antisymm (hmajor j g (w.support j g hpositive)) ?_
  apply Finset.sup'_le _ _
  intro h hh
  have hh' : incident j h := (Finset.mem_filter.mp hh).2
  have hscaled (k : G) :
      (allocatedBlockLaw w).prob k / t k = (allocatedBlockLaw w).prob k / d k * N := by
    dsimp [t]
    rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  apply overlapSlope_antitone_load (div_pos (hd g) hN) (div_pos (hd h) hN)
    ((allocatedBlockLaw w).nonneg h)
  rw [hscaled g, hscaled h]
  exact mul_le_mul_of_nonneg_right (hload j g hpositive h hh') hN.le


end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
