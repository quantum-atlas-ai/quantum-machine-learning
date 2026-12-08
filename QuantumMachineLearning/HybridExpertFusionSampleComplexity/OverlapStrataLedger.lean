module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapQuadratic
public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRoutingUpper
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-!
# Regional load and layer masses of an optimal overlap allocation

Every occupied edge uses a block of minimum normalized load at its regional
endpoint. Thresholding that common load preserves the exact mass of each layer.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity

open IndependentCount FixedRouting

/-- The row minimum is attained and equals the load of every positively charged column. -/
public theorem exists_allocation_region_loads {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop}
    (w : SupportedAllocation p incident) (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (hne : ∀ j, ∃ g, incident j g)
    (hop : ∀ v : SupportedAllocation p incident,
      overlapQuadraticEnergy d w ≤ overlapQuadraticEnergy d v) :
    ∃ load : J → ℝ,
      (∀ j, 0 ≤ load j) ∧
      (∀ j g, incident j g → load j ≤ (allocatedBlockLaw w).prob g / d g) ∧
      (∀ j g, 0 < w.weight j g → load j = (allocatedBlockLaw w).prob g / d g) := by
  let blocks (j : J) := Finset.univ.filter (incident j)
  let col (g : G) := (allocatedBlockLaw w).prob g / d g
  have hnonempty (j : J) : (blocks j).Nonempty := by
    obtain ⟨g, hg⟩ := hne j
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg⟩⟩
  have hchoose (j : J) : ∃ g ∈ blocks j, ∀ k ∈ blocks j, col g ≤ col k :=
    (blocks j).exists_min_image col (hnonempty j)
  choose g hg hmin using hchoose
  have hadj (j : J) : incident j (g j) := (Finset.mem_filter.mp (hg j)).2
  have hmem (j : J) (k : G) (hk : incident j k) : k ∈ blocks j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  refine ⟨fun j => col (g j), fun j => div_nonneg ((allocatedBlockLaw w).nonneg _) (hd _).le,
    fun j k hk => hmin j k (hmem j k hk), ?_⟩
  intro j k hk
  exact le_antisymm (hmin j k (hmem j k (w.support j k hk)))
    (leastLoad_of_min_overlapQuadraticEnergy d hd w hop j k hk (g j) (hadj j))

/-- A matching classification of positively occupied edges preserves every row and column bucket mass. -/
public theorem allocation_layer_mass_eq {J G C : Type} [Fintype J] [Fintype G] [DecidableEq C]
    {p : FinDist J} {incident : J → G → Prop}
    (w : SupportedAllocation p incident) (row : J → C) (column : G → C)
    (hsame : ∀ j g, 0 < w.weight j g → row j = column g) (i : C) :
    (∑ j, if row j = i then p.prob j else 0) =
      ∑ g, if column g = i then (allocatedBlockLaw w).prob g else 0 := by
  have hentry (j : J) (g : G) :
      (if row j = i then w.weight j g else 0) =
        (if column g = i then w.weight j g else 0) := by
    by_cases hpos : 0 < w.weight j g
    · rw [hsame j g hpos]
    · simp only [le_antisymm (le_of_not_gt hpos) (w.nonneg j g), ite_self]
  calc
    _ = ∑ j, ∑ g, if row j = i then w.weight j g else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : row j = i <;> simp [h, w.row_sum]
    _ = ∑ g, ∑ j, if column g = i then w.weight j g else 0 := by
      simp_rw [hentry]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : column g = i <;> simp [h, allocatedBlockLaw]

/-- The distribution of the routed region induced by the actual observation law. -/
@[expose] public noncomputable def routedRegionLaw {X J : Type} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FinDist X) (route : X → J) : FinDist J where
  prob := regionMass p route
  nonneg j := by
    unfold regionMass FinDist.expect
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (p.nonneg x) (ite_nonneg zero_le_one le_rfl)
  sum_one := by
    unfold regionMass FinDist.expect
    rw [Finset.sum_comm]
    calc
      _ = ∑ x, p.prob x * (∑ j : J, if route x = j then (1 : ℝ) else 0) := by
        simp only [Finset.mul_sum]
      _ = _ := by simpa using p.sum_one

/-- Coarsening an actual route groups the marginal probabilities of exactly its preimage regions. -/
public theorem regionMass_composed {X J C : Type} [Fintype X] [Fintype J]
    [DecidableEq J] [DecidableEq C] (p : FinDist X) (route : X → J) (bucket : J → C) (i : C) :
    regionMass p (bucket ∘ route) i =
      ∑ j, if bucket j = i then (routedRegionLaw p route).prob j else 0 := by
  unfold regionMass FinDist.expect
  calc
    _ = ∑ x, ∑ j : J,
        if route x = j then (if bucket j = i then p.prob x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : bucket (route x) = i <;> simp [h]
    _ = ∑ j : J, ∑ x,
        if route x = j then (if bucket j = i then p.prob x else 0) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change (∑ x, if route x = j then (if bucket j = i then p.prob x else 0) else 0) =
        if bucket j = i then regionMass p route j else 0
      by_cases h : bucket j = i <;>
        simp [h, regionMass, FinDist.expect, mul_ite]

/-- Every positive unsaturated ratio lies in one of the geometric bands. -/
public theorem exists_overlap_geometric_band {q r : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hr : 0 < r) (hr' : r < 1) :
    ∃ i : ℕ, q ^ (4 * (i + 1)) ≤ r ∧ r < q ^ (4 * i) := by
  have hq4 : q ^ 4 < 1 := by
    exact pow_lt_one₀ hq.le hq' (by norm_num)
  have hex : ∃ n : ℕ, q ^ (4 * n) ≤ r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hq4
    exact ⟨n, by simpa only [pow_mul] using hn.le⟩
  have hne : Nat.find hex ≠ 0 := by
    intro hzero
    have hh := Nat.find_spec hex
    rw [hzero, Nat.mul_zero, pow_zero] at hh
    exact (not_lt_of_ge hh) hr'
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hs := Nat.find_spec hex
  rw [hi] at hs
  exact ⟨i, hs, lt_of_not_ge (Nat.find_min hex (by rw [hi]; exact Nat.lt_succ_self _))⟩

/-- Moving to a smaller positive ratio can only increase its geometric band index. -/
public theorem overlap_geometric_band_antitone {q r s : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {i j : ℕ} (hi : q ^ (4 * (i + 1)) ≤ r)
    (hj : s < q ^ (4 * j)) (hrs : r ≤ s) : j ≤ i := by
  by_contra! h
  have hidx : 4 * (i + 1) ≤ 4 * j := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h)
  have hp := pow_le_pow_of_le_one hq hq' hidx
  exact not_lt_of_ge (hp.trans (hi.trans hrs)) hj

/-- Classify a normalized load at most one as saturated; any larger load
has a positive reciprocal in a geometric band. -/
private noncomputable def loadBand {q : ℝ} (hq : 0 < q) (hq' : q < 1) (a : ℝ) : Option ℕ :=
  if ha : 1 < a then
    some (Classical.choose (exists_overlap_geometric_band hq hq'
      (inv_pos.mpr (zero_lt_one.trans ha)) (inv_lt_one_of_one_lt₀ ha)))
  else none

/-- The chosen band and its two endpoint inequalities are consistent with the load. -/
private theorem loadBand_spec {q : ℝ} (hq : 0 < q) (hq' : q < 1) (a : ℝ) :
    (loadBand hq hq' a = none ↔ a ≤ 1) ∧
    ∀ i, loadBand hq hq' a = some i →
      1 < a ∧ q ^ (4 * (i + 1)) ≤ a⁻¹ ∧ a⁻¹ < q ^ (4 * i) := by
  by_cases ha : 1 < a
  · simp only [loadBand, dite_eq_left ha]
    refine ⟨by simp [not_le_of_gt ha], ?_⟩
    intro i hi
    cases hi
    exact ⟨ha, Classical.choose_spec (exists_overlap_geometric_band hq hq'
      (inv_pos.mpr (zero_lt_one.trans ha)) (inv_lt_one_of_one_lt₀ ha))⟩
  · simp [loadBand, ha, le_of_not_gt ha]

/-- Lift bounded natural labels without changing their saturated option. -/
private def boundedBand (L : ℕ) (v : Option ℕ) (hv : v.getD 0 < L) : Option (Fin L) :=
  match v with
  | none => none
  | some i => some ⟨i, hv⟩

/-- The lift forgets back to the original layer index. -/
private theorem boundedBand_map (L : ℕ) (v : Option ℕ) (hv : v.getD 0 < L) :
    (boundedBand L v hv).map Fin.val = v := by cases v <;> rfl

/-- The optimizer induces a finite stratification with exact occupied-edge levels
and nested access to blocks at or beyond the row's unsaturated level. -/
public theorem exists_balanced_stratification {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop}
    (w : SupportedAllocation p incident) (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (hne : ∀ j, ∃ g, incident j g)
    (hop : ∀ v : SupportedAllocation p incident,
      overlapQuadraticEnergy d w ≤ overlapQuadraticEnergy d v)
    (N : ℝ) (hN : 0 < N) {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∃ (L : ℕ) (row : J → Option (Fin L)) (column : G → Option (Fin L)),
      (∀ j g, 0 < w.weight j g → row j = column g) ∧
      (∀ g, column g = none ↔ N * ((allocatedBlockLaw w).prob g / d g) ≤ 1) ∧
      (∀ g i, column g = some i →
        1 < N * ((allocatedBlockLaw w).prob g / d g) ∧
          q ^ (4 * ((i : ℕ) + 1)) ≤ (N * ((allocatedBlockLaw w).prob g / d g))⁻¹ ∧
          (N * ((allocatedBlockLaw w).prob g / d g))⁻¹ < q ^ (4 * (i : ℕ))) ∧
      (∀ j g i, row j = some i → incident j g → ∃ k, column g = some k ∧ i ≤ k) := by
  obtain ⟨load, _, hle, heq⟩ := exists_allocation_region_loads w d hd hne hop
  let cr (g : G) := N * ((allocatedBlockLaw w).prob g / d g)
  let rr (j : J) := N * load j
  let b := loadBand hq hq'
  let rmax := Finset.univ.sup fun j : J => (b (rr j)).getD 0
  let cmax := Finset.univ.sup fun g : G => (b (cr g)).getD 0
  let L := max rmax cmax + 1
  have hrbound (j : J) : (b (rr j)).getD 0 < L := Nat.lt_succ_of_le
    ((Finset.le_sup (f := fun j : J => (b (rr j)).getD 0) (Finset.mem_univ j)).trans (le_max_left _ _))
  have hcbound (g : G) : (b (cr g)).getD 0 < L := Nat.lt_succ_of_le
    ((Finset.le_sup (f := fun g : G => (b (cr g)).getD 0) (Finset.mem_univ g)).trans (le_max_right _ _))
  let row (j : J) := boundedBand L (b (rr j)) (hrbound j)
  let column (g : G) := boundedBand L (b (cr g)) (hcbound g)
  have hrmap (j : J) : (row j).map Fin.val = loadBand hq hq' (rr j) := boundedBand_map _ _ _
  have hcmap (g : G) : (column g).map Fin.val = loadBand hq hq' (cr g) := boundedBand_map _ _ _
  have hinj : Function.Injective (Option.map (Fin.val : Fin L → ℕ)) :=
    Option.map_injective Fin.val_injective
  refine ⟨L, row, column, ?_, ?_, ?_, ?_⟩
  · intro j g hw
    apply hinj
    rw [hrmap, hcmap, show rr j = cr g from congrArg (fun x => N * x) (heq j g hw)]
  · intro g
    constructor
    · intro h
      apply (loadBand_spec hq hq' (cr g)).1.mp
      simpa only [h, Option.map_none] using (hcmap g).symm
    · intro h
      apply hinj
      simpa only [hcmap, Option.map_none] using (loadBand_spec hq hq' (cr g)).1.mpr h
  · intro g i h
    exact (loadBand_spec hq hq' (cr g)).2 i
      (by simpa only [h, Option.map_some] using (hcmap g).symm)
  · intro j g i hi hg
    have hr := (loadBand_spec hq hq' (rr j)).2 i
      (by simpa only [hi, Option.map_some] using (hrmap j).symm)
    have hrle : rr j ≤ cr g := mul_le_mul_of_nonneg_left (hle j g hg) hN.le
    cases hc : column g with
    | none =>
      have hnone : loadBand hq hq' (cr g) = none := by
        simpa only [hc, Option.map_none] using (hcmap g).symm
      exact ((not_lt_of_ge (hrle.trans ((loadBand_spec hq hq' (cr g)).1.mp hnone))) hr.1).elim
    | some k =>
      have hcol := (loadBand_spec hq hq' (cr g)).2 k
        (by simpa only [hc, Option.map_some] using (hcmap g).symm)
      refine ⟨k, rfl, ?_⟩
      exact overlap_geometric_band_antitone hq.le hq'.le hcol.2.1 hr.2.2
        ((inv_le_inv₀ (zero_lt_one.trans hcol.1) (zero_lt_one.trans hr.1)).2 hrle)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity
