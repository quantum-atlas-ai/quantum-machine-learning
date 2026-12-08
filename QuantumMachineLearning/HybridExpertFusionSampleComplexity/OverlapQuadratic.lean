module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapAllocationDual
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic selection of the full fusion capacity curve

The regional allocation polytope is compact. A transfer within one region
shows that a quadratic minimizer uses only its least-loaded available blocks.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

variable {J G : Type} [Fintype J] [Fintype G]
variable {p : FinDist J} {incident : J → G → Prop}

/-- The weighted quadratic energy associated with the column masses. -/
@[expose] public noncomputable def overlapQuadraticEnergy (d : G → ℝ)
    (w : SupportedAllocation p incident) : ℝ :=
  ∑ g, (allocatedBlockLaw w).prob g ^ 2 / d g

/-- An allocation exists when each region has an available block. -/
private noncomputable def initialAllocation (hne : ∀ j, ∃ g, incident j g) :
    SupportedAllocation p incident where
  weight j g := if g = Classical.choose (hne j) then p.prob j else 0
  nonneg j g := by split <;> simp [p.nonneg]
  row_sum j := by simp
  support j g hg := by
    split at hg
    next h => exact h ▸ Classical.choose_spec (hne j)
    next => exact (lt_irrefl 0 hg).elim

/-- The set of feasible matrices, with exact margins and forbidden entries fixed to zero. -/
private def allocationPolytope (p : FinDist J) (incident : J → G → Prop) :
    Set (J → G → ℝ) :=
  (⋂ (j : J) (g : G), {a | a j g ∈ Set.Icc 0 1}) ∩
    (⋂ j : J, {a | (∑ g, a j g) = p.prob j}) ∩
    (⋂ (j : J) (g : G) (_h : ¬incident j g), {a | a j g = 0})

/-- Every supported allocation belongs to the polytope. -/
private theorem weight_mem_allocationPolytope (w : SupportedAllocation p incident) :
    w.weight ∈ allocationPolytope p incident := by
  refine ⟨⟨?_, Set.mem_iInter.mpr w.row_sum⟩, ?_⟩
  · refine Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun g => ⟨w.nonneg j g, ?_⟩
    calc
      w.weight j g ≤ ∑ k, w.weight j k :=
        Finset.single_le_sum (fun k _ => w.nonneg j k) (Finset.mem_univ g)
      _ = p.prob j := w.row_sum j
      _ ≤ 1 := p.sum_one ▸ Finset.single_le_sum (fun k _ => p.nonneg k) (Finset.mem_univ j)
  · refine Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun g =>
      Set.mem_iInter.mpr fun h => ?_
    exact le_antisymm (le_of_not_gt (fun hpos => h (w.support j g hpos))) (w.nonneg j g)

/-- A point of the polytope gives an allocation with the same entries. -/
private def allocationOfMem {a : J → G → ℝ} (ha : a ∈ allocationPolytope p incident) :
    SupportedAllocation p incident where
  weight := a
  nonneg j g := (Set.mem_iInter.mp (Set.mem_iInter.mp ha.1.1 j) g).1
  row_sum j := Set.mem_iInter.mp ha.1.2 j
  support j g hpos := by
    by_contra h
    have hz := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp ha.2 j) g) h
    exact (ne_of_gt hpos) hz

/-- The finite regional allocation polytope is compact in the matrix product topology. -/
private theorem isCompact_allocationPolytope (p : FinDist J) (incident : J → G → Prop) :
    IsCompact (allocationPolytope p incident) := by
  have hentry (j : J) (g : G) : Continuous fun a : J → G → ℝ => a j g :=
    continuous_apply_apply j g
  have hcube : IsCompact (Set.univ.pi fun _ : J =>
      Set.univ.pi fun _ : G => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hcube.of_isClosed_subset ?_ ?_
  · unfold allocationPolytope
    refine ((isClosed_iInter fun j => isClosed_iInter fun g =>
      isClosed_Icc.preimage (hentry j g)).inter ?_).inter ?_
    · exact isClosed_iInter fun j => isClosed_eq
        (continuous_finsetSum _ fun g _ => hentry j g) continuous_const
    · exact isClosed_iInter fun j => isClosed_iInter fun g => isClosed_iInter fun _ =>
        isClosed_eq (hentry j g) continuous_const
  · intro a ha
    exact Set.mem_pi.mpr fun j _ => Set.mem_pi.mpr fun g _ =>
      Set.mem_iInter.mp (Set.mem_iInter.mp ha.1.1 j) g

/-- The weighted quadratic objective attains a minimum over the supported allocations. -/
public theorem exists_min_overlapQuadraticEnergy (d : G → ℝ) (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : SupportedAllocation p incident,
      ∀ v : SupportedAllocation p incident, overlapQuadraticEnergy d w ≤ overlapQuadraticEnergy d v := by
  let f (a : J → G → ℝ) := ∑ g, (∑ j, a j g) ^ 2 / d g
  have hf : Continuous f := continuous_finsetSum _ fun g _ =>
    ((continuous_finsetSum _ fun j _ => continuous_apply_apply j g).pow 2).div_const _
  obtain ⟨a, ha, hmin⟩ := (isCompact_allocationPolytope p incident).exists_isMinOn
    ⟨_, weight_mem_allocationPolytope (initialAllocation hne)⟩ hf.continuousOn
  exact ⟨allocationOfMem ha, fun v => hmin (weight_mem_allocationPolytope v)⟩

/-- The changes to columns from transferring mass between two available blocks. -/
private noncomputable def transferDelta (g h : G) (e : ℝ) (k : G) : ℝ :=
  (if k = h then e else 0) - (if k = g then e else 0)

/-- One within-row transfer preserves nonnegativity, margins and graph support. -/
private noncomputable def transferAllocation (w : SupportedAllocation p incident)
    (j : J) (g h : G) (e : ℝ) (hgh : g ≠ h) (he : 0 ≤ e)
    (hle : e ≤ w.weight j g) (hh : incident j h) : SupportedAllocation p incident where
  weight i k := w.weight i k + if i = j then transferDelta g h e k else 0
  nonneg i k := by
    by_cases hij : i = j
    · subst i
      by_cases hkg : k = g
      · subst k
        simpa [transferDelta, hgh, sub_eq_add_neg] using sub_nonneg.mpr hle
      · simp only [ite_true, transferDelta, hkg, ite_false, sub_zero]
        exact add_nonneg (w.nonneg _ _) (by split <;> simp [he])
    · simpa [hij] using w.nonneg i k
  row_sum i := by
    rw [Finset.sum_add_distrib, w.row_sum]
    by_cases hij : i = j <;> simp [hij, transferDelta, Finset.sum_sub_distrib]
  support i k hp := by
    by_cases hij : i = j
    · subst i
      by_cases hkh : k = h
      · exact hkh ▸ hh
      · apply w.support
        simp only [ite_true, transferDelta, hkh, ite_false] at hp
        have hd : 0 ≤ (if k = g then e else 0) := by split <;> simp [he]
        linarith only [hp, hd]
    · exact w.support _ _ (by simpa [hij] using hp)

/-- Summing the transfer down the rows produces the stated change in each column. -/
private theorem transferColumn (w : SupportedAllocation p incident)
    (j : J) (g h : G) (e : ℝ) (hgh : g ≠ h) (he : 0 ≤ e)
    (hle : e ≤ w.weight j g) (hh : incident j h) (k : G) :
    (allocatedBlockLaw (transferAllocation w j g h e hgh he hle hh)).prob k =
      (allocatedBlockLaw w).prob k + transferDelta g h e k := by
  change (∑ i, (w.weight i k + if i = j then transferDelta g h e k else 0)) =
    (∑ i, w.weight i k) + transferDelta g h e k
  rw [Finset.sum_add_distrib]
  simp

/-- A weighted quadratic minimizer sends positive mass only to least-loaded incident blocks. -/
public theorem leastLoad_of_min_overlapQuadraticEnergy (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (w : SupportedAllocation p incident)
    (hmin : ∀ v : SupportedAllocation p incident, overlapQuadraticEnergy d w ≤ overlapQuadraticEnergy d v)
    (j : J) (g : G) (hg : 0 < w.weight j g) (h : G) (hh : incident j h) :
    (allocatedBlockLaw w).prob g / d g ≤ (allocatedBlockLaw w).prob h / d h := by
  by_contra! hwrong
  let mass := (allocatedBlockLaw w).prob
  let gap := mass g / d g - mass h / d h
  let cost := 1 / d g + 1 / d h
  have hgap : 0 < gap := sub_pos.mpr hwrong
  have hcost : 0 < cost := add_pos (one_div_pos.mpr (hd g)) (one_div_pos.mpr (hd h))
  have hgh : g ≠ h := by
    intro heq
    subst h
    exact (lt_irrefl _) hwrong
  let e := min (w.weight j g) (gap / cost)
  have he : 0 < e := lt_min hg (div_pos hgap hcost)
  let v := transferAllocation w j g h e hgh he.le (min_le_left _ _) hh
  have hcolumn (k : G) : (allocatedBlockLaw v).prob k = mass k + transferDelta g h e k :=
    transferColumn w j g h e hgh he.le (min_le_left _ _) hh k
  have hdifference (k : G) :
      (allocatedBlockLaw v).prob k ^ 2 / d k - mass k ^ 2 / d k =
        (if k = g then ((mass g - e) ^ 2 - mass g ^ 2) / d g else 0) +
        (if k = h then ((mass h + e) ^ 2 - mass h ^ 2) / d h else 0) := by
    rw [hcolumn]
    by_cases hkg : k = g
    · subst k
      simp [transferDelta, hgh, sub_eq_add_neg, add_div, neg_div]
    by_cases hkh : k = h
    · subst k
      simp [transferDelta, hgh.symm, sub_div]
    simp [transferDelta, hkg, hkh]
  have hchange : overlapQuadraticEnergy d v - overlapQuadraticEnergy d w =
      e * (e * cost - 2 * gap) := by
    change (∑ k, (allocatedBlockLaw v).prob k ^ 2 / d k) -
      (∑ k, mass k ^ 2 / d k) = _
    rw [← Finset.sum_sub_distrib]
    simp_rw [hdifference]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [cost, gap]
    ring
  have hsmall : e * cost ≤ gap := (le_div_iff₀ hcost).mp (min_le_right _ _)
  have hneg : e * cost - 2 * gap < 0 := by linarith only [hsmall, hgap]
  have hnonneg := sub_nonneg.mpr (hmin v)
  rw [hchange] at hnonneg
  exact (not_lt_of_ge hnonneg) (mul_neg_of_pos_of_neg he hneg)

/-- One quadratic minimizer simultaneously maximizes the saturated capacity at every sample size. -/
public theorem exists_overlapQuadratic_optimal_at_all_sizes (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : SupportedAllocation p incident,
      (∀ v : SupportedAllocation p incident, overlapQuadraticEnergy d w ≤ overlapQuadraticEnergy d v) ∧
      ∀ (N : ℝ), 0 < N → ∀ v : SupportedAllocation p incident,
        overlapAllocationValue (fun g => d g / N) v ≤
          overlapAllocationValue (fun g => d g / N) w := by
  obtain ⟨w, hmin⟩ := exists_min_overlapQuadraticEnergy (p := p) d hne
  exact ⟨w, hmin, overlapAllocation_optimal_at_all_sizes d hd hne w
    (leastLoad_of_min_overlapQuadraticEnergy d hd w hmin)⟩

/-- A single distribution with the prescribed routing marginal realizes the
optimized profile with constant probability at every positive sample size. -/
public theorem exists_overlapQuadratic_sharp_law (d : G → ℕ) (hd : ∀ g, 0 < d g)
    (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : SupportedAllocation p incident,
      (∀ j, addressMass (allocatedInputLaw w d hd) Prod.fst j = p.prob j) ∧
      ∀ (n : ℕ), 0 < n → ∀ v : SupportedAllocation p incident,
        (1 : ℝ) / 20 ≤ (fairLabelLaw (allocatedInputLaw w d hd)).probEvent
          (fun s : Fin n → (J × (Σ g, Fin (d g))) × Bool =>
            overlapAllocationValue (fun g => (d g : ℝ) / n) v / 8 ≤
              sampleGap Prod.snd (fun _ => true) s) := by
  obtain ⟨w, _, hopt⟩ := exists_overlapQuadratic_optimal_at_all_sizes (p := p)
    (fun g => (d g : ℝ)) (fun g => Nat.cast_pos.mpr (hd g)) hne
  refine ⟨w, allocatedInputLaw_regionMass w d hd, ?_⟩
  intro n hn v
  let q := fairLabelLaw (allocatedInputLaw w d hd)
  have hopt' := div_le_div_of_nonneg_right (hopt n (Nat.cast_pos.mpr hn) v)
    (show (0 : ℝ) ≤ 8 by norm_num)
  have hw := allocation_attainable_gap_lower w d hd hn
  refine hw.trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, hopt'.trans ?_⟩
    simpa only [overlapAllocationValue, columnProfile, mul_div_assoc] using hs'
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => q.nonneg (s i)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
