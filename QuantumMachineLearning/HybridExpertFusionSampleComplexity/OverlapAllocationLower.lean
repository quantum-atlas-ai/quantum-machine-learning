module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.RegionalSignLower
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Attaining a feasible overlap allocation

Rows carry router-region mass and columns carry shared parameter mass. Inputs
retain both the routed region and the selected parameter address.

-/

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount

/-- A mass allocation that preserves the region distribution and uses only incident blocks. -/
public structure SupportedAllocation {J G : Type} [Fintype J] [Fintype G]
    (p : FinDist J) (incident : J → G → Prop) where
  weight : J → G → ℝ
  nonneg : ∀ j g, 0 ≤ weight j g
  row_sum : ∀ j, (∑ g, weight j g) = p.prob j
  support : ∀ j g, 0 < weight j g → incident j g

/-- The total mass reaching each block from its incident regions. -/
@[expose] public noncomputable def allocatedBlockLaw {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop} (w : SupportedAllocation p incident) :
    FinDist G where
  prob g := ∑ j, w.weight j g
  nonneg g := Finset.sum_nonneg fun j _ => w.nonneg j g
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [w.row_sum]
    exact p.sum_one

/-- The input law retains the routed region and samples an address of its allocated block. -/
@[expose] public noncomputable def allocatedInputLaw {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop} (w : SupportedAllocation p incident)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) : FinDist (J × (Σ g, Fin (d g))) where
  prob z := w.weight z.1 z.2.1 / (d z.2.1 : ℝ)
  nonneg z := div_nonneg (w.nonneg _ _) (Nat.cast_nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type, ← p.sum_one]
    apply Finset.sum_congr rfl
    intro j _
    rw [Fintype.sum_sigma, ← w.row_sum j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro g _
    have hd' : (d g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd g).ne'
    field_simp

/-- Positive-probability inputs use only the blocks available to their routed region. -/
public theorem allocatedInputLaw_support {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop} (w : SupportedAllocation p incident)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) (z : J × (Σ g, Fin (d g)))
    (hz : 0 < (allocatedInputLaw w d hd).prob z) : incident z.1 z.2.1 := by
  apply w.support
  have hd' : 0 < (d z.2.1 : ℝ) := Nat.cast_pos.mpr (hd _)
  exact (div_pos_iff_of_pos_right hd').mp hz

/-- The routed marginal of the constructed input law is the prescribed regional law. -/
public theorem allocatedInputLaw_regionMass {J G : Type} [Fintype J] [Fintype G]
    [DecidableEq J] {p : FinDist J} {incident : J → G → Prop}
    (w : SupportedAllocation p incident) (d : G → ℕ) (hd : ∀ g, 0 < d g) (j : J) :
    addressMass (allocatedInputLaw w d hd) Prod.fst j = p.prob j := by
  unfold addressMass
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [allocatedInputLaw, ite_true]
    rw [Fintype.sum_sigma, ← w.row_sum j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro g _
    have hd' : (d g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hd g).ne'
    field_simp
  · intro j' _ hj
    simp [hj]
  · simp

/-- Coalescing the repeated address gives the column mass divided by its capacity. -/
public theorem allocatedInputLaw_addressMass {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop} (w : SupportedAllocation p incident)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) (a : Σ g, Fin (d g)) :
    addressMass (allocatedInputLaw w d hd) Prod.snd a =
      (allocatedBlockLaw w).prob a.1 / (d a.1 : ℝ) := by
  unfold addressMass
  rw [Fintype.sum_prod_type]
  simp [allocatedInputLaw, allocatedBlockLaw, Finset.sum_div]

/-- The saturation profile of this shared-address law depends only on the column masses. -/
public theorem saturationProfile_allocatedInputLaw {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop} (w : SupportedAllocation p incident)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) {n : ℕ} (hn : 0 < n) :
    saturationProfile (allocatedInputLaw w d hd) Prod.snd n =
      ∑ g, min ((allocatedBlockLaw w).prob g)
        (Real.sqrt ((allocatedBlockLaw w).prob g * (d g : ℝ) / (n : ℝ))) := by
  rw [← saturationProfile_regionalLaw (allocatedBlockLaw w) d hd hn]
  unfold saturationProfile
  have hregional (a : Σ g, Fin (d g)) :
      addressMass (regionalLaw (allocatedBlockLaw w) d hd) id a =
        (allocatedBlockLaw w).prob a.1 / (d a.1 : ℝ) := by
    simp [addressMass, id, regionalLaw]
  simp_rw [hregional, allocatedInputLaw_addressMass]

/-- Each feasible allocation attains its own saturation profile at constant probability. -/
public theorem allocation_attainable_gap_lower {J G : Type} [Fintype J] [Fintype G]
    {p : FinDist J} {incident : J → G → Prop} (w : SupportedAllocation p incident)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / 20 ≤ (fairLabelLaw (allocatedInputLaw w d hd)).probEvent
      (fun s : Fin n → (J × (Σ g, Fin (d g))) × Bool =>
        (∑ g, min ((allocatedBlockLaw w).prob g)
            (Real.sqrt ((allocatedBlockLaw w).prob g * (d g : ℝ) / (n : ℝ)))) / 8 ≤
          sampleGap Prod.snd (fun _ => true) s) := by
  have h := saturationProfile_prob_lower (allocatedInputLaw w d hd) hn Prod.snd (fun _ => true)
  rw [saturationProfile_allocatedInputLaw w d hd hn] at h
  exact h

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
