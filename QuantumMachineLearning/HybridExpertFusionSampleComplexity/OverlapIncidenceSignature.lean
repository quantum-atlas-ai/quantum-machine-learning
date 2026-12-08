module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.LayeredRoutingUpper
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite overlap signatures from a block incidence graph

An unsaturated stratum can only see columns at its own level or later. Projecting
the global parameters onto those columns gives a genuine finite loss signature.
Its log-cardinality is the sum of the included block entropies.

-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting

open IndependentCount

private def tailBlocks {G : Type} [Fintype G] (level : G → ℕ) (i : ℕ) : Finset G :=
  Finset.univ.filter (fun g => i ≤ level g)

private def layerSignature {G Θ : Type} [Fintype G] {L : ℕ}
    (K : G → Type) (level : G → ℕ) : Option (Fin L) → Type
  | none => Θ
  | some i => (g : tailBlocks level i) → K g.val

@[instance_reducible] private noncomputable def layerSignature_finite
    {G Θ : Type} [Fintype G] [Fintype Θ] {L : ℕ}
    (K : G → Type) [∀ g, Fintype (K g)] (level : G → ℕ) (j : Option (Fin L)) :
    Fintype (layerSignature (Θ := Θ) K level j) := by
  cases j with
  | none => exact inferInstanceAs (Fintype Θ)
  | some i => exact inferInstanceAs (Fintype ((g : tailBlocks level i) → K g.val))

/-- Every layer has at least one signature because the component classes are nonempty. -/
private theorem layerSignature_nonempty {G Θ : Type} [Fintype G] [Nonempty Θ] {L : ℕ}
    (K : G → Type) [∀ g, Nonempty (K g)] (level : G → ℕ) (j : Option (Fin L)) :
    Nonempty (layerSignature (Θ := Θ) K level j) := by
  cases j with
  | none => exact inferInstanceAs (Nonempty Θ)
  | some i => exact inferInstanceAs (Nonempty ((g : tailBlocks level i) → K g.val))

/-- The total capacity of the tail is precisely the sum over its disjoint level buckets. -/
private theorem tailBlocks_weight {G : Type} [Fintype G] {L : ℕ}
    (q : ℝ) (mass : G → ℝ) (level : G → ℕ) (hlevel : ∀ g, level g < L) (i : ℕ) :
    (∑ g ∈ tailBlocks level i, q ^ (4 * level g) * mass g) =
      ∑ k ∈ Finset.range L, q ^ (4 * (i + k)) * overlapBucketMass mass level (i + k) := by
  simp only [tailBlocks, overlapBucketMass, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm (s := Finset.range L)]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hi : i ≤ level g
  · let k := level g - i
    have hk : k ∈ Finset.range L :=
      Finset.mem_range.mpr ((Nat.sub_le (level g) i).trans_lt (hlevel g))
    have hstep : i + k = level g := by dsimp [k]; omega
    rw [ite_eq_left hi, Finset.sum_eq_single k]
    · simp [hstep]
    · intro a _ ha
      apply ite_eq_right
      omega
    · exact fun h => (h hk).elim
  · rw [ite_eq_right hi]
    symm
    apply Finset.sum_eq_zero
    intro k _
    exact ite_eq_right (by omega)

/-- The log-cardinality of a tail signature is the sum of its block log-cardinalities. -/
private theorem tailBlocks_log_card {G : Type} [Fintype G]
    (K : G → Type) [∀ g, Fintype (K g)] [∀ g, Nonempty (K g)]
    (level : G → ℕ) (i : ℕ) :
    Real.log (Fintype.card ((g : tailBlocks level i) → K g.val) : ℝ) =
      ∑ g ∈ tailBlocks level i, Real.log (Fintype.card (K g) : ℝ) := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · exact Finset.sum_coe_sort (tailBlocks level i)
      (fun g => Real.log (Fintype.card (K g) : ℝ))
  · intro g _
    exact_mod_cast Fintype.card_ne_zero

/-- An overlapping finite block architecture has the stratified statistical upper bound
when each unsaturated region depends only on blocks from its own level or a later level.
The entropy bound is checked on individual blocks and is lifted to their tail signature. -/
public theorem incidence_router_saturated_upper {X J G Θ : Type}
    [Fintype X] [Fintype G] [Fintype Θ] [Nonempty Θ]
    {n L : ℕ} (hn : 0 < n) (p : FinDist X)
    (route : X → J) (bucket : J → Option (Fin L))
    (K : G → Type) [∀ g, Fintype (K g)] [∀ g, Nonempty (K g)]
    (active : J → Finset G)
    (memberLoss : (j : J) → ((g : active j) → K g.val) → X → ℝ)
    (hmember : ∀ j k x, 0 ≤ memberLoss j k x ∧ memberLoss j k x ≤ 1)
    (globalLoss : Θ → X → ℝ) (project : Θ → (∀ g, K g))
    (hglobal : ∀ θ x, 0 ≤ globalLoss θ x ∧ globalLoss θ x ≤ 1)
    (hagree : ∀ θ x (i : Fin L), bucket (route x) = some i →
      globalLoss θ x = memberLoss (route x) (fun g => project θ g.val) x)
    (q A : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (hA : 0 ≤ A)
    (mass ratio : G → ℝ) (level : G → ℕ)
    (hm : ∀ g, 0 ≤ mass g) (hlevel : ∀ g, level g < L)
    (hratio : ∀ g, q ^ (4 * (level g + 1)) ≤ ratio g)
    (hscope : ∀ j (i : Fin L), bucket j = some i → ∀ g ∈ active j, (i : ℕ) ≤ level g)
    (hrows : ∀ i : Fin L, regionMass p (fun x => bucket (route x)) (some i) =
      overlapBucketMass mass level i)
    (hblock : ∀ g, Real.log (Fintype.card (K g) : ℝ) / (n : ℝ) ≤
      A * (q ^ (4 * level g) * mass g))
    (u : ℝ) (hu : 0 < u) :
    p.probEvent (fun s : Fin n → X => ∃ θ : Θ,
      regionMass p (fun x => bucket (route x)) none + 2 * Real.sqrt A *
        ((∑ g, mass g * Real.sqrt (ratio g)) / (q ^ 2 * (1 - q))) + u <
        riskGap p (globalLoss θ) s) ≤ Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  let H := layerSignature (Θ := Θ) (L := L) K level
  let finiteH (j : Option (Fin L)) : Fintype (H j) :=
    layerSignature_finite K level j
  let nonemptyH (j : Option (Fin L)) : Nonempty (H j) :=
    layerSignature_nonempty K level j
  let localLoss (j : Option (Fin L)) : H j → X → ℝ :=
    match j with
    | none => fun θ x => globalLoss θ x
    | some i => fun k x =>
      if hx : bucket (route x) = some i then
        memberLoss (route x) (fun g => k ⟨g.val,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hscope (route x) i hx _ g.property⟩⟩) x
      else 0
  let signature (θ : Θ) (j : Option (Fin L)) : H j :=
    match j with
    | none => θ
    | some _ => fun g => project θ g.val
  have hloss (j : Option (Fin L)) (k : H j) (x : X) :
      0 ≤ localLoss j k x ∧ localLoss j k x ≤ 1 := by
    cases j with
    | none => exact hglobal k x
    | some i => by_cases hx : bucket (route x) = some i <;> simp [localLoss, hx, hmember]
  have hfactor (θ : Θ) (x : X) :
      globalLoss θ x = routedLoss (fun x => bucket (route x)) localLoss (signature θ) x := by
    change globalLoss θ x = localLoss (bucket (route x)) (signature θ (bucket (route x))) x
    cases hx : bucket (route x) with
    | none => rfl
    | some i => simpa [localLoss, hx, signature] using hagree θ x i hx
  have hcap (i : Fin L) : Real.log (Fintype.card (H (some i)) : ℝ) / (n : ℝ) ≤
      A * ∑ k ∈ Finset.range L, q ^ (4 * ((i : ℕ) + k)) *
        overlapBucketMass mass level ((i : ℕ) + k) := by
    change Real.log (Fintype.card ((g : tailBlocks level i) → K g.val) : ℝ) / (n : ℝ) ≤ _
    rw [tailBlocks_log_card, Finset.sum_div, ← tailBlocks_weight q mass level hlevel, Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => hblock g
  convert layered_router_upper_of_factor (H := H) hn p (fun x => bucket (route x))
    localLoss hloss globalLoss signature hfactor q A hq₀ hq₁ hA
    mass ratio level hm hlevel hratio hrows hcap u hu using 2

end QuantumMachineLearning.HybridExpertFusionSampleComplexity.FixedRouting
