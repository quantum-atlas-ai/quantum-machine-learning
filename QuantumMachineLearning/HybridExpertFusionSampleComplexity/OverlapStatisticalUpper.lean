module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapStrataLedger
public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapIncidenceSignature
public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapProfileCapacity

/-!
# Statistical upper bound for arbitrary overlapping finite experts

The allocating distribution is induced by the same fixed router that selects the
loss. A least-loaded allocation determines a stratification of both the observations
and the available blocks. The generalization bound uses the optimized saturated
column objective and the actual empirical population gap of each global parameter.

-/

set_option autoImplicit false
set_option warningAsError true

open scoped Classical BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity

open FixedRouting IndependentCount

/-- An arbitrary finite incidence architecture obeys a one-sided exponential tail at a
universal multiple of the optimized mass-weighted saturated profile. Each region's loss
can use all its incident blocks and each global parameter is shared consistently. -/
public theorem overlap_incidence_saturated_upper {X J G : Type}
    [Fintype X] [Fintype J] [DecidableEq J] [Fintype G]
    {n : ℕ} (hn : 0 < n) (p : FinDist X) (route : X → J)
    (active : J → Finset G) (hne : ∀ j, (active j).Nonempty)
    (K : G → Type) [∀ g, Fintype (K g)] [∀ g, Nonempty (K g)]
    (loss : (j : J) → ((g : active j) → K g.val) → X → ℝ)
    (hloss : ∀ j k x, 0 ≤ loss j k x ∧ loss j k x ≤ 1)
    (d : G → ℝ) (hd : ∀ g, 0 < d g)
    (q A : ℝ) (hq₀ : 0 < q) (hq₁ : q < 1) (hA : 0 ≤ A)
    (hcard : ∀ g, Real.log (Fintype.card (K g) : ℝ) ≤ A * d g)
    (u : ℝ) (hu : 0 < u) :
    ∃ w : SupportedAllocation (routedRegionLaw p route) (fun j g => g ∈ active j),
      (∀ v : SupportedAllocation (routedRegionLaw p route) (fun j g => g ∈ active j),
        overlapAllocationValue (fun g => d g / (n : ℝ)) v ≤
          overlapAllocationValue (fun g => d g / (n : ℝ)) w) ∧
      p.probEvent (fun s : Fin n → X => ∃ θ : (g : G) → K g,
        max 1 (2 * Real.sqrt A / (q ^ 2 * (1 - q))) *
            overlapAllocationValue (fun g => d g / (n : ℝ)) w + u <
          riskGap p (fun x => loss (route x) (fun g => θ g.val) x) s) ≤
        Real.exp (-2 * (n : ℝ) * u ^ 2) := by
  let P := routedRegionLaw p route
  let incident (j : J) (g : G) := g ∈ active j
  let threshold (g : G) := d g / (n : ℝ)
  have hn' : 0 < (n : ℝ) := by positivity
  have hth₀ (g : G) : 0 < threshold g := div_pos (hd g) hn'
  have hne' : ∀ j, ∃ g, incident j g := hne
  obtain ⟨w, hop, hmax⟩ := exists_overlapQuadratic_optimal_at_all_sizes
    (p := P) (incident := incident) d hd hne'
  refine ⟨w, hmax (n : ℝ) hn', ?_⟩
  let m := (allocatedBlockLaw w).prob
  have hm (g : G) : 0 ≤ m g := (allocatedBlockLaw w).nonneg g
  obtain ⟨L, row, column, hsame, hsat, hband, hscope⟩ :=
    exists_balanced_stratification w d hd hne' hop (n : ℝ) hn' hq₀ hq₁
  have hcolSat (g : G) : column g = none ↔ m g ≤ threshold g := by
    rw [hsat g]
    change (n : ℝ) * (m g / d g) ≤ 1 ↔ m g ≤ d g / (n : ℝ)
    rw [← mul_div_assoc, div_le_iff₀ (hd g), le_div_iff₀ hn', one_mul, mul_comm (n : ℝ)]
  let U := {g : G // threshold g < m g}
  have hmU (g : U) : 0 < m g.val := (hth₀ _).trans g.property
  have hcolSome (g : U) : ∃ i, column g.val = some i := by
    cases h : column g.val with
    | none => exact (not_le_of_gt g.property ((hcolSat _).mp h)).elim
    | some i => exact ⟨i, rfl⟩
  let levelF (g : U) : Fin L := Classical.choose (hcolSome g)
  have hcolumn (g : U) : column g.val = some (levelF g) := Classical.choose_spec (hcolSome g)
  let level (g : U) : ℕ := (levelF g).val
  let ratio (g : U) : ℝ := threshold g.val / m g.val
  have hinv (g : U) :
      ((n : ℝ) * (m g.val / d g.val))⁻¹ = ratio g := by
    dsimp [ratio, threshold]
    field_simp
  have hrange (g : U) :
      q ^ (4 * (level g + 1)) ≤ ratio g ∧ ratio g < q ^ (4 * level g) := by
    have h := (hband g.val (levelF g) (hcolumn g)).2
    change q ^ (4 * (level g + 1)) ≤ ((n : ℝ) * (m g.val / d g.val))⁻¹ ∧
      ((n : ℝ) * (m g.val / d g.val))⁻¹ < q ^ (4 * level g) at h
    simpa only [hinv] using h
  have hactiveU (j : J) (i : Fin L) (hj : row j = some i) (g : G) (hg : g ∈ active j) :
      threshold g < m g := by
    obtain ⟨k, hk, _⟩ := hscope j g i hj hg
    apply lt_of_not_ge
    intro h
    have he := (hcolSat g).mpr h
    rw [he] at hk
    contradiction
  let activeU (j : J) : Finset U := Finset.univ.filter (fun g => g.val ∈ active j)
  let lossU (j : J) (localParam : (g : activeU j) → K g.val.val) (x : X) : ℝ :=
    loss j (fun g =>
      if hg : threshold g.val < m g.val then
        localParam ⟨⟨g.val, hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.property⟩⟩
      else Classical.choice (inferInstanceAs (Nonempty (K g.val)))) x
  let globalLoss (θ : (g : G) → K g) (x : X) : ℝ :=
    loss (route x) (fun g => θ g.val) x
  have hagree (θ : (g : G) → K g) (x : X) (i : Fin L) (hi : row (route x) = some i) :
      globalLoss θ x = lossU (route x) (fun g => θ g.val.val) x := by
    unfold globalLoss lossU
    congr 1
    funext g
    simp only [dite_eq_left (hactiveU (route x) i hi g.val g.property)]
  have hscopeU (j : J) (i : Fin L) (hi : row j = some i) (g : U) (hg : g ∈ activeU j) :
      (i : ℕ) ≤ level g := by
    obtain ⟨k, hk, hik⟩ := hscope j g.val i hi (Finset.mem_filter.mp hg).2
    have heq : levelF g = k := Option.some.inj ((hcolumn g).symm.trans hk)
    simpa only [level, heq] using Fin.le_iff_val_le_val.mp hik
  have hrows (i : Fin L) : regionMass p (row ∘ route) (some i) =
      overlapBucketMass (fun g : U => m g.val) level (i : ℕ) := by
    rw [regionMass_composed, allocation_layer_mass_eq w row column hsame]
    change (∑ g, if column g = some i then m g else 0) =
      overlapBucketMass (fun g : U => m g.val) level (i : ℕ)
    calc
      _ = ∑ g, if threshold g < m g then (if column g = some i then m g else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases hg : threshold g < m g
        · simp [hg]
        · simp [hg, (hcolSat g).mpr (le_of_not_gt hg)]
      _ = ∑ g : U, if column g.val = some i then m g.val else 0 := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun g => threshold g < m g))
          (fun g => by simp) (fun g => if column g = some i then m g else 0),
          Finset.sum_filter]
      _ = _ := by
        unfold overlapBucketMass
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro g _
        rw [hcolumn g]
        by_cases hg : levelF g = i
        · simp [level, hg]
        · have hval : (levelF g : ℕ) ≠ (i : ℕ) := fun h => hg (Fin.ext h)
          simp [level, hg, hval]
  have hblocks (g : U) : Real.log (Fintype.card (K g.val) : ℝ) / (n : ℝ) ≤
      A * (q ^ (4 * level g) * m g.val) := by
    have hratio := (div_lt_iff₀ (hmU g)).mp (hrange g).2
    calc
      _ ≤ (A * d g.val) / (n : ℝ) := div_le_div_of_nonneg_right (hcard g.val) hn'.le
      _ = A * threshold g.val := by rw [mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hratio.le hA
  have htail := incidence_router_saturated_upper (Θ := (g : G) → K g)
    hn p route row (fun g : U => K g.val) activeU lossU (by intro j k x; exact hloss j _ x)
    globalLoss (fun θ g => θ g.val) (by intro θ x; exact hloss _ _ _) hagree
    q A hq₀ hq₁ hA (fun g : U => m g.val) ratio level (fun g => hm g.val)
    (fun g => (levelF g).isLt) (fun g => (hrange g).1) hscopeU hrows hblocks u hu
  let sat := ∑ g, if m g ≤ threshold g then m g else 0
  let unsat := ∑ g : U, m g.val * Real.sqrt (ratio g)
  let C := max 1 (2 * Real.sqrt A / (q ^ 2 * (1 - q)))
  have hsatMass : regionMass p (row ∘ route) none = sat := by
    rw [regionMass_composed, allocation_layer_mass_eq w row column hsame]
    apply Finset.sum_congr rfl
    intro g _
    change (if column g = none then m g else 0) = if m g ≤ threshold g then m g else 0
    by_cases hg : m g ≤ threshold g
    · rw [ite_eq_left ((hcolSat g).mpr hg), ite_eq_left hg]
    · have hnone : column g ≠ none := fun h => hg ((hcolSat g).mp h)
      rw [ite_eq_right hnone, ite_eq_right hg]
  have hsum : overlapAllocationValue threshold w = sat + unsat :=
    columnProfile_sum_eq_parts threshold m (fun g => (hth₀ g).le) hm
  have hsat₀ : 0 ≤ sat := Finset.sum_nonneg fun g _ => by
    by_cases h : m g ≤ threshold g <;> simp [h, hm]
  have hunsat₀ : 0 ≤ unsat := Finset.sum_nonneg fun g _ =>
    mul_nonneg (hm g.val) (Real.sqrt_nonneg _)
  have htotal : regionMass p (row ∘ route) none + 2 * Real.sqrt A *
      (unsat / (q ^ 2 * (1 - q))) ≤ C * overlapAllocationValue threshold w := by
    rw [hsatMass, hsum, mul_add]
    apply add_le_add
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (le_max_left (1 : ℝ) (2 * Real.sqrt A / (q ^ 2 * (1 - q)))) hsat₀
    · calc
        _ = (2 * Real.sqrt A / (q ^ 2 * (1 - q))) * unsat := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hunsat₀
  refine le_trans ?_ htail
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hs).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, θ, (add_le_add htotal (le_refl u)).trans_lt hθ⟩
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => p.nonneg (s i)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity
