module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.SoftWitness

/-!
# Sharpness at the least feasible incidence load

For each allowed hypergraph the least integer capacity is obtained from all
subfamilies. Its predecessor fails on a subfamily, which yields the matching
strictly soft witness with a universal factor one quarter.

-/

open scoped BigOperators Classical
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The Hall density condition in the exact form consumed by the empirical upper bound. -/
public def supportsLoad {d : ℕ} (E : Finset (Finset (Fin d))) (a : ℕ) : Prop :=
  ∀ T : Finset {e // e ∈ E}, T.card ≤ (T.biUnion fun e => e.val).card*a

/-- Every simple family of nonempty interactions has a finite admissible load. -/
public theorem load_exists {d : ℕ} (E : Finset (Finset (Fin d))) (h : ∀ e ∈ E, e.Nonempty) :
    ∃ a, supportsLoad E a := by
  classical
  refine ⟨E.card,?_⟩
  intro T
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  obtain ⟨e,he⟩ := hT
  obtain ⟨v,hv⟩ := h e.val e.2
  have hU := Finset.card_pos.mpr (show (T.biUnion fun e => e.val).Nonempty from
    ⟨v,Finset.mem_biUnion.mpr ⟨e,he,hv⟩⟩)
  exact (show T.card ≤ E.card by simpa using Finset.card_le_univ T).trans
    (by simpa using Nat.mul_le_mul_right E.card hU)

/-- Least integer bounding the incidence density of every subfamily. -/
@[expose] public noncomputable def leastLoad {d : ℕ} (E : Finset (Finset (Fin d)))
    (h : ∀ e ∈ E, e.Nonempty) : ℕ := by
  classical
  exact Nat.find (load_exists E h)

/-- The attained least load instantiates the statistical upper bound. -/
public theorem leastLoad_feasible {d : ℕ} (E : Finset (Finset (Fin d)))
    (h : ∀ e ∈ E, e.Nonempty) : supportsLoad E (leastLoad E h) := by
  classical
  exact Nat.find_spec (load_exists E h)

/-- Every nonempty allowed family has an actual allowed subfamily and one bounded soft
expert pairing, on which all positive records lose at least sqrt(leastLoad)/4. -/
public theorem optimal_density_witness {d : ℕ} (E : Finset (Finset (Fin d))) (hE : E.Nonempty)
    (h : ∀ e ∈ E, e.Nonempty) :
    ∃ F : Finset (Finset (Fin d)), F ⊆ E ∧ F.Nonempty ∧ ∃ z : Finset (Fin d) → ℝ,
      (∀ s x, |signedExpert F z s x| ≤ 1) ∧ ∀ {n : ℕ} (_hn : 0 < n) (x : Fin n → Bool),
        let H := (∑ e ∈ F, Real.sqrt (∑ i, (witnessAmplitude (x i)*z e/signingScale F)^2))/n
        let R := empiricalSignedComplexity (Set.range (fused witnessGate
          (signedExpert F z) (fun s y => -(signedExpert F z s y)))) x
        0 < R ∧ Real.sqrt (leastLoad E h)/4 ≤ H/R := by
  classical
  let a := leastLoad E h
  have feas : supportsLoad E a := leastLoad_feasible E h
  have apos : 0 < a := by
    obtain ⟨e,he⟩ := hE
    have single := feas {⟨e,he⟩}
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at single
  have prev : ¬supportsLoad E (a-1) := Nat.find_min (load_exists E h) (show a-1<a by omega)
  unfold supportsLoad at prev
  push Not at prev
  obtain ⟨T,gap⟩ := prev
  let F := T.image Subtype.val
  have sub : F ⊆ E := by intro e he; obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp he; exact q.2
  have mc : F.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
  have uc : F.biUnion id = T.biUnion (fun e => e.val) := by ext v; simp [F]
  have mf : F.Nonempty := Finset.card_pos.mp (by rw [mc]; omega)
  have vf : 0 < (F.biUnion id).card := by
    obtain ⟨e,he⟩ := mf
    obtain ⟨v,hv⟩ := h e (sub he)
    exact Finset.card_pos.mpr ⟨v,Finset.mem_biUnion.mpr ⟨e,he,hv⟩⟩
  have sharp : Real.sqrt a/4 ≤ max 1 ((F.card:ℝ)/signingScale F) := by
    by_cases small : a ≤ 1
    · have ha : a=1 := by omega
      rw [ha]
      exact le_trans (by norm_num) (le_max_left ..)
    · apply le_trans _ (le_max_right ..)
      have large : 2 ≤ a := by omega
      have ah : (2:ℝ) ≤ a := by exact_mod_cast large
      let m : ℝ := F.card
      let v : ℝ := (F.biUnion id).card
      have vpos : (1:ℝ) ≤ v := by dsimp [v]; exact_mod_cast vf
      have mpos : 0 < m := by dsimp [m]; exact_mod_cast Finset.card_pos.mpr mf
      rw [← mc,← uc] at gap
      have cover : v*((a:ℝ)-1) ≤ m := by
        have cmp : (v:ℝ)*((a-1:ℕ):ℝ) < m := by dsimp [v,m]; exact_mod_cast gap
        rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_one] at cmp
        exact cmp.le
      have both : (a:ℝ)*(v+1) ≤ 4*m := by
        nlinarith only [cover,mul_nonneg (by linarith only [ah] : 0 ≤ (a:ℝ)-2)
          (by linarith only [vpos] : 0 ≤ v-1),ah,vpos]
      change Real.sqrt a/4 ≤ m/(2*Real.sqrt (m*(v+1)))
      apply (le_div_iff₀ (by positivity)).mpr
      apply le_of_sq_le_sq _ mpos.le
      rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left both mpos.le]
  obtain ⟨z,hb,all⟩ := support_ratio_at_least_one F mf (fun e he => h e (sub he))
  refine ⟨F,sub,mf,z,hb,?_⟩
  intro n hn x
  obtain ⟨hr,comp⟩ := all hn x
  exact ⟨hr,sharp.trans comp⟩

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
