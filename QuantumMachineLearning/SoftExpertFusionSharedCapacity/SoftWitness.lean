module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.SupportSigning
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.EmpiricalDensity
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.AffineGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A strictly soft fusion witness on each nonempty prescribed support

Two bounded, oppositely oriented experts share all Walsh bits. Two different
interior gates give a nonzero scalar amplitude on every input. The same
signing works for every sample size and every input record.

-/

open scoped BigOperators
open QuantumMachineLearning.HybridNeuralEncoderGeneralization

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- The two input values are assigned distinct interior mixture weights. -/
@[expose] public noncomputable def witnessGate (x : Bool) : ℝ := if x then 3/4 else 2/3

/-- Signed amplitude visible after combining oppositely oriented experts. -/
@[expose] public noncomputable def witnessAmplitude (x : Bool) : ℝ :=
  fairSign x * (2*witnessGate x-1)

/-- The normalization scale of the signing witness on a nonempty hypergraph. -/
@[expose] public noncomputable def signingScale {d : ℕ} (F : Finset (Finset (Fin d))) : ℝ :=
  2 * Real.sqrt ((F.card:ℝ) * (((F.biUnion id).card:ℝ) + 1))

/-- A shared expert whose sign reverses with the input, normalized by the signing scale. -/
@[expose] public noncomputable def signedExpert {d : ℕ} (F : Finset (Finset (Fin d)))
    (z : Finset (Fin d) → ℝ) (s : Word d) (x : Bool) : ℝ :=
  fairSign x * multilinear F id z (fun i => fairSign (s i)) / signingScale F

/-- The two strictly interior gate values leave a nonzero response on both inputs. -/
public theorem witness_gate_valid (x : Bool) :
    witnessGate x ∈ Set.Ioo 0 1 ∧ witnessAmplitude x ≠ 0 := by
  cases x <;> norm_num [witnessGate, witnessAmplitude, fairSign, Set.mem_Ioo]

/-- The displayed column coefficients evaluate to the very same strict soft prediction. -/
public theorem signedExpert_expansion {d : ℕ} (F : Finset (Finset (Fin d)))
    (z : Finset (Fin d) → ℝ) (s : Word d) (x : Bool) :
    fused witnessGate (signedExpert F z) (fun t y => -(signedExpert F z t y)) s x =
      multilinear F id (fun e => witnessAmplitude x * z e / signingScale F)
        (fun i => fairSign (s i)) := by
  simp only [fused, signedExpert, witnessAmplitude, multilinear, div_eq_mul_inv,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The normalized constants can fit only the signed amplitude shared by the whole sample. -/
private theorem rank_one_upper {X S : Type*} [Nonempty S] {n : ℕ}
    (u : X → ℝ) (p : S → ℝ) (hp : ∀ s, |p s| ≤ 1) (x : Fin n → X) :
    empiricalSignedComplexity (Set.range fun s => fun y => u y * p s) x ≤
      Real.sqrt (∑ i, (u (x i))^2) / n := by
  classical
  unfold empiricalSignedComplexity
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (weighted_sign_norm (fun i => u (x i))).2
  apply Finset.expect_le_expect
  intro σ _
  apply csSup_le ((Set.range_nonempty _).image _)
  rintro _ ⟨_, ⟨s,rfl⟩,rfl⟩
  simp only [← mul_assoc, ← Finset.sum_mul]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hp s))

/-- For every nonempty family of allowed edges, the two actual experts are bounded and the
statistical complexity of their strict mixture is at most one amplitude column length,
whereas its independent-column summary equals that length times m / (2 sqrt(m(v+1))).
Here m is the retained edge count and v counts precisely the incident bits. -/
public theorem soft_support_witness {d : ℕ} (F : Finset (Finset (Fin d))) (hF : F.Nonempty) :
    ∃ z : Finset (Fin d) → ℝ, (∀ e ∈ F, z e = 1 ∨ z e = -1) ∧
      (∀ s x, |signedExpert F z s x| ≤ 1) ∧
      ∀ {n : ℕ} (_hn : 0 < n) (x : Fin n → Bool),
        let L := Real.sqrt (∑ i, (witnessAmplitude (x i))^2) / n
        let H := (∑ e ∈ F, Real.sqrt (∑ i, (witnessAmplitude (x i) * z e / signingScale F)^2)) / n
        let R := empiricalSignedComplexity (Set.range (fused witnessGate
          (signedExpert F z) (fun s y => -(signedExpert F z s y)))) x
        0 < L ∧ H = ((F.card:ℝ) / signingScale F) * L ∧ R ≤ L := by
  classical
  obtain ⟨z,hz,hbound⟩ := support_signing F hF
  have hfc : (0:ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have hK : 0 < signingScale F := by unfold signingScale; positivity
  let p := fun s : Word d => multilinear F id z (fun i => fairSign (s i)) / signingScale F
  have hp (s : Word d) : |p s| ≤ 1 := by
    dsimp [p]
    rw [abs_div, abs_of_pos hK, div_le_one hK]
    exact hbound s
  have hscore (s : Word d) (y : Bool) : signedExpert F z s y = fairSign y * p s := by
    unfold signedExpert p
    ring
  have fscore (s : Word d) (y : Bool) : fused witnessGate (signedExpert F z)
      (fun t v => -(signedExpert F z t v)) s y = witnessAmplitude y * p s := by
    simp only [fused, witnessAmplitude, hscore]
    ring
  refine ⟨z,hz,?_,?_⟩
  · intro s x
    rw [hscore, abs_mul]
    cases x <;> simpa [fairSign] using hp s
  · intro n hn x
    dsimp only
    let S := ∑ i, (witnessAmplitude (x i))^2
    have hS : 0 < S := by
      have i : Fin n := ⟨0,hn⟩
      have h := Finset.single_le_sum (f := fun j => (witnessAmplitude (x j))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact lt_of_lt_of_le (sq_pos_of_ne_zero (witness_gate_valid _).2) h
    have hcol (e : Finset (Fin d)) (he : e ∈ F) :
        Real.sqrt (∑ i, (witnessAmplitude (x i) * z e / signingScale F)^2) =
        Real.sqrt S / signingScale F := by
      have hval (i : Fin n) : (witnessAmplitude (x i) * z e / signingScale F)^2 =
            (witnessAmplitude (x i))^2 / (signingScale F)^2 := by
        rcases hz e he with h | h <;> simp [h, div_pow]
      simp_rw [hval]
      rw [← Finset.sum_div, Real.sqrt_div (by positivity), Real.sqrt_sq hK.le]
    refine ⟨div_pos (Real.sqrt_pos.mpr hS) (by positivity), ?_, ?_⟩
    · rw [Finset.sum_congr rfl hcol, Finset.sum_const, nsmul_eq_mul]
      dsimp [S]
      ring
    · have hf : fused witnessGate (signedExpert F z) (fun s y => -(signedExpert F z s y)) =
          fun s y => witnessAmplitude y * p s := funext fun s => funext (fscore s)
      rw [hf]
      exact rank_one_upper witnessAmplitude p hp x

/-- The measured complexity in the strictly soft construction is positive, so its
comparison with the explicit coefficient lower factor is a genuine ratio statement.
Taking F to be a densest subfamily gives the matching square-root density loss. -/
public theorem support_ratio_at_least_one {d : ℕ} (F : Finset (Finset (Fin d))) (hF : F.Nonempty)
    (noEmpty : ∀ e ∈ F, e.Nonempty) :
    ∃ z : Finset (Fin d) → ℝ, (∀ s x, |signedExpert F z s x| ≤ 1) ∧
      ∀ {n : ℕ} (_hn : 0 < n) (x : Fin n → Bool),
        let H := (∑ e ∈ F, Real.sqrt (∑ i, (witnessAmplitude (x i) * z e / signingScale F)^2)) / n
        let R := empiricalSignedComplexity (Set.range (fused witnessGate
          (signedExpert F z) (fun s y => -(signedExpert F z s y)))) x
        0 < R ∧ max 1 ((F.card:ℝ)/signingScale F) ≤ H/R := by
  classical
  obtain ⟨z, _, hb, htable⟩ := soft_support_witness F hF
  have hfc : (0:ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have hK : 0 < signingScale F := by unfold signingScale; positivity
  obtain ⟨e,he⟩ := hF
  obtain ⟨i,_⟩ := noEmpty e he
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have deg (e : Finset (Fin d)) (_he : e ∈ F) : e.card ≤ d := by simpa using Finset.card_le_univ e
  have den (T : Finset {e // e ∈ F}) : T.card ≤ (T.biUnion fun e => e.val).card * F.card := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    obtain ⟨e,he⟩ := hT
    obtain ⟨i, hi⟩ := noEmpty e.val e.2
    have hp := Finset.card_pos.mpr (show (T.biUnion fun e => e.val).Nonempty from
      ⟨i,Finset.mem_biUnion.mpr ⟨e,he,hi⟩⟩)
    have hle : T.card ≤ F.card := by simpa only [Fintype.card_coe] using Finset.card_le_univ T
    exact hle.trans (by simpa using Nat.mul_le_mul_right F.card hp)
  let c := fun e y => witnessAmplitude y * z e / signingScale F
  have eq : Set.range (fused witnessGate (signedExpert F z) (fun s y => -signedExpert F z s y)) =
      parityScoreClass F c (fun _ => 0) := by
    unfold parityScoreClass
    apply congrArg Set.range
    funext s y
    simpa only [zero_add,c] using signedExpert_expansion F z s y
  refine ⟨z,hb,?_⟩
  intro n hn x
  obtain ⟨hl,he,hr⟩ := htable hn x
  dsimp only
  let R := empiricalSignedComplexity (parityScoreClass F c (fun _ => 0)) x
  let H := (∑ e ∈ F, Real.sqrt (∑ i, (c e (x i))^2)) / n
  rw [eq] at hr ⊢
  have hH : 0 < H := by
    dsimp only [H,c]
    rw [he]
    exact mul_pos (div_pos hfc hK) hl
  obtain ⟨hforward,hbound⟩ := empirical_density hd hn F F.card deg den c (fun _ => 0) x
  have hR : 0 < R := by
    by_contra! h
    exact (not_le_of_gt hH) (hbound.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
  refine ⟨hR, max_le ((one_le_div hR).mpr hforward) ((le_div_iff₀ hR).mpr ?_)⟩
  exact (mul_le_mul_of_nonneg_left hr (div_pos hfc hK).le).trans_eq he.symm

/-- The reverse bound expressed by the signing scale, for every positive sample size. -/
public theorem support_ratio_witness {d : ℕ} (F : Finset (Finset (Fin d))) (hF : F.Nonempty)
    (noEmpty : ∀ e ∈ F, e.Nonempty) :
    ∃ z : Finset (Fin d) → ℝ, (∀ s x, |signedExpert F z s x| ≤ 1) ∧
      ∀ {n : ℕ} (_hn : 0 < n) (x : Fin n → Bool),
        let H := (∑ e ∈ F, Real.sqrt (∑ i, (witnessAmplitude (x i) * z e / signingScale F)^2)) / n
        let R := empiricalSignedComplexity (Set.range (fused witnessGate
          (signedExpert F z) (fun s y => -(signedExpert F z s y)))) x
        0 < R ∧ ((F.card:ℝ)/signingScale F) ≤ H/R := by
  obtain ⟨z,hb,h⟩ := support_ratio_at_least_one F hF noEmpty
  refine ⟨z,hb,?_⟩
  intro n hn x
  obtain ⟨pos,comp⟩ := h hn x
  exact ⟨pos,(le_max_right ..).trans comp⟩

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
