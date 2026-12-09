module

public import QuantumMachineLearning.Papers.InformationBounds21.CountablePauliTail
public import QuantumMachineLearning.Papers.LearningExperiments21.ConventionalSampleBound

/-!

# Transferring decisions from countable single-copy readouts

On a finite family of states, the same finite measurement policy approximates
the error of any Boolean decision on complete countable transcripts.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Concepts.MixedFidelity.FidelityMetric.EventReadout
open Qatlib.Foundations.PureStateMath (IsDensityOperator Operator Reg bitVecEquiv)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open QuantumMachineLearning.Papers.LearningExperiments21
open scoped Classical ComplexOrder ENNReal

noncomputable section
@[expose] public section

/-- The actual probability of a Boolean event on ordered countable paths. -/
def countablePathEventMass {Ω : Type} {depth : ℕ}
    (K : CountableAdaptiveKernel Ω depth) (event : (Fin depth → Ω) → Bool) : ℝ≥0∞ :=
  ∑' path, if event path then countablePathWeight K path else 0

/-- With one common retained alphabet for all states, every Boolean decision
can use the original decision rule on decoded paths. Its probability increases
by at most the discarded mass, independently of what happens on those paths. -/
theorem retainedCountablePauliPolicy_event_le {n depth : ℕ} {Ω J : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω] [Finite J]
    (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM (2 ^ n) Ω)
    (fallback : Ω) (ρ : J → Operator (2 ^ n)) (hρ : ∀ j, IsDensityOperator (ρ j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset Ω, ∀ (j : J) (event : (Fin depth → Ω) → Bool) (δ : ℝ), 0 ≤ δ →
      countablePathEventMass (countablePauliBornKernel policy (ρ j) (hρ j)) event ≤
        ENNReal.ofReal δ →
      acceptanceProb (layerTreeLaw (retainedCountablePauliTree (n := n) policy S fallback (ρ j) (hρ j)))
        (fun p => event (fun i => ((p i).map Subtype.val).getD fallback)) ≤ δ + ε := by
  classical
  have ha : ENNReal.ofReal (1 - ε) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (sub_lt_self 1 hε)
  obtain ⟨S, hS⟩ := retainedCountablePauliPolicy_common_mass
    (n := n) policy fallback ρ hρ ha
  refine ⟨S, fun j event δ hδ hEvent => ?_⟩
  let T := retainedCountablePauliTree (n := n) policy S fallback (ρ j) (hρ j)
  let L := layerTreeLaw T
  let K := countablePauliBornKernel policy (ρ j) (hρ j)
  let kept : (Fin depth → {x // x ∈ S}) ↪ (Fin depth → Option {x // x ∈ S}) :=
    ⟨fun p i => some (p i), by
      intro p q hpq
      funext i
      exact Option.some.inj (congrFun hpq i)⟩
  let original (p : Fin depth → {x // x ∈ S}) (i : Fin depth) := (p i).val
  have hinj : Function.Injective original := by
    intro p q hpq
    funext i
    exact Subtype.ext (congrFun hpq i)
  let W := Finset.univ.map kept
  let check (p : Fin depth → Option {x // x ∈ S}) := event (fun i => ((p i).map Subtype.val).getD fallback)
  let loss p := if check p then L.prob p else 0
  have hweight (p : Fin depth → {x // x ∈ S}) :
      ENNReal.ofReal (L.prob (kept p)) = countablePathWeight K (original p) :=
    retainedCountablePauliPolicy_pathWeight (n := n) policy S fallback (ρ j) (hρ j) p
  have hmass : 1 - ε < ∑ p ∈ W, L.prob p := by
    have h : ENNReal.ofReal (1 - ε) < ∑ p, ENNReal.ofReal (L.prob (kept p)) := hS j
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => L.nonneg (kept p))] at h
    rw [Finset.sum_map]
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1
  have hkept : ∑ p ∈ W, loss p ≤ δ := by
    apply (ENNReal.ofReal_le_ofReal_iff hδ).1
    rw [Finset.sum_map, ENNReal.ofReal_sum_of_nonneg]
    · calc
        _ = ∑ p, if event (original p) then countablePathWeight K (original p) else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          change ENNReal.ofReal (if event (original p) then L.prob (kept p) else 0) = _
          cases event (original p) <;> simp [hweight p]
        _ ≤ countablePathEventMass K event := by
          have h := ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun p => if event p then countablePathWeight K p else 0)
          rw [tsum_fintype] at h
          exact h
        _ ≤ ENNReal.ofReal δ := hEvent
    · intro p _
      dsimp only [loss]
      split <;> first | exact L.nonneg _ | exact le_rfl
  have hrest : ∑ p ∈ Finset.univ \ W, L.prob p < ε := by
    have h := Finset.sum_sdiff (f := L.prob) (Finset.subset_univ W)
    rw [L.sum_one] at h
    linarith
  have hrestLoss : ∑ p ∈ Finset.univ \ W, loss p ≤ ∑ p ∈ Finset.univ \ W, L.prob p := by
    refine Finset.sum_le_sum fun p _ => ?_
    dsimp only [loss]
    split <;> first | exact le_rfl | exact L.nonneg _
  have hsum := Finset.sum_sdiff (f := loss) (Finset.subset_univ W)
  change (∑ p, loss p) ≤ δ + ε
  linarith

/-- Reindex a Boolean-register state into the numbering of the countable POVMs. -/
def countablePauliNumberedState {n : ℕ} (σ : Matrix (Reg n) (Reg n) ℂ) : Operator (2 ^ n) :=
  σ.submatrix (bitVecEquiv n).symm (bitVecEquiv n).symm

/-- Reindexing preserves density. -/
theorem countablePauliNumberedState_density {n : ℕ} (σ : Matrix (Reg n) (Reg n) ℂ)
    (hpos : σ.PosSemidef) (htr : σ.trace = 1) : IsDensityOperator (countablePauliNumberedState σ) :=
  ⟨hpos.submatrix (bitVecEquiv n).symm, ((bitVecEquiv n).symm.sum_comp fun i => σ i i).trans htr⟩

/-- Undoing the standard numbering recovers the original Boolean-register state. -/
theorem countablePauliNumberedState_restore {n : ℕ} (σ : Matrix (Reg n) (Reg n) ℂ) :
    (countablePauliNumberedState σ).submatrix (bitVecEquiv n) (bitVecEquiv n) = σ := by
  ext u v
  simp [countablePauliNumberedState, Matrix.submatrix_apply]

set_option maxHeartbeats 1000000 in
/-- The conventional single-copy Pauli sample bound holds for countably many
possible outcomes at each adaptive measurement, with exactly the same bound.
Only the finitely many hard input states are needed for the hypothesis. -/
theorem countable_pauli_hard_states_estimation_bound {n depth : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (hn : 0 < n) (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM (2 ^ n) Ω)
    (fallback : Ω) (estimate : NonidentityPauli n → (Fin depth → Ω) → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (herror : ∀ (σ : Matrix (Reg n) (Reg n) ℂ) (hpos : σ.PosSemidef) (htr : σ.trace = 1),
      IsPauliLearningHardState σ → ∀ a : NonidentityPauli n,
      countablePathEventMass
        (countablePauliBornKernel policy (countablePauliNumberedState σ)
          (countablePauliNumberedState_density σ hpos htr))
        (fun p => decide ((1 : ℝ) / 4 ≤
          abs (estimate a p - abs (Matrix.trace (pauliWord a.val * σ)).re))) ≤ ENNReal.ofReal δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
  classical
  let J := Option (NonidentityPauli n × Bool)
  let tilt (b : Bool) : ℝ := if b then 9 / 10 else -9 / 10
  let σ : J → Matrix (Reg n) (Reg n) ℂ
    | none => pauliNullState n
    | some (a, b) => pauliAlternativeState a (tilt b)
  have hpos (j : J) : (σ j).PosSemidef := by
    rcases j with _ | ⟨a, b⟩
    · exact pauliNullState_pos
    · exact pauliAlternativeState_pos a _ (by cases b <;> norm_num [tilt])
  have htr (j : J) : (σ j).trace = 1 := by
    rcases j with _ | ⟨a, b⟩
    · exact pauliNullState_trace
    · exact pauliAlternativeState_trace a _
  have hcover (A : Matrix (Reg n) (Reg n) ℂ) (hA : IsPauliLearningHardState A) : ∃ j, σ j = A := by
    cases hA with
    | null => exact ⟨none, rfl⟩
    | alternative a s h =>
      by_cases hs : 0 ≤ s
      · rw [abs_of_nonneg hs] at h
        exact ⟨some (a, true), by simp [σ, tilt, h]⟩
      · rw [abs_of_neg (lt_of_not_ge hs)] at h
        have hs' : s = (-9 : ℝ) / 10 := by linarith
        exact ⟨some (a, false), by simp [σ, tilt, hs']⟩
  let ρ (j : J) := countablePauliNumberedState (σ j)
  let hρ (j : J) := countablePauliNumberedState_density (σ j) (hpos j) (htr j)
  have hεBound (ε : ℝ) (hε : 0 < ε) :
      (1 - 2 * (δ + ε)) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
    obtain ⟨S, hS⟩ := retainedCountablePauliPolicy_event_le (n := n) policy fallback ρ hρ hε
    let P := retainedCountablePauliPolicy (n := n) policy S fallback
    let decode (p : Fin depth → Option {x // x ∈ S}) (i : Fin depth) :=
      ((p i).map Subtype.val).getD fallback
    apply conventional_pauli_hard_states_estimation_bound hn P (fun a p => estimate a (decode p))
    intro A hA hAtr hhard a
    obtain ⟨j, rfl⟩ := hcover A hhard
    let event (p : Fin depth → Ω) := decide ((1 : ℝ) / 4 ≤
      abs (estimate a p - abs (Matrix.trace (pauliWord a.val * σ j)).re))
    have he := hS j event δ hδ (herror _ (hpos j) (htr j) hhard a)
    have ht : retainedCountablePauliTree (n := n) policy S fallback (ρ j) (hρ j) =
        P.learningTree (σ j) hA hAtr := by
      unfold retainedCountablePauliTree
      congr 1
      exact countablePauliNumberedState_restore (σ j)
    rw [ht] at he
    exact he
  by_contra! hneg
  let A := ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hgap : 0 < (1 - 2 * δ) * A - depth := by
    rw [mul_div_assoc] at hneg
    exact sub_pos.mpr hneg
  let ε := ((1 - 2 * δ) * A - depth) / (4 * A)
  have hε : 0 < ε := div_pos hgap (by positivity)
  have hmul : ε * (4 * A) = (1 - 2 * δ) * A - depth :=
    div_mul_cancel₀ _ (by positivity)
  have he := hεBound ε hε
  rw [mul_div_assoc] at he
  change (1 - 2 * (δ + ε)) * A ≤ (depth : ℝ) at he
  nlinarith


/-- The simultaneous signed Pauli lower bound of Huang–Kueng–Preskill
extends to adaptive single-copy measurements with countably many outcomes. -/
theorem countable_signed_pauli_sample_bound {n depth : ℕ} {Ω : Type}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]
    (hn : 0 < n) (policy : (i : Fin depth) → (Fin i.val → Ω) → CountablePOVM (2 ^ n) Ω)
    (fallback : Ω) (estimate : (Fin n → Fin 4) → (Fin depth → Ω) → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (herror : ∀ (σ : Matrix (Reg n) (Reg n) ℂ) (hpos : σ.PosSemidef) (htr : σ.trace = 1),
      countablePathEventMass
        (countablePauliBornKernel policy (countablePauliNumberedState σ)
          (countablePauliNumberedState_density σ hpos htr))
        (fun p => decide (∃ a, (1 : ℝ) / 4 ≤
          |estimate a p - (Matrix.trace (pauliWord a * σ)).re|)) ≤ ENNReal.ofReal δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
  apply countable_pauli_hard_states_estimation_bound hn policy fallback
    (fun a p => |estimate a.val p|) δ hδ
  intro σ hpos htr _ a
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (herror σ hpos htr)
  by_cases h : (1 : ℝ) / 4 ≤
      abs (abs (estimate a.val p) - abs (Matrix.trace (pauliWord a.val * σ)).re)
  · have hb : ∃ b, (1 : ℝ) / 4 ≤ |estimate b p - (Matrix.trace (pauliWord b * σ)).re| :=
      ⟨a.val, h.trans (abs_abs_sub_abs_le_abs_sub _ _)⟩
    simp only [decide_eq_true_eq, ite_eq_left h, ite_eq_left hb, le_refl]
  · simp only [decide_eq_true_eq, ite_eq_right h, zero_le]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
