module

public import QuantumMachineLearning.Papers.InformationBounds21.MeasurablePauliProcess
public import QuantumMachineLearning.Papers.LearningExperiments21.MemoryPauliRetainedPaths
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Tactic.Linarith

/-!

# Measurable Pauli copy lower bound

The decision event is computed from a measurable signed estimator on the
actual Born transcript. The hard alternative draws one sign for the whole run.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open MeasureTheory
open Qatlib.Concepts.PauliClifford
open Qatlib.Foundations.PureStateMath (Reg)
open QuantumMachineLearning.Papers.LearningExperiments21
open scoped BigOperators ComplexOrder ENNReal

noncomputable section
@[expose] public section

variable {n depth : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The actual Born process on successive copies of the same density matrix. -/
def MeasurablePauliPolicy.onState (P : MeasurablePauliPolicy n Ω)
    (σ : Matrix (Reg n) (Reg n) ℂ) (hpos : σ.PosSemidef) (htrace : σ.trace = 1) :
    AdaptiveProcess Ω where
  kernel t := measurablePOVMBornKernel (P.povm t) (P.measurable_effect t)
    (countablePauliNumberedState σ) (countablePauliNumberedState_density σ hpos htrace)
  isMarkov t := by infer_instance

/-- The signed likelihood deviation of the prefix including observation `i`. -/
def MeasurablePauliPolicy.terminalTilt (P : MeasurablePauliPolicy n Ω)
    (j : NonidentityPauli n) (p : Transcript Ω depth) (i : Fin depth) : ℝ :=
  ((P.positive j).terminalLikelihoodStep P.reference i p).toReal - 1

private theorem ae_reference_prefix (P : MeasurablePauliPolicy n Ω) (i : Fin depth)
    {A : Transcript Ω (i.val + 1) → Prop}
    (hA : ∀ᵐ p ∂P.reference.law (i.val + 1), A p) :
    ∀ᵐ p ∂P.reference.law depth,
      A (Transcript.prefix (i.val + 1) depth (Nat.succ_le_of_lt i.isLt) p) := by
  refine ae_of_ae_map ((transcript_prefix_measurable _ _ _).aemeasurable) ?_
  rw [adaptiveProcess_law_prefix]
  exact hA

private theorem terminal_sign_tilt (P : MeasurablePauliPolicy n Ω) (j : NonidentityPauli n) :
    ∀ᵐ p ∂P.reference.law depth, ∀ i : Fin depth,
      P.terminalTilt j p i ∈ Set.Icc (-1 : ℝ) 1 ∧
      ((P.negative j).terminalLikelihoodStep P.reference i p).toReal =
        1 - P.terminalTilt j p i := by
  rw [ae_all_iff]
  intro i
  exact ae_reference_prefix P i (P.stepLikelihood_real j i.val)

private theorem terminal_tilt_integrable (P : MeasurablePauliPolicy n Ω) (j : NonidentityPauli n) :
    Integrable (fun p : Transcript Ω depth => ∑ i : Fin depth, P.terminalTilt j p i ^ 2)
      (P.reference.law depth) := by
  let _ := adaptiveProcess_law_isProbabilityMeasure P.reference depth
  have hm (i : Fin depth) : Measurable (fun p => P.terminalTilt j p i) := by
    have hstep : Measurable ((P.positive j).stepLikelihood P.reference i.val) :=
      Measure.measurable_rnDeriv _ _
    have hprefix := transcript_prefix_measurable (Ω := Ω) (i.val + 1) depth
      (Nat.succ_le_of_lt i.isLt)
    exact ((hstep.comp hprefix).ennreal_toReal).sub measurable_const
  have hs : Measurable (fun p => ∑ i : Fin depth, P.terminalTilt j p i ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ => (hm i).pow_const _
  refine Integrable.mono' (integrable_const (depth : ℝ)) hs.aestronglyMeasurable ?_
  filter_upwards [terminal_sign_tilt (depth := depth) P j] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (P.terminalTilt j p i))]
  calc
    _ ≤ ∑ _i : Fin depth, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      have hi := (hp i).1
      nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (show 0 ≤ 1 + P.terminalTilt j p i by linarith [hi.1])]
    _ = depth := by simp

private theorem terminal_tilt_moment (P : MeasurablePauliPolicy n Ω) :
    ∀ᵐ p ∂P.reference.law depth, ∀ i : Fin depth,
      (∑ j, P.terminalTilt j p i ^ 2) ≤ (9 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1) := by
  rw [ae_all_iff]
  intro i
  let _ := adaptiveProcess_law_isProbabilityMeasure P.reference i.val
  exact ae_reference_prefix P i
    (measurable_pauli_joint_tilt_moment_le (P.reference.law i.val)
      (P.povm i.val) (P.measurable_effect i.val))

private theorem signed_kernel_ac_ae (P : MeasurablePauliPolicy n Ω) (j : NonidentityPauli n)
    (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) (t : ℕ) :
    ∀ᵐ h ∂P.reference.law t, (P.signed j a ha).kernel t h ≪ P.reference.kernel t h :=
  ae_of_all _ (P.signed_kernel_absolutelyContinuous j a ha t)

private theorem real_terminal_rnDeriv (P : MeasurablePauliPolicy n Ω) (j : NonidentityPauli n)
    (a : ℝ) (ha : a ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ᵐ p ∂P.reference.law depth,
      (((P.signed j a ha).law depth).rnDeriv (P.reference.law depth) p).toReal =
        ∏ i : Fin depth, ((P.signed j a ha).terminalLikelihoodStep P.reference i p).toReal := by
  filter_upwards [adaptiveProcess_law_rnDeriv_product (P.signed j a ha) P.reference
    (signed_kernel_ac_ae P j a ha) depth] with p hp
  rw [hp, adaptiveProcess_likelihoodProduct_eq_terminal_prod, ENNReal.toReal_prod]

/-- The fair sign is averaged outside the multiplication of per-copy likelihoods. -/
theorem MeasurablePauliPolicy.hidden_likelihood (P : MeasurablePauliPolicy n Ω)
    (j : NonidentityPauli n) :
    ∀ᵐ p ∂P.reference.law depth,
      (((P.hidden j depth).rnDeriv (P.reference.law depth)) p).toReal =
        ((∏ i : Fin depth, (1 + P.terminalTilt j p i)) +
          ∏ i : Fin depth, (1 - P.terminalTilt j p i)) / 2 := by
  let _ := adaptiveProcess_law_isProbabilityMeasure P.reference depth
  let _ := adaptiveProcess_law_isProbabilityMeasure (P.positive j) depth
  let _ := adaptiveProcess_law_isProbabilityMeasure (P.negative j) depth
  filter_upwards [measurableHiddenSignLaw_rnDeriv_real ((P.positive j).law depth)
      ((P.negative j).law depth) (P.reference.law depth),
    real_terminal_rnDeriv (depth := depth) P j (9 / 10) (by constructor <;> norm_num),
    real_terminal_rnDeriv (depth := depth) P j (-(9 / 10)) (by constructor <;> norm_num),
    terminal_sign_tilt (depth := depth) P j] with p hmix hplus hminus htilt
  change ((P.hidden j depth).rnDeriv (P.reference.law depth) p).toReal = _ at hmix
  rw [hmix, hplus, hminus]
  have hpos :
      (∏ i : Fin depth, ((P.positive j).terminalLikelihoodStep P.reference i p).toReal) =
        ∏ i : Fin depth, (1 + P.terminalTilt j p i) :=
    Finset.prod_congr rfl fun i _ => by simp [terminalTilt]
  have hneg :
      (∏ i : Fin depth, ((P.negative j).terminalLikelihoodStep P.reference i p).toReal) =
        ∏ i : Fin depth, (1 - P.terminalTilt j p i) :=
    Finset.prod_congr rfl fun i _ => (htilt i).2
  rw [hpos, hneg]

/-- Correctly distinguishing the fair signed alternatives from the null law
requires the Pauli copy bound, with arbitrary measurable outcomes. -/
theorem measurable_pauli_decision_sample_bound (hn : 0 < n) (P : MeasurablePauliPolicy n Ω)
    (δ : ℝ) (event : NonidentityPauli n → Set (Transcript Ω depth))
    (hdecision : ∀ j, 1 - 2 * δ ≤
      (P.reference.law depth).real (event j) - (P.hidden j depth).real (event j)) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
  let _ := nonempty_nonidentityPauli hn
  let _ := adaptiveProcess_law_isProbabilityMeasure P.reference depth
  let _ (j : NonidentityPauli n) : IsProbabilityMeasure (P.hidden j depth) := by
    let _ := adaptiveProcess_law_isProbabilityMeasure (P.positive j) depth
    let _ := adaptiveProcess_law_isProbabilityMeasure (P.negative j) depth
    exact measurableHiddenSignLaw_isProbabilityMeasure _ _
  have hac (j : NonidentityPauli n) : P.hidden j depth ≪ P.reference.law depth := by
    exact measurableHiddenSignLaw_absolutelyContinuous
      (adaptiveProcess_law_absolutelyContinuous (P.positive j) P.reference
        (signed_kernel_ac_ae P j _ _) depth)
      (adaptiveProcess_law_absolutelyContinuous (P.negative j) P.reference
        (signed_kernel_ac_ae P j _ _) depth)
  let D := (2 : ℝ) ^ n + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hcard : (Fintype.card (NonidentityPauli n) : ℝ) = ((2 : ℝ) ^ n - 1) * D := by
    rw [card_nonidentityPauli_real hn, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    dsimp [D]
    ring
  have hscale : ((9 / 10 : ℝ) ^ 2 / D) * Fintype.card (NonidentityPauli n) =
      (9 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1) := by
    rw [hcard, mul_comm ((2 : ℝ) ^ n - 1) D, ← mul_assoc, div_mul_cancel₀ _ hD.ne']
  have hm : ∀ᵐ p ∂P.reference.law depth, ∀ i : Fin depth,
      (∑ j, P.terminalTilt j p i ^ 2) ≤ ((9 / 10 : ℝ) ^ 2 / D) * Fintype.card (NonidentityPauli n) := by
    rw [hscale]
    exact terminal_tilt_moment P
  have hb := measurable_masked_sample_count (P.reference.law depth) (fun j => P.hidden j depth)
    hac P.terminalTilt
    (fun j => (terminal_sign_tilt P j).mono fun _ h i => (h i).1)
    (terminal_tilt_integrable P) (P.hidden_likelihood)
    ((9 / 10 : ℝ) ^ 2 / D) δ hm event hdecision
  rw [← mul_div_assoc] at hb
  have hb' := (le_div_iff₀ hD).mp hb
  exact (div_le_iff₀ (by positivity)).mpr (by
    change (1 - 2 * δ) * D ≤ (depth : ℝ) * (9 / 10 : ℝ) ^ 2
    exact hb')

/-- Accuracy to within one quarter for each selected hard-state expectation
already forces the adaptive single-copy bound. -/
theorem measurable_pauli_hard_states_sample_bound_quarter (hn : 0 < n)
    (P : MeasurablePauliPolicy n Ω)
    (estimate : NonidentityPauli n → Transcript Ω depth → ℝ)
    (hmeas : ∀ a, Measurable (estimate a)) (δ : ℝ)
    (herror : ∀ (σ : Matrix (Reg n) (Reg n) ℂ) (hpos : σ.PosSemidef) (htrace : σ.trace = 1),
      IsPauliLearningHardState σ → ∀ a : NonidentityPauli n,
      ((P.onState σ hpos htrace).law depth).real
        {p | (1 : ℝ) / 4 < |estimate a p - (Matrix.trace (PauliBasis.pauliWord a.val * σ)).re|} ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
  let event (j : NonidentityPauli n) : Set (Transcript Ω depth) :=
    {p | |estimate j p| < (1 : ℝ) / 2}
  apply measurable_pauli_decision_sample_bound hn P δ event
  intro j
  let _ := adaptiveProcess_law_isProbabilityMeasure P.reference depth
  let _ := adaptiveProcess_law_isProbabilityMeasure (P.positive j) depth
  let _ := adaptiveProcess_law_isProbabilityMeasure (P.negative j) depth
  have hevent : MeasurableSet (event j) := measurableSet_lt (hmeas j).abs measurable_const
  have hnull : (P.reference.law depth).real (event j)ᶜ ≤ δ := by
    refine (measureReal_mono ?_).trans
      (herror (pauliNullState n) pauliNullState_pos pauliNullState_trace .null j)
    intro p hp
    change ¬ |estimate j p| < (1 : ℝ) / 2 at hp
    change (1 : ℝ) / 4 < |estimate j p -
      (Matrix.trace (PauliBasis.pauliWord j.val * pauliNullState n)).re|
    rw [pauliNull_expectation j, sub_zero]
    linarith [le_of_not_gt hp]
  have hsigned (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (hmag : |s| = 9 / 10) :
      ((P.signed j s hs).law depth).real (event j) ≤ δ := by
    let _ := adaptiveProcess_law_isProbabilityMeasure (P.signed j s hs) depth
    refine (measureReal_mono ?_).trans
      (herror (pauliAlternativeState j s) (pauliAlternativeState_pos j s hs)
        (pauliAlternativeState_trace j s) (.alternative j s hmag) j)
    intro p hp
    change |estimate j p| < (1 : ℝ) / 2 at hp
    change (1 : ℝ) / 4 < |estimate j p -
      (Matrix.trace (PauliBasis.pauliWord j.val * pauliAlternativeState j s)).re|
    rw [pauliAlternative_expectation j s]
    have hdist := abs_abs_sub_abs_le_abs_sub (estimate j p) s
    rw [hmag, abs_of_nonpos (by linarith : |estimate j p| - (9 / 10 : ℝ) ≤ 0)] at hdist
    linarith
  have hp := hsigned (9 / 10) (by constructor <;> norm_num) (by norm_num)
  have hm := hsigned (-(9 / 10)) (by constructor <;> norm_num) (by norm_num)
  have htotal := measureReal_add_measureReal_compl (μ := P.reference.law depth) hevent
  rw [probReal_univ] at htotal
  rw [MeasurablePauliPolicy.hidden, measurableHiddenSignLaw_real]
  change ((P.positive j).law depth).real (event j) ≤ δ at hp
  change ((P.negative j).law depth).real (event j) ≤ δ at hm
  linarith

/-- The simultaneous signed Pauli lower bound for measurable adaptive
single-copy policies. The error event and probability are those of the
estimator on the actual Born transcript for each density matrix. -/
theorem measurable_signed_pauli_sample_bound (hn : 0 < n) (P : MeasurablePauliPolicy n Ω)
    (estimate : (Fin n → Fin 4) → Transcript Ω depth → ℝ)
    (hmeas : ∀ a, Measurable (estimate a)) (δ : ℝ)
    (herror : ∀ (σ : Matrix (Reg n) (Reg n) ℂ) (hpos : σ.PosSemidef) (htrace : σ.trace = 1),
      ((P.onState σ hpos htrace).law depth).real
        {p | ∃ a, (1 : ℝ) / 4 ≤
          |estimate a p - (Matrix.trace (PauliBasis.pauliWord a * σ)).re|} ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ depth := by
  refine measurable_pauli_hard_states_sample_bound_quarter hn P
    (fun a => estimate a.val) (fun a => hmeas a.val) δ ?_
  intro σ hpos htrace _ a
  let _ := adaptiveProcess_law_isProbabilityMeasure (P.onState σ hpos htrace) depth
  refine (measureReal_mono ?_).trans (herror σ hpos htrace)
  intro p hp
  change (1 : ℝ) / 4 < |estimate a.val p - (Matrix.trace (PauliBasis.pauliWord a.val * σ)).re| at hp
  exact ⟨a.val, hp.le⟩

end
end
end QuantumMachineLearning.Papers.InformationBounds21
