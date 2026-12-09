module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessInputGeometry
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessBudget
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith

/-!
# Rounding arbitrary Borel input laws

An ordered finite subcover by trace-distance balls gives a measurable
rounding map. Its pushforward is the actual finite law used by the
learner. The finite output law can also be evaluated on the original
independent input records after rounding.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open MeasureTheory
open Set
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open QuantumMachineLearning.Papers.ImprovedQuantumData20 (ThresholdSearchTree)

noncomputable section
@[expose] public section

variable {S : Type} [Fintype S] [DecidableEq S] [MeasurableSpace (MState S)] [BorelSpace (MState S)]

omit [MeasurableSpace (MState S)] [BorelSpace (MState S)] in
private theorem process_input_ball_open (σ : MState S) (r : ℝ) :
    IsOpen {ρ : MState S | TrDistance ρ σ < r} :=
  isOpen_lt (process_traceDistance_fixed_continuous σ) continuous_const

set_option maxHeartbeats 1000000 in
/-- A finite measurable quantizer for all states in the given finite dimension. -/
theorem process_input_quantizer {r : ℝ} (hr : 0 < r) :
    ∃ (s : ℕ) (rep : Fin s → MState S) (round : MState S → Fin s),
      Measurable round ∧ ∀ ρ, TrDistance ρ (rep (round ρ)) < r := by
  classical
  let ball (σ : MState S) := {ρ | TrDistance ρ σ < r}
  have hopen (σ : MState S) : IsOpen (ball σ) := process_input_ball_open σ r
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover ball hopen (by
    intro ρ _
    exact Set.mem_iUnion.mpr ⟨ρ, by simpa [ball, TrDistance] using hr⟩)
  let s := Fintype.card (↑F : Type)
  let idx : (↑F : Type) ≃ Fin s := Fintype.equivFin _
  let rep (j : Fin s) := (idx.symm j).val
  let p (ρ : MState S) (j : ℕ) := ∃ hj : j < s, TrDistance ρ (rep ⟨j, hj⟩) < r
  have hex (ρ : MState S) : ∃ j, p ρ j := by
    obtain ⟨σ, hσ, hnear⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ ρ))
    change TrDistance ρ σ < r at hnear
    let j : Fin s := idx ⟨σ, hσ⟩
    exact ⟨j.val, j.isLt, by simpa only [rep, j, idx.symm_apply_apply] using hnear⟩
  have hm (j : ℕ) : MeasurableSet {ρ | p ρ j} := by
    by_cases hj : j < s
    · have he : {ρ | p ρ j} = ball (rep ⟨j, hj⟩) := by
        ext ρ
        simp [p, ball, hj]
      rw [he]
      exact (hopen _).measurableSet
    · simp [p, hj]
  let round (ρ : MState S) : Fin s := ⟨Nat.find (hex ρ), (Nat.find_spec (hex ρ)).choose⟩
  refine ⟨s, rep, round, ?_, fun ρ => (Nat.find_spec (hex ρ)).choose_spec⟩
  apply measurable_to_countable'
  intro j
  have hfind := measurable_find hex hm
  convert hfind (measurableSet_singleton j.val) using 1
  ext ρ
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, round]

/-- The real singleton masses of a probability measure on a finite space. -/
def process_finite_input_law {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] : FinDist X where
  prob j := ν.real {j}
  nonneg _ := ENNReal.toReal_nonneg
  sum_one := by rw [sum_measureReal_singleton]; simp [measureReal_def]

/-- Finite weighted expectation agrees with the integral against the measure. -/
@[nolint unusedArguments]
theorem process_finite_input_expect {X : Type} [Fintype X] [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℝ) :
    (process_finite_input_law ν).expect f = ∫ j, f j ∂ν := by
  rw [integral_fintype Integrable.of_finite]
  rfl

/-- Independent rounding has the finite product law, including on all
zero-mass records. This equality transports the learner's actual Born weights. -/
theorem process_round_record_integral {Y : Type} [MeasurableSpace Y]
    {s m : ℕ} (μ : Measure Y) [IsProbabilityMeasure μ] (round : Y → Fin s)
    (hround : Measurable round) (f : (Fin m → Fin s) → ℝ) :
    (∫ x : Fin m → Y, f (fun i => round (x i)) ∂(Measure.pi fun _ => μ)) =
      ∑ x, (process_finite_input_law (μ.map round)).probOf x * f x := by
  let ν := μ.map round
  let Q := fun x : Fin m → Y => fun i => round (x i)
  have hQ : Measurable Q := .of_eval fun i => hround.comp (measurable_pi_apply i)
  have hmap : (Measure.pi (fun _ : Fin m => μ)).map Q = Measure.pi (fun _ : Fin m => ν) :=
    Measure.pi_map_pi (fun _ => hround.aemeasurable)
  have hmeas : Measurable f := measurable_of_finite _
  change (∫ x, f (Q x) ∂(Measure.pi fun _ : Fin m => μ)) =
    ∑ x, (process_finite_input_law ν).probOf x * f x
  rw [← integral_map hQ.aemeasurable hmeas.aestronglyMeasurable, hmap,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_eq_mul, FinDist.probOf]
  congr 1
  simp only [process_finite_input_law, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]

variable {Wire A : Type} [Fintype Wire] [DecidableEq Wire] [Fintype A] [DecidableEq A]

/-- The expected loss under the given law is within twice the quantizer
radius of the expected loss on the rounded input law. -/
theorem process_round_population_loss (e : (Wire → Bool) ≃ S × A) (zero : A)
    (G H : List (TwoQubitProcessGate Wire)) (μ : Measure (MState S)) [IsProbabilityMeasure μ]
    {s : ℕ} (rep : Fin s → MState S) (round : MState S → Fin s)
    (hround : Measurable round) {r : ℝ} (hnear : ∀ ρ, TrDistance ρ (rep (round ρ)) ≤ r) :
    (∫ ρ, TrDistance (processWordOutput e zero G ρ) (processWordOutput e zero H ρ) ∂μ) ≤
      (process_finite_input_law (μ.map round)).expect
        (fun j => TrDistance (processWordOutput e zero G (rep j)) (processWordOutput e zero H (rep j))) +
      2 * r := by
  let loss (ρ : MState S) := TrDistance (processWordOutput e zero G ρ) (processWordOutput e zero H ρ)
  let f := loss ∘ rep
  have hf : Measurable f := measurable_of_finite _
  have hb (ρ : MState S) : ‖loss ρ‖ ≤ 1 := by
    have h := process_traceDistance_unit (processWordOutput e zero G ρ) (processWordOutput e zero H ρ)
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have h₁ : Integrable loss μ :=
    Integrable.of_bound (processWordLoss_continuous e zero G H).measurable.aestronglyMeasurable 1
      (ae_of_all _ hb)
  have h₂ : Integrable (fun ρ => f (round ρ)) μ :=
    Integrable.of_bound (hf.comp hround).aestronglyMeasurable 1
      (ae_of_all _ fun ρ => hb (rep (round ρ)))
  have hmono : (∫ ρ, loss ρ ∂μ) ≤ ∫ ρ, f (round ρ) + 2 * r ∂μ := by
    apply integral_mono h₁ (h₂.add (integrable_const _))
    intro ρ
    exact (processWordLoss_round_le e zero G H ρ (rep (round ρ))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnear ρ) (by norm_num)))
  rw [integral_add h₂ (integrable_const (2 * r)), ← integral_map hround.aemeasurable hf.aestronglyMeasurable,
    ← process_finite_input_expect (μ.map round) f] at hmono
  simpa [loss, f, Function.comp_def] using hmono

/-- Physical process learning for any Borel probability law on mixed input
states. The raw inputs are independently distributed under the given law.
The learner queries their representatives, and the loss is evaluated on
the original law in the full trace-norm convention of Theorem 11. -/
theorem learn_twoQubitProcessWord_borel
    (e : (Wire → Bool) ≃ S × A) (zero : A) (hw : 0 < Fintype.card Wire)
    {p : ℕ} (fallbackWord : Fin p → TwoQubitProcessGate Wire)
    (μ : Measure (MState S)) [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let δ₀ := min δ 1
    let t := processInputSide (Fintype.card Wire) p (ε / 4) δ₀
    let m := t ^ 2
    let L := processNetLogBudget (Fintype.card Wire) p t
    let D := ⌈2 * L⌉₊
    let n := processCompatibilityCopies L
    let q := processSubsetCopies D L (δ₀ / 2)
    open scoped Classical in
    ∃ (s : ℕ) (rep : Fin s → MState S) (round : MState S → Fin s)
      (k : ℕ) (net : Fin k → Fin p → TwoQubitProcessGate Wire)
      (T : (Fin m → Fin s) → ThresholdSearchTree (Fin n → Fin m → S) (Fin k) q
        (Nat.clog 2 (Fintype.card (Fin k)))),
      Measurable round ∧
      (∀ record path, (T record).copiesUsed path * (n * m) ≤ D * q * n * m) ∧
      ∀ G : Fin p → TwoQubitProcessGate Wire,
        let actual := processWordOutput e zero (List.ofFn G)
        let candidate := fun j => processWordOutput e zero (List.ofFn (net j))
        (∫ x : Fin m → MState S,
            (T (fun i => round (x i))).eventWeight
              ((MState.piProd (fun i => actual (rep (round (x i))))).npow n)
              (fun j => ε ≤ ∫ ρ, ((actual ρ).m - (candidate j ρ).m).traceNorm ∂μ)
          ∂(Measure.pi fun _ => μ)) ≤ δ := by
  classical
  dsimp only
  let δ₀ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀₁ : δ₀ ≤ 1 := min_le_right _ _
  obtain ⟨s, rep, round, hround, hnear⟩ :=
    process_input_quantizer (S := S) (show 0 < ε / 8 by positivity)
  let law := process_finite_input_law (μ.map round)
  obtain ⟨k, net, T, hBudget, hBad⟩ :=
    learn_twoQubitProcessWord_polynomial e zero hw fallbackWord law rep
      (show 0 < ε / 4 by positivity) hδ₀ hδ₀₁
  refine ⟨s, rep, round, k, net, T, hround, hBudget, fun G => ?_⟩
  let actual := processWordOutput e zero (List.ofFn G)
  let candidate := fun j : Fin k => processWordOutput e zero (List.ofFn (net j))
  let bad (j : Fin k) := ε ≤ ∫ ρ, ((actual ρ).m - (candidate j ρ).m).traceNorm ∂μ
  let roundedBad (j : Fin k) :=
    ε / 4 ≤ law.expect (fun i => TrDistance (actual (rep i)) (candidate j (rep i)))
  have himp (j : Fin k) (hj : bad j) : roundedBad j := by
    have hpop := process_round_population_loss e zero (List.ofFn G) (List.ofFn (net j))
      μ rep round hround (fun ρ => (hnear ρ).le)
    have heq : (∫ ρ, ((actual ρ).m - (candidate j ρ).m).traceNorm ∂μ) =
        2 * ∫ ρ, TrDistance (actual ρ) (candidate j ρ) ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun ρ => by unfold TrDistance; ring
    change ε ≤ (∫ ρ, ((actual ρ).m - (candidate j ρ).m).traceNorm ∂μ) at hj
    rw [heq] at hj
    change (∫ ρ, TrDistance (actual ρ) (candidate j ρ) ∂μ) ≤
      law.expect (fun i => TrDistance (actual (rep i)) (candidate j (rep i))) + 2 * (ε / 8) at hpop
    change ε / 4 ≤ law.expect (fun i => TrDistance (actual (rep i)) (candidate j (rep i)))
    linarith only [hj, hpop]
  let weight := fun record => (T record).eventWeight
    ((MState.piProd (fun i => actual (rep (record i)))).npow _) bad
  change (∫ x, weight (fun i => round (x i)) ∂(Measure.pi fun _ => μ)) ≤ δ
  rw [process_round_record_integral μ round hround weight]
  refine le_trans ?_ ((hBad G).trans (min_le_left _ _))
  apply Finset.sum_le_sum
  intro record _
  exact mul_le_mul_of_nonneg_left ((T record).eventWeight_mono _ bad roundedBad himp)
    (Finset.prod_nonneg fun i _ => law.nonneg (record i))

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
