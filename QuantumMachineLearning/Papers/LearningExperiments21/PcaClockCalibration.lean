module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaSelectedEigenstate
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.OneShotChebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!

# Clock statistics for locating the top PCA eigenvalue

A clock measurement on the actual copy-based protocol has a
dimension-independent probability of reaching the vicinity of the top
eigenvalue. The probability of overshooting it is controlled by the same
clock resolution and copy error used in the thresholded preparation.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Papers.QuantumPCA14.FeatureReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (eventMass_compl)
open Qatlib.Concepts.FreshCopyExec.QpeConsumers
open Qatlib.Concepts.CopyEvolution.SelfTomography (qpeLabelDecode)
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout
open Qatlib.Concepts.HhlAlgorithms.SinEnvFilter.SinEnvelopeHHL
open Qatlib.Concepts.HhlAlgorithms.SinEnvProgram.SinEnvelopeHHLConsumers (sinEnvelopePhaseCircuit)
open Qatlib.Concepts.HspRecovery.SieveLaw (normalizedPositiveBranch)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)

noncomputable section
@[expose] public section

/-- The clock law of the actual finite-copy sine phase-estimation circuit. -/
def pcaClockLaw {D M n : ℕ} (hM : 2 ≤ M) (hn : 0 < n) (ρ : Operator D)
    (hρ : IsDensityOperator ρ) : FinDist (Fin M) where
  prob z := copyQPELabelMass D M (sineActual D M n hM ρ) z
  nonneg z := copyQPELabelMass_nonneg D M _ (sine_actual_error hM hn ρ hρ).1 z
  sum_one := by
    rw [copyQPELabelMass_sum, (sine_actual_error hM hn ρ hρ).2.1, Complex.one_re]

/-- A clock event has the same probability as the real trace of the
corresponding unnormalized data branch. -/
theorem pca_clock_event_mass {D M n : ℕ} (hM : 2 ≤ M) (hn : 0 < n)
    (ρ : Operator D) (hρ : IsDensityOperator ρ) (E : Finset (Fin M)) :
    (∑ z ∈ E, (pcaClockLaw hM hn ρ hρ).prob z) =
      (trace (sineSelected (n := n) hM ρ E)).re := by
  simp only [pcaClockLaw, sineSelected, selectClock, LinearMap.sum_apply, trace_sum,
    Complex.re_sum, dataBlock_mass]

private theorem event_mass_error {D M n : ℕ} (hM : 2 ≤ M) (hn : 0 < n)
    (ρ V : Operator D) (eig : Fin D → ℝ) (hρ : IsDensityOperator ρ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (hs : ρ = spectralState V eig)
    (E : Finset (Fin M)) :
    |(∑ z ∈ E, (pcaClockLaw hM hn ρ hρ).prob z) -
      ∑ i, eig i * keepProbability (fun j => sinEnvelopeKernel M (-eig j / 2)) E i| ≤
      8 * (M - 1 : ℕ) * Real.pi ^ 2 / (n : ℝ) := by
  let X := sineActual D M n hM ρ
  let Y := sineIdeal D M hM ρ
  have hx := sine_actual_error hM hn ρ hρ
  have hy := sine_ideal_density hM ρ hρ
  have hX : (∑ z ∈ E, (pcaClockLaw hM hn ρ hρ).prob z) = (trace (selectClock E X)).re := by
    exact pca_clock_event_mass hM hn ρ hρ E
  have hY : (trace (selectClock E Y)).re =
      ∑ i, eig i * keepProbability (fun j => sinEnvelopeKernel M (-eig j / 2)) E i := by
    change (trace (selectClock E (sineIdeal D M hM ρ))).re = _
    rw [sine_selected_spectral hM ρ V eig hV hs E, spectralState_trace _ _ hV, Complex.ofReal_re]
  rw [hX, ← hY, ← Complex.sub_re, ← trace_sub]
  exact ((Complex.abs_re_le_norm _).trans (Matrix.abs_trace_le_traceNorm _)).trans
    ((selectClock_error E X Y hx.1 hy.1 (hx.2.1.trans hy.2.symm)).trans hx.2.2)

/-- An actual clock label reaches within `2ε` from below the top
eigenvalue with probability at least `eig top - δ`. It overshoots the
top by more than `2ε` with probability at most `δ`. -/
theorem pca_clock_near_top {D : ℕ} (ρ V : Operator D) (eig : Fin D → ℝ)
    (hρ : IsDensityOperator ρ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hs : ρ = spectralState V eig) (top : Fin D) (htop : ∀ i, eig i ≤ eig top)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    let M := (sineSchedule ε δ).1
    let n := (sineSchedule ε δ).2
    let h := sineSchedule_valid ε δ hε hδ
    let P := pcaClockLaw (M := M) (n := n) h.1 h.2.1 ρ hρ
    eig top - δ ≤ ∑ z ∈ Finset.univ.filter (fun z => eig top - 2 * ε ≤ qpeLabelDecode M z), P.prob z ∧
      (∑ z ∈ Finset.univ.filter (fun z => eig top + 2 * ε < qpeLabelDecode M z), P.prob z) ≤ δ := by
  classical
  let M := (sineSchedule ε δ).1
  let n := (sineSchedule ε δ).2
  have h := sineSchedule_valid ε δ hε hδ
  let P := pcaClockLaw (M := M) (n := n) h.1 h.2.1 ρ hρ
  let high := Finset.univ.filter (fun z => eig top - 2 * ε ≤ qpeLabelDecode M z)
  let over := Finset.univ.filter (fun z => eig top + 2 * ε < qpeLabelDecode M z)
  let K := fun i => sinEnvelopeKernel M (-eig i / 2)
  change eig top - δ ≤ (∑ z ∈ high, P.prob z) ∧ (∑ z ∈ over, P.prob z) ≤ δ
  have he := spectrum_nonneg ρ V eig hρ hV hs
  have he₁ := spectrum_le_one ρ V eig hρ hV hs
  have hsum := spectrum_sum ρ V eig hρ hV hs
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by have := h.1; omega)
  have hden : 0 < (2 * Real.pi * (M : ℝ) * ε) ^ 2 := by positivity
  have htail (i : Fin D) :
      (∑ z ∈ Finset.univ.filter (fun z : Fin M =>
        ε ≤ phaseDistance (-eig i / 2) ((z.val : ℝ) / M)), ‖K i z‖ ^ 2) ≤ δ / 2 :=
    (sine_phase_tail M h.1 (-eig i / 2) ε hε).trans ((div_le_iff₀ hden).2 h.2.2.1)
  have hdecode (i : Fin D) (z : Fin M)
      (hz : phaseDistance (-eig i / 2) ((z.val : ℝ) / M) < ε) :
      |qpeLabelDecode M z - eig i| < 2 * ε := by
    have hl := eigenvalue_decode_lipschitz M h.1 (eig i) (he i) (he₁ i) z
    linarith
  have hhigh : 1 - δ / 2 ≤ keepProbability K high top := by
    have hc : (∑ z ∈ highᶜ, ‖K top z‖ ^ 2) ≤ δ / 2 := by
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) (htail top)
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp ?_⟩
      intro hz'
      apply (Finset.mem_compl.mp hz)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [(abs_lt.mp (hdecode top z hz')).1]⟩
    have hn := Finset.sum_add_sum_compl high (fun z => ‖K top z‖ ^ 2)
    rw [sin_envelope_kernel_normalized M (-eig top / 2) h.1] at hn
    change keepProbability K high top + _ = 1 at hn
    linarith
  have hover (i : Fin D) : keepProbability K over i ≤ δ / 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans (htail i)
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp ?_⟩
    intro hz'
    have hzOver := (Finset.mem_filter.mp hz).2
    linarith [(abs_lt.mp (hdecode i z hz')).2, htop i]
  have hcopy (E : Finset (Fin M)) :
      |(∑ z ∈ E, P.prob z) - ∑ i, eig i * keepProbability K E i| ≤ δ / 2 :=
    (event_mass_error h.1 h.2.1 ρ V eig hρ hV hs E).trans h.2.2.2
  have hp (i : Fin D) : 0 ≤ keepProbability K high i :=
    Finset.sum_nonneg (fun z _ => sq_nonneg ‖K i z‖)
  constructor
  · have hweight : eig top * (1 - δ / 2) ≤ ∑ i, eig i * keepProbability K high i :=
      (mul_le_mul_of_nonneg_left hhigh (he top)).trans
        (Finset.single_le_sum (fun i _ => mul_nonneg (he i) (hp i)) (Finset.mem_univ top))
    have hb := (abs_le.mp (hcopy high)).1
    have hmul := mul_le_mul_of_nonneg_right (he₁ top) (show 0 ≤ δ / 2 by positivity)
    nlinarith only [hweight, hb, hmul]
  · have hweight : (∑ i, eig i * keepProbability K over i) ≤ δ / 2 := by
      calc
        _ ≤ ∑ i, eig i * (δ / 2) :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hover i) (he i))
        _ = δ / 2 := by rw [← Finset.sum_mul, hsum, one_mul]
    linarith [(abs_le.mp (hcopy over)).2]


private theorem event_expect {X : Type*} [Fintype X] (P : FinDist X)
    (E : X → Prop) [DecidablePred E] :
    eventMass P E = P.expect (fun x => if E x then 1 else 0) := by
  rw [eventMass, Finset.sum_filter, FinDist.expect]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

private theorem repeated_miss {m M : ℕ} (P : FinDist (Fin M))
    (E : Fin M → Prop) [DecidablePred E] :
    eventMass (independent (fun _ : Fin m => P)) (fun x => ∀ i, ¬ E (x i)) =
      (1 - eventMass P E) ^ m := by
  classical
  have hfun (x : Fin m → Fin M) :
      (if (∀ i, ¬ E (x i)) then 1 else 0 : ℝ) =
        ∏ i, (if ¬ E (x i) then 1 else 0 : ℝ) := by
    by_cases hx : ∀ i, ¬ E (x i)
    · simp [hx]
    · obtain ⟨i, hi⟩ := not_forall.mp hx
      have hz : (∏ i, (if ¬ E (x i) then 1 else 0 : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      rw [ite_eq_right hx, hz]
  calc
    _ = (independent (fun _ : Fin m => P)).expect
        (fun x => ∏ i, (if ¬ E (x i) then 1 else 0 : ℝ)) := by
      rw [event_expect]
      exact congrArg _ (funext hfun)
    _ = ∏ _ : Fin m, eventMass P (fun z => ¬ E z) := by
      rw [independent_expect_product (fun _ : Fin m => P)
        (fun (_ : Fin m) z => if ¬ E z then (1 : ℝ) else 0)]
      simp only [event_expect]
    _ = _ := by
      have h := eventMass_compl P E
      rw [show eventMass P (fun z => ¬ E z) = 1 - eventMass P E by linarith, Finset.prod_const]
      simp

private theorem repeated_any {m M : ℕ} (P : FinDist (Fin M))
    (E : Fin M → Prop) [DecidablePred E] :
    eventMass (independent (fun _ : Fin m => P)) (fun x => ∃ i, E (x i)) ≤
      (m : ℝ) * eventMass P E := by
  classical
  let f (z : Fin M) : ℝ := if E z then 1 else 0
  let Q := independent (fun _ : Fin m => P)
  have hf (z : Fin M) : 0 ≤ f z := by dsimp [f]; split <;> norm_num
  have hpoint (x : Fin m → Fin M) :
      (if (∃ i, E (x i)) then 1 else 0 : ℝ) ≤ ∑ i, f (x i) := by
    split
    · rename_i hx
      obtain ⟨i, hi⟩ := hx
      exact (show (1 : ℝ) = f (x i) by simp [f, hi]).le.trans
        (Finset.single_le_sum (fun j _ => hf (x j)) (Finset.mem_univ i))
    · exact Finset.sum_nonneg (fun i _ => hf (x i))
  calc
    _ = Q.expect (fun x => if (∃ i, E (x i)) then 1 else 0) := event_expect _ _
    _ ≤ Q.expect (fun x => ∑ i, f (x i)) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (Q.nonneg x))
    _ = ∑ _ : Fin m, eventMass P E := by
      rw [expect_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (independent (fun _ : Fin m => P)).expect (fun x => f (x i)) = _
      rw [independent_expect_coord (fun _ : Fin m => P) i f, event_expect]
    _ = _ := by simp

/-- The maximum of the decoded clock labels from a nonempty record. -/
def pcaClockMax {M m : ℕ} (x : Fin (m + 1) → Fin M) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => qpeLabelDecode M (x i))

/-- Independent clock runs locate the top eigenvalue without a known threshold.
The probability of missing the top decays geometrically with the number
of runs. The overshoot term grows at most linearly in that number. -/
theorem pca_clock_max_error {D : ℕ} (ρ V : Operator D) (eig : Fin D → ℝ)
    (hρ : IsDensityOperator ρ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hs : ρ = spectralState V eig) (top : Fin D) (htop : ∀ i, eig i ≤ eig top)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (m : ℕ) :
    let h := sineSchedule_valid ε δ hε hδ
    let P := pcaClockLaw h.1 h.2.1 ρ hρ
    let Q := independent (fun _ : Fin (m + 1) => P)
    eventMass Q (fun x => 2 * ε < |pcaClockMax x - eig top|) ≤
      (1 - eig top + δ) ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * δ := by
  classical
  let h := sineSchedule_valid ε δ hε hδ
  let M := (sineSchedule ε δ).1
  let P := pcaClockLaw h.1 h.2.1 ρ hρ
  let Q := independent (fun _ : Fin (m + 1) => P)
  let A (z : Fin M) := eig top - 2 * ε ≤ qpeLabelDecode M z
  let B (z : Fin M) := eig top + 2 * ε < qpeLabelDecode M z
  let low (x : Fin (m + 1) → Fin M) := ∀ i, ¬ A (x i)
  let over (x : Fin (m + 1) → Fin M) := ∃ i, B (x i)
  change eventMass Q (fun x => 2 * ε < |pcaClockMax x - eig top|) ≤ _
  obtain ⟨hA, hB⟩ := pca_clock_near_top ρ V eig hρ hV hs top htop ε δ hε hδ
  change eig top - δ ≤ eventMass P A at hA
  change eventMass P B ≤ δ at hB
  have hlower : eventMass Q low ≤ (1 - eig top + δ) ^ (m + 1) := by
    change eventMass (independent (fun _ : Fin (m + 1) => P)) (fun x => ∀ i, ¬ A (x i)) ≤ _
    rw [repeated_miss]
    have hc := eventMass_compl P A
    have hp := eventMass_nonneg P (fun z => ¬ A z)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hupper : eventMass Q over ≤ ((m + 1 : ℕ) : ℝ) * δ :=
    (repeated_any P B).trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  have hsplit (x : Fin (m + 1) → Fin M) (hx : 2 * ε < |pcaClockMax x - eig top|) :
      low x ∨ over x := by
    by_cases hu : eig top + 2 * ε < pcaClockMax x
    · right
      by_contra hc
      have hu' : pcaClockMax x ≤ eig top + 2 * ε :=
        Finset.sup'_le _ _ (fun i _ => le_of_not_gt (fun hi => hc ⟨i, hi⟩))
      exact (not_lt_of_ge hu') hu
    · left
      intro i hi
      have hi' : qpeLabelDecode M (x i) ≤ pcaClockMax x :=
        Finset.le_sup' (fun j => qpeLabelDecode M (x j)) (Finset.mem_univ i)
      have hlo : eig top - 2 * ε ≤ pcaClockMax x := (show _ ≤ qpeLabelDecode M (x i) from hi).trans hi'
      have hclose : |pcaClockMax x - eig top| ≤ 2 * ε :=
        abs_le.mpr ⟨by linarith, by linarith [le_of_not_gt hu]⟩
      exact (not_lt_of_ge hclose) hx
  exact (eventMass_mono Q _ _ hsplit).trans
    ((eventMass_or_le Q low over).trans (add_le_add hlower hupper))


/-- Subtracting half the promised gap from a calibrated clock estimate
gives a threshold with enough margin to prepare the principal state. -/
theorem pca_clock_calibrated_top_eigenstate {D m : ℕ}
    (ρ V : Operator D) (eig : Fin D → ℝ) (hρ : IsDensityOperator ρ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (hs : ρ = spectralState V eig)
    (top : Fin D) (g δ : ℝ) (hg : 0 < g) (hδ : 0 < δ) (hmass : δ < eig top)
    (hgap : ∀ i ≠ top, eig i ≤ eig top - g)
    (x : Fin (m + 1) → Fin (sineSchedule (g / 16) δ).1)
    (hx : |pcaClockMax x - eig top| ≤ 2 * (g / 16)) :
    let ε := g / 16
    let M := (sineSchedule ε δ).1
    let n := (sineSchedule ε δ).2
    let hM := (sineSchedule_valid ε δ (by positivity) hδ).1
    let kept := sineSelected (n := n) hM ρ (principalLabels M (pcaClockMax x - g / 2))
    0 < kept.trace.re ∧
    IsDensityOperator (normalizedPositiveBranch kept) ∧
    (normalizedPositiveBranch kept - outerProduct (fun j => V j top)).traceNorm ≤ 2 * δ / eig top ∧
    copyQPEProgramResources n (sinEnvelopePhaseCircuit (I := Fin D) M hM) =
      ((M - 1) * n, (M - 1) * n, (M - 1) * n, 0) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hx
  apply pca_selected_top_eigenstate ρ V eig hρ hV hs top (pcaClockMax x - g / 2) (g / 16) δ
    (by positivity) hδ hmass
  · linarith
  · intro i hi
    linarith [hgap i hi]


/-- On a successful calibration record the thresholded circuit retains
probability at least the top eigenvalue minus the phase-estimation error. -/
theorem pca_clock_calibrated_acceptance {D m : ℕ}
    (ρ V : Operator D) (eig : Fin D → ℝ) (hρ : IsDensityOperator ρ)
    (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ) (hs : ρ = spectralState V eig)
    (top : Fin D) (htop : ∀ i, eig i ≤ eig top)
    (g δ : ℝ) (hg : 0 < g) (hδ : 0 < δ)
    (x : Fin (m + 1) → Fin (sineSchedule (g / 16) δ).1)
    (hx : |pcaClockMax x - eig top| ≤ 2 * (g / 16)) :
    let H := sineSchedule_valid (g / 16) δ (by positivity) hδ
    let E := principalLabels (sineSchedule (g / 16) δ).1 (pcaClockMax x - g / 2)
    eig top - δ ≤ (trace (sineSelected (n := (sineSchedule (g / 16) δ).2) H.1 ρ E)).re := by
  classical
  let ε := g / 16
  let M := (sineSchedule ε δ).1
  let n := (sineSchedule ε δ).2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have H := sineSchedule_valid ε δ hε hδ
  let E := principalLabels M (pcaClockMax x - g / 2)
  let U := Finset.univ.filter (fun z : Fin M => eig top - 2 * ε ≤ qpeLabelDecode M z)
  change eig top - δ ≤ (trace (sineSelected (n := n) H.1 ρ E)).re
  have hU : U ⊆ E := by
    intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp [ε] at hz'
    linarith [(abs_le.mp hx).2]
  have hnear := (pca_clock_near_top ρ V eig hρ hV hs top htop ε δ hε hδ).1
  rw [← pca_clock_event_mass H.1 H.2.1 ρ hρ E]
  exact hnear.trans (Finset.sum_le_sum_of_subset_of_nonneg hU
    (fun z _ _ => (pcaClockLaw H.1 H.2.1 ρ hρ).nonneg z))

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
