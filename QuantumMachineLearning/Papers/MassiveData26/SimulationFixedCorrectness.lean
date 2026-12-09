module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationSegmentComparison
import Mathlib.Tactic.Linarith

/-!

# Fixed-address correctness of the modified NOPE simulator

The one-round comparison is applied at each continuing state of the
actual recursive execution. The remaining error is bounded against
the conditional law of the same ideal encoding pair. The last segment
uses the unpruned active marginal.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- The actual accumulated error of E.3.3 with the random addresses and
alternating segments fixed. Each nonterminal round contributes its
readout and stopping error; the terminal one contributes its active
marginal error. -/
theorem fixedModifiedOutput_expect_gap_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1)
    (segments : List (List (Fin M))) (last : List (Fin M))
    (f : Option Bool → ℝ) (hf₀ : ∀ y, 0 ≤ f y) (hf₁ : ∀ y, f y ≤ 1)
    (state : task.FixedSimulationState params S) (h : state.agreesOffFree oracle)
    (hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    (fixedModifiedOutputLaw machine address oracle cutoff segments last (some state)).expect f -
      (state.fixedIdealOutputLaw machine address segments last oracle hv).expect f ≤
      (segments.length : ℝ) * (2 * (2 : ℝ) ^ (-params.γ * b) + cutoff) +
        (2 : ℝ) ^ (-params.γ * b) := by
  let θ := (2 : ℝ) ^ (-params.γ * b)
  let ε := 2 * θ + cutoff
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  induction segments generalizing state with
  | nil =>
    rw [fixedModifiedOutputLaw_nil, FixedSimulationState.fixedIdealOutputLaw]
    let read := fun table : task.SideTable =>
      some (machine.answer (machine.runFixedSituation last state.memory address state.situation table))
    let p := uniformOnSupport state.active state.active_nonempty
    let q := state.idealPairLaw oracle hv
    simp only [List.length_nil, Nat.cast_zero, zero_mul, zero_add]
    change (observe p read).expect f - (observe q (read ∘ Prod.fst)).expect f ≤ θ
    rw [← observe_comp_readout q Prod.fst read, observe_expect, observe_expect]
    obtain ⟨_, hTV⟩ := state.idealActiveLaw_tv_le oracle h params.γ
      params.gamma_pos.le params.marginal_density_budget
    exact (bounded_expect_gap_le_tv p (state.idealActiveLaw oracle hv) (f ∘ read)
      (fun a => hf₀ (read a)) (fun a => hf₁ (read a))).trans hTV
  | cons layers rest ih =>
    let J := state.segmentCoupling machine layers address oracle hv
    let bad := state.segmentCouplingBad machine layers address cutoff
    let future := fun label : Option (Fin (2 ^ S) × task.SimulationCellIndex) =>
      (fixedModifiedOutputLaw machine address oracle cutoff rest last
        (label.bind fun k => (state.uncappedBranch machine layers address oracle cutoff k.1 k.2).next)).expect f
    let g := fun z => f (fixedIdealOutput machine address last (layers :: rest) state.situation state.memory z)
    let d := (rest.length : ℝ) * ε + θ
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hfuture (a : Option (Fin (2 ^ S) × task.SimulationCellIndex)) : future a ≤ 1 := by
      dsimp only [future]
      let L := fixedModifiedOutputLaw machine address oracle cutoff rest last
        (a.bind fun k => (state.uncappedBranch machine layers address oracle cutoff k.1 k.2).next)
      change L.expect f ≤ 1
      rw [FinDist.expect, ← L.sum_one]
      exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (L.nonneg y) (hf₁ y)
    have hleft : (observe J Prod.fst).expect future =
        (fixedModifiedOutputLaw machine address oracle cutoff (layers :: rest) last (some state)).expect f := by
      dsimp only [J]
      rw [FixedSimulationState.segmentCoupling, readoutCoupling_observe_fst, observe_expect,
        fixedModifiedOutputLaw_cons_expect]
      rfl
    have hright : (observe J Prod.snd).expect g =
        (state.fixedIdealOutputLaw machine address (layers :: rest) last oracle hv).expect f := by
      dsimp only [J]
      rw [FixedSimulationState.segmentCoupling, readoutCoupling_observe_snd,
        FixedSimulationState.fixedIdealOutputLaw, observe_expect]
    have hbad : eventMass J bad ≤ ε := by
      obtain ⟨_, hm⟩ := state.segmentCoupling_bad_le_of_agreesOffFree machine layers address oracle
        h cutoff hcutoff hunit
      refine le_trans ?_ hm
      unfold eventMass
      apply le_of_eq
      apply Finset.sum_congr
      · apply Finset.filter_congr
        intro z _
        obtain ⟨label, pair⟩ := z
        cases label <;> rfl
      · intro z _
        rfl
    have hstep := coupling_expect_gap_le J future g bad d hd hfuture
      (fun z => hf₀ (fixedIdealOutput machine address last (layers :: rest) state.situation state.memory z))
      (state.segmentCoupling_continuing_gap_le machine address oracle cutoff layers rest last h hv f d
        (fun next hn hnext => ih next hn hnext))
    rw [hleft, hright] at hstep
    refine hstep.trans ?_
    calc
      _ ≤ ε + d := add_le_add hbad le_rfl
      _ = _ := by
        change ε + ((rest.length : ℝ) * ε + θ) = ((layers :: rest).length : ℝ) * ε + θ
        simp only [List.length_cons, Nat.cast_succ]
        ring

/-- The fixed-address analogue of (477) before choosing numerical
simulation parameters. This compares the actual modified simulator's
output with the learner's output on a uniform valid encoding. -/
theorem fixedModifiedOutput_tv_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1)
    (segments : List (List (Fin M))) (last : List (Fin M))
    (state : task.FixedSimulationState params S) (h : state.agreesOffFree oracle)
    (hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    tvDist (fixedModifiedOutputLaw machine address oracle cutoff segments last (some state))
      (state.fixedIdealOutputLaw machine address segments last oracle hv) ≤
      (segments.length : ℝ) * (2 * (2 : ℝ) ^ (-params.γ * b) + cutoff) +
        (2 : ℝ) ^ (-params.γ * b) := by
  let p := fixedModifiedOutputLaw machine address oracle cutoff segments last (some state)
  let q := state.fixedIdealOutputLaw machine address segments last oracle hv
  let f (y : Option Bool) : ℝ := if q.prob y ≤ p.prob y then 1 else 0
  have hf₀ (y : Option Bool) : 0 ≤ f y := by dsimp only [f]; split <;> norm_num
  have hf₁ (y : Option Bool) : f y ≤ 1 := by dsimp only [f]; split <;> norm_num
  have he (r : FinDist (Option Bool)) :
      r.expect f = sideEventMass r (fun y => q.prob y ≤ p.prob y) := by
    simp only [FinDist.expect, f, mul_ite, mul_one, mul_zero, sideEventMass]
  change tvDist p q ≤ _
  rw [tvDist_positive_event, ← he p, ← he q]
  exact fixedModifiedOutput_expect_gap_le machine address oracle cutoff hcutoff hunit segments last f hf₀ hf₁ state h hv

/-- The output comparison applies from the initial unrestricted rectangle
and the learner's initial memory. -/
theorem initialFixedModifiedOutput_tv_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool) :
    let state := initialFixedSimulationState (params := params) situation machine.initial
    tvDist (fixedModifiedOutputLaw machine address oracle cutoff segments last (some state))
      (state.fixedIdealOutputLaw machine address segments last oracle
        (initialFixedSimulationState_valid_nonempty situation machine.initial oracle)) ≤
      (segments.length : ℝ) * (2 * (2 : ℝ) ^ (-params.γ * b) + cutoff) +
        (2 : ℝ) ^ (-params.γ * b) :=
  fixedModifiedOutput_tv_le machine address oracle cutoff hcutoff hunit segments last _
    (initialFixedSimulationState_agreesOffFree situation machine.initial oracle) _

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
