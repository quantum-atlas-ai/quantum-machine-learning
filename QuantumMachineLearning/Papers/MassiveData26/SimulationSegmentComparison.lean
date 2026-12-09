module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationCouplingAccounting

/-!

# The continuing branches of the actual E.24 simulator

The ideal fixed-address learner uses a single encoded pair throughout
the segments. A common readout makes its new memory and orientation
agree with the actual simulator. Its contribution on that branch uses
the uniform ideal posterior of the next simulator rectangle.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling (coupling coupling_row)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_expect observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Run the learner on one ideal pair and the prescribed alternating
segments. The pair is in active-first order at the current segment. -/
def fixedIdealOutput (machine : task.Machine M S) (address : Fin M → Fin N)
    (last : List (Fin M)) : List (List (Fin M)) → Bool → Fin (2 ^ S) →
      (task.SideTable × task.SideTable) → Option Bool
  | [], situation, memory, z =>
      some (machine.answer (machine.runFixedSituation last memory address situation z.1))
  | layers :: rest, situation, memory, z =>
      fixedIdealOutput machine address last rest (!situation)
        (machine.runFixedSituation layers memory address situation z.1) (z.2, z.1)

/-- The ideal terminal output in a rectangle of valid pairs. -/
def FixedSimulationState.fixedIdealOutputLaw (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (address : Fin M → Fin N)
    (segments : List (List (Fin M))) (last : List (Fin M)) (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    FinDist (Option Bool) :=
  observe (state.idealPairLaw oracle h)
    (fixedIdealOutput machine address last segments state.situation state.memory)

/-- The actual modified simulator's output, using its recursively sampled
trace and the terminal learner readout. -/
def fixedModifiedOutputLaw (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (segments : List (List (Fin M))) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) : FinDist (Option Bool) :=
  let E := executeFixedSimulation machine address oracle cutoff segments state
  observe (conditionalPairLaw E.rounds.law (fun w => fixedTerminalOutputLaw machine last address (E.final w))) Prod.snd

/-- At the terminal segment, the simulated learner draws the last active
table directly. -/
theorem fixedModifiedOutputLaw_nil (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff : ℝ) (last : List (Fin M))
    (state : Option (task.FixedSimulationState params S)) :
    fixedModifiedOutputLaw machine address oracle cutoff [] last state =
      fixedTerminalOutputLaw machine last address state := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro z
  rw [fixedModifiedOutputLaw, observe_mass, Fintype.sum_prod_type_right]
  let E := executeFixedSimulation machine address oracle cutoff [] state
  let L := fixedTerminalOutputLaw machine last address state
  change (∑ y : Option Bool, ∑ w : SimulationTrace (Fin (2 ^ S)) task.SimulationCellIndex 0,
    if y = z then E.rounds.law.prob w * L.prob y else 0) = L.prob z
  have hsum (y : Option Bool) :
      (∑ w, if y = z then E.rounds.law.prob w * L.prob y else 0) =
        if y = z then L.prob y else 0 := by
    by_cases hy : y = z
    · simp only [hy, ite_true, ← Finset.sum_mul, E.rounds.law.sum_one, one_mul]
    · simp only [hy, ite_false, Finset.sum_const_zero]
  refine (Finset.sum_congr rfl (fun y _ => hsum y)).trans ?_
  simp

/-- Taking an expectation of the actual modified output commutes with
the simulators' first memory and cell draws. -/
theorem fixedModifiedOutputLaw_cons_expect (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool) (cutoff : ℝ)
    (layers : List (Fin M)) (rest : List (List (Fin M))) (last : List (Fin M)) (f : Option Bool → ℝ) :
    (fixedModifiedOutputLaw machine address oracle cutoff (layers :: rest) last (some state)).expect f =
      (conditionalPairLaw (state.messageLaw machine layers address) (state.paddedCellLaw machine layers address)).expect
        (fun label => (fixedModifiedOutputLaw machine address oracle cutoff rest last
          (state.uncappedBranch machine layers address oracle cutoff label.1 label.2).next).expect f) := by
  simp only [fixedModifiedOutputLaw, observe_expect, conditionalPairLaw_expect]
  let K := fixedSimulationKernel machine layers address oracle cutoff (some state)
  let tail x j := executeFixedSimulation machine address oracle cutoff rest (K.branch x j).next
  change ((SimulationRounds.round K.message K.cell (fun x j => (tail x j).rounds)).law.expect
    (fun w => (fixedTerminalOutputLaw machine last address ((tail w.1 w.2.1).final w.2.2)).expect (fun z => f z))) = _
  rw [SimulationRounds.round_expect]
  rfl

/-- The failure event from the coupled simulator readout, including the
actual suffix check. -/
def FixedSimulationState.segmentCouplingBad (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N) (cutoff : ℝ)
    (z : Option (Fin (2 ^ S) × task.SimulationCellIndex) × (task.SideTable × task.SideTable)) : Prop :=
  z.1 ≠ state.segmentReadout machine layers address z.2.1 ∨
    match z.1 with
    | none => False
    | some (x, j) => state.paddedSuffix machine layers address x j < cutoff

/-- The simulator has zero mass on an absent readout label. -/
private theorem FixedSimulationState.segmentCoupling_none (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty)
    (z : task.SideTable × task.SideTable) :
    (state.segmentCoupling machine layers address oracle h).prob (none, z) = 0 := by
  let p := observe (conditionalPairLaw (state.messageLaw machine layers address)
    (state.paddedCellLaw machine layers address)) some
  let q := state.idealPairLaw oracle h
  let read := fun w : task.SideTable × task.SideTable => state.segmentReadout machine layers address w.1
  let C := coupling p (observe q read)
  have hp : p.prob none = 0 := by
    dsimp only [p]
    rw [observe_mass]
    simp
  have hC : C.prob (none, read z) ≤ p.prob none := by
    rw [← coupling_row p (observe q read) none]
    exact Finset.single_le_sum (fun k _ => C.nonneg (none, k)) (Finset.mem_univ (read z))
  have hz : C.prob (none, read z) = 0 := le_antisymm (hC.trans_eq hp) (C.nonneg _)
  change C.prob (none, read z) * (q.prob z / (observe q read).prob (read z)) = 0
  rw [hz, zero_mul]

/-- A continuing coupled branch compares any suffix payoff with the
same first memory observation on the two sides. The conditional law
of the valid encoding pair is carried into the actual next state. -/
theorem FixedSimulationState.segmentCoupling_continuing_cost_le (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool) (cutoff : ℝ)
    (layers : List (Fin M))
    (h : state.agreesOffFree oracle)
    (hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty)
    (future : Option (Fin (2 ^ S) × task.SimulationCellIndex) → ℝ)
    (nextCost : Fin (2 ^ S) → (task.SideTable × task.SideTable) → ℝ) (d : ℝ)
    (htail : ∀ (x : Fin (2 ^ S)) (k : task.SimulationCellIndex) (next : task.FixedSimulationState params S),
      (state.uncappedBranch machine layers address oracle cutoff x k).next = some next →
      next.agreesOffFree oracle → next.situation = !state.situation → next.memory = x →
      ∀ hn, future (some (x, k)) - (next.idealPairLaw oracle hn).expect (nextCost x) ≤ d)
    (a : Option (Fin (2 ^ S) × task.SimulationCellIndex)) :
    let bad := state.segmentCouplingBad machine layers address cutoff
    let J := state.segmentCoupling machine layers address oracle hv
    let g := fun z : task.SideTable × task.SideTable =>
      nextCost (machine.runFixedSituation layers state.memory address state.situation z.1) (z.2, z.1)
    (∑ z, if bad (a, z) then 0 else J.prob (a, z) * (future a - g z)) ≤
      d * ∑ z, if bad (a, z) then 0 else J.prob (a, z) := by
  intro bad J g
  cases a with
  | none =>
    have hz (z : task.SideTable × task.SideTable) : J.prob (none, z) = 0 :=
      state.segmentCoupling_none machine layers address oracle hv z
    simp only [hz, zero_mul, ite_self, Finset.sum_const_zero, mul_zero, le_refl]
  | some a =>
    obtain ⟨x, k⟩ := a
    let read := state.segmentReadout machine layers address
    by_cases hr : ∃ y, read y = some (x, k)
    · obtain ⟨y, hy⟩ := hr
      have hypruned : y ∈ state.pruned := by
        by_contra hn
        simp [read, FixedSimulationState.segmentReadout, hn] at hy
      obtain ⟨hp, j, hj⟩ := state.exists_segmentReadout machine layers address y hypruned
      have he := Option.some.inj (hy.symm.trans hj)
      have hx := congrArg Prod.fst he
      change x = machine.runFixedSituation layers state.memory address state.situation y at hx
      subst x
      have hk := congrArg Prod.snd he
      let x := machine.runFixedSituation layers state.memory address state.situation y
      change k = j.castLE (state.partition_fits machine layers address x) at hk
      subst k
      let k := j.castLE (state.partition_fits machine layers address x)
      let a : Option (Fin (2 ^ S) × task.SimulationCellIndex) := some (x, k)
      have hs : state.paddedSuffix machine layers address x k =
          state.suffixProbability machine layers address x j.val := by
        rw [FixedSimulationState.paddedSuffix, ite_eq_left ⟨hp, j.isLt⟩]
        all_goals rfl
      by_cases hcut : cutoff ≤ state.suffixProbability machine layers address x j.val
      · let next := (state.updateAfterCell machine layers address oracle x hp j).next.getD state
        have hn : (state.updateAfterCell machine layers address oracle x hp j).next = some next := rfl
        have hagree := state.updateAfterCell_agreesOffFree machine layers address oracle h x hp j next hn
        obtain ⟨hnv, _⟩ := next.idealActiveLaw_tv_le oracle hagree params.γ
          params.gamma_pos.le params.marginal_density_budget
        have hexe : (state.uncappedBranch machine layers address oracle cutoff x k).next = some next := by
          have hidx : k.val < (state.observedPartition machine layers address x).cellWeights.length := j.isLt
          have hc : cutoff ≤ state.suffixProbability machine layers address x k.val := hcut
          rw [FixedSimulationState.uncappedBranch, dite_eq_left hp, dite_eq_left hidx, ite_eq_left hc]
          exact hn
        let q := state.idealPairLaw oracle hv
        let p := observe (conditionalPairLaw (state.messageLaw machine layers address)
          (state.paddedCellLaw machine layers address)) some
        let C := coupling p (observe q (fun z => read z.1))
        let nextG := nextCost x
        have hbad (z : task.SideTable × task.SideTable) : bad (a, z) ↔ a ≠ read z.1 := by
          change a ≠ read z.1 ∨ state.paddedSuffix machine layers address x k < cutoff ↔ _
          rw [hs]
          exact or_iff_left (not_lt.mpr hcut)
        have hweight (z : task.SideTable × task.SideTable) :
            (if bad (a, z) then 0 else J.prob (a, z)) =
              C.prob (a, a) * (next.idealPairLaw oracle hnv).prob (z.2, z.1) := by
          have hm := state.segmentCoupling_branch_mass machine layers address oracle hv x hp j
            (show (((state.updateAfterCell machine layers address oracle x hp j).next.map
              (fun s => task.orientedRectangle s.situation oracle s.active s.inactive)).getD ∅).Nonempty by
              rw [hn]; exact hnv) a z
          have hm' : (if read z.1 = a then J.prob (a, z) else 0) =
              C.prob (a, a) * (next.idealPairLaw oracle hnv).prob (z.2, z.1) := hm
          rw [← hm']
          by_cases hz : read z.1 = a
          · rw [ite_eq_right (fun hb => (hbad z).mp hb hz.symm), ite_eq_left hz]
          · rw [ite_eq_left ((hbad z).mpr (Ne.symm hz)), ite_eq_right hz]
        have hnext (z : task.SideTable × task.SideTable) (hz : ¬bad (a, z)) :
            g z = nextG (z.2, z.1) := by
          have hread : read z.1 = a := (not_ne_iff.mp (fun hn => hz ((hbad z).mpr hn))).symm
          have hcell := (state.segmentReadout_eq_some_iff machine layers address x j z.1).mp hread
          have hD := (mem_liftTableSupport.mp hcell).1
          have hm := ((state.mem_observedSupport machine layers address x z.1).mp hD).2
          change nextCost (machine.runFixedSituation layers state.memory address state.situation z.1)
            (z.2, z.1) = nextG (z.2, z.1)
          rw [hm]
        have htail' : future a - (next.idealPairLaw oracle hnv).expect nextG ≤ d :=
          htail x k next hexe hagree rfl rfl hnv
        exact continuing_branch_gap_le (fun z => J.prob (a, z)) (fun z => bad (a, z))
          (C.prob (a, a)) (future a) d (next.idealPairLaw oracle hnv)
          (Equiv.prodComm task.SideTable task.SideTable) g nextG (C.nonneg _) hweight hnext htail'
      · have hz (z : task.SideTable × task.SideTable) : bad (a, z) := by
          apply Or.inr
          change state.paddedSuffix machine layers address x k < cutoff
          rw [hs]
          exact lt_of_not_ge hcut
        change (∑ z, if bad (a, z) then 0 else J.prob (a, z) * (future a - g z)) ≤
          d * ∑ z, if bad (a, z) then 0 else J.prob (a, z)
        simp only [hz, ite_true, Finset.sum_const_zero, mul_zero, le_refl]
    · have hz (z : task.SideTable × task.SideTable) : bad (some (x, k), z) :=
        Or.inl fun hread => hr ⟨z.1, hread.symm⟩
      simp only [hz, ite_true, Finset.sum_const_zero, mul_zero, le_refl]

/-- The continuing branch bound for the final Boolean payoff. -/
theorem FixedSimulationState.segmentCoupling_continuing_gap_le (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (address : Fin M → Fin N) (oracle : Fin N → Bool) (cutoff : ℝ)
    (layers : List (Fin M)) (rest : List (List (Fin M))) (last : List (Fin M))
    (h : state.agreesOffFree oracle)
    (hv : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty)
    (f : Option Bool → ℝ) (d : ℝ)
    (htail : ∀ next : task.FixedSimulationState params S, next.agreesOffFree oracle →
      ∀ hn, (fixedModifiedOutputLaw machine address oracle cutoff rest last (some next)).expect f -
        (next.fixedIdealOutputLaw machine address rest last oracle hn).expect f ≤ d)
    (a : Option (Fin (2 ^ S) × task.SimulationCellIndex)) :
    let bad := state.segmentCouplingBad machine layers address cutoff
    let J := state.segmentCoupling machine layers address oracle hv
    let future := fun label =>
      (fixedModifiedOutputLaw machine address oracle cutoff rest last
        (label.bind fun k => (state.uncappedBranch machine layers address oracle cutoff k.1 k.2).next)).expect f
    let g := fun z => f (fixedIdealOutput machine address last (layers :: rest) state.situation state.memory z)
    (∑ z, if bad (a, z) then 0 else J.prob (a, z) * (future a - g z)) ≤
      d * ∑ z, if bad (a, z) then 0 else J.prob (a, z) := by
  let future := fun label : Option (Fin (2 ^ S) × task.SimulationCellIndex) =>
    (fixedModifiedOutputLaw machine address oracle cutoff rest last
      (label.bind fun k => (state.uncappedBranch machine layers address oracle cutoff k.1 k.2).next)).expect f
  let nextCost := fun x z => f (fixedIdealOutput machine address last rest (!state.situation) x z)
  apply state.segmentCoupling_continuing_cost_le machine address oracle cutoff layers h hv future nextCost d _ a
  intro x k next hexe hagree hs hm hn
  have ht := htail next hagree hn
  rw [FixedSimulationState.fixedIdealOutputLaw, observe_expect, hs, hm] at ht
  change (fixedModifiedOutputLaw machine address oracle cutoff rest last
    (state.uncappedBranch machine layers address oracle cutoff x k).next).expect f - _ ≤ d
  rw [hexe]
  exact ht

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
