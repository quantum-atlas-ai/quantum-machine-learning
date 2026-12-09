module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationExecution
import Mathlib.Tactic.Linarith

/-!

# Query charges on the executed trace of Algorithm 3

The path certificate uses the state and cell drawn by the execution.
It charges the cardinality of the query set carried by the same branch.
The suffix stop has zero query cost, and deterministic padding retains
that cost after the simulator halts.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Deficiency of the live rectangle. Once the simulator stops, the
padded state has deficiency zero and consumes no further queries. -/
def fixedSimulationDeficiency : Option (task.FixedSimulationState params S) → ℝ
  | none => 0
  | some state => rectangleDeficiency state.active state.inactive state.free

theorem fixedSimulationDeficiency_nonneg (state : Option (task.FixedSimulationState params S)) :
    0 ≤ fixedSimulationDeficiency state := by
  cases state with
  | none => exact le_rfl
  | some state => exact rectangleDeficiency_nonneg _ _ _ state.active_nonempty state.inactive_nonempty

/-- Each atom in a finite probability law has mass at most one. -/
theorem finiteMass_le_one {X : Type} [Fintype X] (p : FinDist X) (x : X) : p.prob x ≤ 1 := by
  rw [← p.sum_one]
  exact Finset.single_le_sum (fun y _ => p.nonneg y) (Finset.mem_univ x)

private theorem log_inverse_nonneg {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) :
    0 ≤ Real.logb 2 p⁻¹ :=
  Real.logb_nonneg (by norm_num) ((one_le_inv₀ hp).mpr hp₁)

private theorem liftedSupport_card_le {I C : Type*} (F : Finset I)
    (D : Finset (I → C)) (U : Finset (F → C)) :
    (liftTableSupport F D U).card ≤ D.card :=
  Finset.card_filter_le _ _

/-- The actual continuing branch satisfies the single-round charge
bound, with its observed-state probability and selected suffix. -/
theorem FixedSimulationState.updateAfterCell_charge (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (observed : Fin (2 ^ S))
    (hp : 0 < (state.messageLaw machine layers address).prob observed)
    (j : Fin (state.observedPartition machine layers address observed).cellWeights.length) :
    let q := state.suffixProbability machine layers address observed j.val
    let B := state.updateAfterCell machine layers address oracle observed hp j
    0 < q ∧ q ≤ 1 ∧
      fixedSimulationDeficiency B.next ≤ fixedSimulationDeficiency (some state) +
        Real.logb 2 ((state.messageLaw machine layers address).prob observed)⁻¹ +
        Real.logb 2 q⁻¹ + 2 - ((1 - params.δ) * b - 1) * B.queried.card := by
  intro q B
  let D := state.observedSupport machine layers address observed
  let P := state.observedPartition machine layers address observed
  let cell := P.selectCell j
  let U := liftTableSupport state.free D cell.suffix
  have hD := state.observedSupport_nonempty machine layers address observed hp
  have hDpos : (0 : ℝ) < D.card := by exact_mod_cast hD.card_pos
  have hq : q = (U.card : ℝ) / D.card := by
    change (P.cellWeights.drop j.val).sum / (D.card : ℝ) = _
    rw [(P.selected_lifted_weights state.free D j).2]
  have hq₁ : q ≤ 1 := by
    rw [hq, div_le_iff₀ hDpos, one_mul]
    exact_mod_cast liftedSupport_card_le state.free D cell.suffix
  have H := task.fixedSimulationRound_spec_of_parityBound params.parity_bound params.size_ge_two machine layers state.memory
    observed address state.situation oracle params.c_ge_four params.eps_pos params.eps_le_one
    params.gamma_pos params.gamma_width params.eps_width params.width_bound params.density_le_one
    params.density_sum params.δ state.active_nonempty state.inactive_nonempty state.active_dense
    state.inactive_dense hD P j
  refine ⟨H.2.2.2.2.2.2.1, hq₁, ?_⟩
  let J := liftFixedCoordinates state.free cell.part.fixed
  let values := fillFreeTable state.free cell.part.value (fun _ _ => false)
  let C := densityFiber U J values
  let R := task.restrictQueriedValues state.situation J values oracle state.inactive
  have hswap : fixedSimulationDeficiency B.next = rectangleDeficiency C R (state.free \ J) := by
    change tableDeficiency R (state.free \ J) + tableDeficiency C (state.free \ J) =
      tableDeficiency C (state.free \ J) + tableDeficiency R (state.free \ J)
    exact add_comm _ _
  rw [hswap, state.messageLaw_prob]
  exact H.2.2.2.2.2.2.2

/-- Every supported branch of the execution kernel has a positive
suffix at most one and satisfies the charge bound. The suffix test is
included, so this also applies to the branch that first halts. -/
theorem fixedSimulationKernel_charge (machine : task.Machine M S)
    (layers : List (Fin M)) (address : Fin M → Fin N) (oracle : Fin N → Bool) (cutoff : ℝ)
    (state : Option (task.FixedSimulationState params S)) (x : Fin (2 ^ S))
    (j : task.SimulationCellIndex) :
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    0 < K.message.prob x → 0 < (K.cell x).prob j →
    0 < K.suffix x j ∧ K.suffix x j ≤ 1 ∧
      fixedSimulationDeficiency (K.branch x j).next ≤ fixedSimulationDeficiency state +
        Real.logb 2 (K.message.prob x)⁻¹ + Real.logb 2 (K.suffix x j)⁻¹ + 2 -
          ((1 - params.δ) * b - 1) * (K.branch x j).queried.card := by
  intro K hp hj
  have hp₁ := finiteMass_le_one K.message x
  have hmessage := log_inverse_nonneg hp hp₁
  cases state with
  | none =>
    refine ⟨by norm_num [K, fixedSimulationKernel], by simp [K, fixedSimulationKernel], ?_⟩
    simpa only [K, fixedSimulationKernel, fixedSimulationDeficiency, haltedBranch,
      Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, inv_one, Real.logb_one,
      zero_add, add_zero] using add_nonneg hmessage (by norm_num : (0 : ℝ) ≤ 2)
  | some state =>
    change 0 < (state.messageLaw machine layers address).prob x at hp
    change 0 < (state.paddedCellLaw machine layers address x).prob j at hj
    have hj' : j.val < (state.observedPartition machine layers address x).cellWeights.length := by
      rw [FixedSimulationState.paddedCellLaw, dite_eq_left hp, extendIndexLaw_prob] at hj
      by_contra h
      rw [dite_eq_right h] at hj
      exact (lt_irrefl _ hj)
    let i : Fin (state.observedPartition machine layers address x).cellWeights.length := ⟨j.val, hj'⟩
    have hc := state.updateAfterCell_charge machine layers address oracle x hp i
    have hqEq : K.suffix x j = state.suffixProbability machine layers address x j.val := by
      change state.paddedSuffix machine layers address x j = _
      rw [FixedSimulationState.paddedSuffix, ite_eq_left ⟨hp, hj'⟩]
    have hq : 0 < K.suffix x j := hqEq.symm ▸ hc.1
    have hq₁ : K.suffix x j ≤ 1 := hqEq.symm ▸ hc.2.1
    have hbranch : K.branch x j =
        if cutoff ≤ state.suffixProbability machine layers address x j.val then
          state.updateAfterCell machine layers address oracle x hp i
        else haltedBranch params S := by
      change state.uncappedBranch machine layers address oracle cutoff x j = _
      rw [FixedSimulationState.uncappedBranch, dite_eq_left hp, dite_eq_left hj']
    refine ⟨hq, hq₁, ?_⟩
    rw [hbranch]
    by_cases hcut : cutoff ≤ state.suffixProbability machine layers address x j.val
    · rw [ite_eq_left hcut, hqEq]
      exact hc.2.2
    · rw [ite_eq_right hcut]
      have hsuffix := log_inverse_nonneg hq hq₁
      have hd := fixedSimulationDeficiency_nonneg (some state)
      simp only [haltedBranch, fixedSimulationDeficiency, Finset.card_empty, Nat.cast_zero,
        mul_zero, sub_zero]
      change 0 ≤ rectangleDeficiency state.active state.inactive state.free at hd
      linarith only [hmessage, hsuffix, hd]


/-- A positive-probability trace produces its own prefix charge record.
The two products in the record are those of the execution law and its
suffix factors. Its query-count function is the execution's own. -/
def executeFixedSimulation_charges (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (cutoff κ : ℝ) (hκ : κ ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (state : Option (task.FixedSimulationState params S)) :
    let E := executeFixedSimulation machine address oracle cutoff segments state
    ∀ w, 0 < E.rounds.law.prob w →
      QueryChargeRecord segments.length κ (E.rounds.messageMass w) (E.factors.product w)
        (E.queries w) (fixedSimulationDeficiency state) := by
  induction segments generalizing state with
  | nil =>
    intro E w _
    exact QueryChargeRecord.empty κ _ (fixedSimulationDeficiency_nonneg state) (E.queries w)
  | cons layers rest ih =>
    intro E w hw
    obtain ⟨x, j, w⟩ := w
    let K := fixedSimulationKernel machine layers address oracle cutoff state
    let next := (K.branch x j).next
    let F := executeFixedSimulation machine address oracle cutoff rest next
    let p := K.message.prob x
    let a := (K.cell x).prob j
    let q := K.suffix x j
    let n := (K.branch x j).queried.card
    have hpq : 0 < (p * a) * F.rounds.law.prob w := by
      change 0 < (p * F.rounds.messageMass w) * (a * F.rounds.cellMass w) at hw
      change 0 < (p * a) * (F.rounds.messageMass w * F.rounds.cellMass w)
      convert hw using 1
      ring
    have hpa : 0 < p * a := pos_of_mul_pos_left hpq (F.rounds.law.nonneg w)
    have hp : 0 < p := pos_of_mul_pos_left hpa ((K.cell x).nonneg j)
    have ha : 0 < a := pos_of_mul_pos_right hpa (K.message.nonneg x)
    have hw' : 0 < F.rounds.law.prob w := pos_of_mul_pos_right hpq hpa.le
    obtain ⟨hq, hq₁, hstep⟩ := fixedSimulationKernel_charge machine layers address oracle cutoff state x j hp ha
    have hk := mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℝ) n)
    have hstep' : fixedSimulationDeficiency next ≤ fixedSimulationDeficiency state +
        Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 2 - κ * n := by
      change fixedSimulationDeficiency next ≤ fixedSimulationDeficiency state +
        Real.logb 2 p⁻¹ + Real.logb 2 q⁻¹ + 2 - ((1 - params.δ) * b - 1) * n at hstep
      linarith only [hstep, hk]
    have hfactor : 1 / Real.sqrt q = q ^ (-(1 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, one_div, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg hq.le]
    have hM : E.rounds.messageMass (x, j, w) = p * F.rounds.messageMass w := rfl
    have hZ : E.factors.product (x, j, w) = (1 / Real.sqrt q) * F.factors.product w := rfl
    have hQ : E.queries (x, j, w) = fun i => Nat.casesOn i n (F.queries w) := by
      funext i
      cases i <;> rfl
    rw [hM, hZ, hfactor, hQ]
    exact (ih next w hw').prepend _ p q n (fixedSimulationDeficiency_nonneg state)
      hp (finiteMass_le_one K.message x) hq hq₁ hstep'

/-- The source query-budget event on the actual execution of the
modified simulator. The hypotheses specify zero starting deficiency
and the paper's lower bound on the deficiency reduction per query. -/
theorem modifiedSimulation_query_cap_failure_le (machine : task.Machine M S) (address : Fin M → Fin N)
    (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (state : task.FixedSimulationState params S)
    (h₀ : fixedSimulationDeficiency (some state) ≤ 0) :
    let E := executeFixedSimulation machine address oracle (simulationSuffixCutoff N b η) segments (some state)
    eventMass E.rounds.law (fun w => ∃ s ≤ segments.length, simulationQueryCap η b segments.length S <
      ∑ i ∈ Finset.range s, E.queries w i) ≤ 2 * ((2 : ℝ) ^ b)⁻¹ := by
  intro E
  apply query_cap_failure_le η hη task.bpos E.rounds E.factors E.queries
  intro w hw
  let C := executeFixedSimulation_charges machine address oracle (simulationSuffixCutoff N b η)
    (η * b / 6920) hκ segments (some state) w hw
  exact ⟨C.deficiency, C.message, C.suffix, C.initial.trans h₀, C.deficiency_nonneg,
    C.message_pos, C.message_le_one, C.suffix_pos, C.suffix_le_one, C.message_prod,
    C.suffix_prod, C.step⟩


/-- Uniform full tables have the required initial density for any rate at most one. -/
theorem initialTables_dense {δ : ℝ} (hδ : δ ≤ 1) :
    denseOnTables δ (Finset.univ : Finset (Fin N)) (Finset.univ : Finset task.SideTable) := by
  intro J _ y
  let U : Finset task.SideTable := Finset.univ
  let K := Finset.univ \ J
  let F := densityFiber U J y
  let restrict (x : F) : K → BitString b := freeTable K x.val
  have hinj : Function.Injective restrict := by
    intro x z he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · exact ((mem_densityFiber.mp x.property).2 i hi).trans ((mem_densityFiber.mp z.property).2 i hi).symm
    · have hK : i ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      exact congrFun he ⟨i, hK⟩
  have hbits : Fintype.card (BitString b) = 2 ^ b := by simp [BitString]
  have hK : K.card = N - J.card := by
    dsimp only [K]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hJ : J.card ≤ N := by simpa only [Fintype.card_fin] using J.card_le_univ
  have hU : U.card = 2 ^ (b * N) := by
    rw [Finset.card_univ, Fintype.card_fun, hbits, Fintype.card_fin, ← pow_mul]
  have hF : F.card ≤ 2 ^ (b * (N - J.card)) := by
    have h := Fintype.card_le_of_injective restrict hinj
    rwa [Fintype.card_coe, Fintype.card_fun, hbits, Fintype.card_coe, hK, ← pow_mul] at h
  change (F.card : ℝ) ≤ (2 : ℝ) ^ (-δ * b * J.card) * U.card
  calc
    _ ≤ (2 : ℝ) ^ (b * (N - J.card)) := by exact_mod_cast hF
    _ = (2 : ℝ) ^ (-1 * (b : ℝ) * J.card) * U.card := by
      rw [hU, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (b * (N - J.card)),
        ← Real.rpow_natCast (2 : ℝ) (b * N), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hJ]
      congr 1
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg U.card)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (neg_le_neg hδ) (Nat.cast_nonneg b)) (Nat.cast_nonneg J.card)

/-- The initial rectangle, unrestricted on both sides, and the
starting memory and situation from lines 4–6 of Algorithm 3. -/
def initialFixedSimulationState (situation : Bool) (start : Fin (2 ^ S)) :
    task.FixedSimulationState params S where
  situation := situation
  memory := start
  free := Finset.univ
  active := Finset.univ
  inactive := Finset.univ
  active_nonempty := ⟨fun _ _ => false, Finset.mem_univ _⟩
  inactive_nonempty := ⟨fun _ _ => false, Finset.mem_univ _⟩
  active_dense := initialTables_dense (by linarith [params.density_le_one, params.eps_pos])
  inactive_dense := initialTables_dense params.density_le_one

private theorem rectangleDeficiency_of_zero {I : Type*} [Fintype I] {width : ℕ}
    (A : Finset (I → BitString width)) (F : Finset I) (h : tableDeficiency A F = 0) :
    rectangleDeficiency A A F = 0 := by
  rw [rectangleDeficiency, h, add_zero]

/-- Before any query or observation, both sides have every full table
available and the initial deficiency is zero. -/
theorem initialFixedSimulationState_deficiency (situation : Bool) (start : Fin (2 ^ S)) :
    fixedSimulationDeficiency (some (initialFixedSimulationState (params := params) situation start)) = 0 := by
  change rectangleDeficiency (I := Fin N) (b := b) (Finset.univ : Finset task.SideTable)
    Finset.univ Finset.univ = 0
  exact rectangleDeficiency_of_zero (I := Fin N) (width := b) (Finset.univ : Finset task.SideTable)
    (Finset.univ : Finset (Fin N)) (initial_tableDeficiency_of_decidableEq (I := Fin N) (b := b))

/-- Equation (489) with the simulator's actual unrestricted initial state. -/
theorem initialModifiedSimulation_query_cap_failure_le (machine : task.Machine M S)
    (address : Fin M → Fin N) (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (situation : Bool) (start : Fin (2 ^ S)) :
    let state := initialFixedSimulationState (params := params) situation start
    let E := executeFixedSimulation machine address oracle (simulationSuffixCutoff N b η) segments (some state)
    eventMass E.rounds.law (fun w => ∃ s ≤ segments.length, simulationQueryCap η b segments.length S <
      ∑ i ∈ Finset.range s, E.queries w i) ≤ 2 * ((2 : ℝ) ^ b)⁻¹ :=
  modifiedSimulation_query_cap_failure_le machine address oracle η hη hκ segments _
    (initialFixedSimulationState_deficiency (params := params) situation start).le


/-- The width and density choice in (481) supplies the coefficient
used in the query-budget event for the executed trace. -/
theorem sourceModifiedSimulation_query_cap_failure_le (machine : task.Machine M S)
    (address : Fin M → Fin N) (oracle : Fin N → Bool) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hb : (865 / η ^ 2) * Real.logb 2 (865 / η ^ 2) ≤ b)
    (hδ : let c := (865 / η ^ 2) * Real.logb 2 (865 / η ^ 2)
          params.δ = 1 - η / 4 + ((96 * Real.logb 2 c) / (c * η)) / 2)
    (segments : List (List (Fin M))) (situation : Bool) (start : Fin (2 ^ S)) :
    let state := initialFixedSimulationState (params := params) situation start
    let E := executeFixedSimulation machine address oracle (simulationSuffixCutoff N b η) segments (some state)
    eventMass E.rounds.law (fun w => ∃ s ≤ segments.length, simulationQueryCap η b segments.length S <
      ∑ i ∈ Finset.range s, E.queries w i) ≤ 2 * ((2 : ℝ) ^ b)⁻¹ := by
  have hd := source_deficiency_query_coefficient η hη hη₂ b hb
  dsimp only at hd hδ
  rw [← hδ] at hd
  have hbpos : (0 : ℝ) < b := by exact_mod_cast task.bpos
  have hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1 := by
    calc
      _ = (η / 6920) * b := by ring
      _ ≤ (1 - params.δ - 1 / (b : ℝ)) * b := mul_le_mul_of_nonneg_right hd hbpos.le
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hbpos.ne']
  exact initialModifiedSimulation_query_cap_failure_le machine address oracle η hη hκ segments
    situation start

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
