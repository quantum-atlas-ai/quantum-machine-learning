module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationFixedCorrectness

/-!

# The fixed-address ideal learner and the original NOPE model

On an ordered partition of the input layers into alternating situations,
the segmented ideal learner computes the original learner prediction.
The initial valid rectangle is the image of the model's uniform encoding
fiber under the change to active-first coordinates.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Every input layer in each supplied segment has that segment's
situation. Successive segments alternate, including the last segment. -/
def SegmentsRespect {M : ℕ} (α : Fin M → Bool) (last : List (Fin M)) :
    List (List (Fin M)) → Bool → Prop
  | [], active => ∀ i ∈ last, α i = active
  | layers :: rest, active =>
      (∀ i ∈ layers, α i = active) ∧ SegmentsRespect α last rest (!active)

/-- On a valid segment partition the ideal execution agrees with the
original learner using the one common encoded pair. -/
theorem fixedIdealOutput_eq_foldl (machine : task.Machine M S)
    {o : task.Oracle} (draw : task.SampledData o M) (last : List (Fin M))
    (segments : List (List (Fin M))) (situation : Bool) (memory : Fin (2 ^ S))
    (h : SegmentsRespect draw.situation.val last segments situation) :
    fixedIdealOutput machine draw.address last segments situation memory
        (draw.encoding.val situation, draw.encoding.val (!situation)) =
      some (machine.answer ((segments.flatten ++ last).foldl
        (fun state i => machine.next i state (task.transcript draw i)) memory)) := by
  induction segments generalizing situation memory with
  | nil =>
    change ∀ i ∈ last, draw.situation.val i = situation at h
    simp only [fixedIdealOutput, List.flatten_nil, List.nil_append]
    rw [machine.runFixedSituation_eq draw last memory situation h]
  | cons layers rest ih =>
    obtain ⟨hfirst, hrest⟩ := h
    simp only [fixedIdealOutput, List.flatten_cons, List.append_assoc, List.foldl_append]
    rw [machine.runFixedSituation_eq draw layers memory situation hfirst]
    simpa only [Bool.not_not, List.foldl_append] using ih (!situation)
      (layers.foldl (fun state i => machine.next i state (task.transcript draw i)) memory) hrest

/-- The complete layer partition gives exactly the original output. -/
theorem fixedIdealOutput_eq_predict (machine : task.Machine M S)
    {o : task.Oracle} (draw : task.SampledData o M)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool)
    (h : SegmentsRespect draw.situation.val last segments situation)
    (horder : segments.flatten ++ last = List.finRange M) :
    fixedIdealOutput machine draw.address last segments situation machine.initial
      (draw.encoding.val situation, draw.encoding.val (!situation)) =
      some (Machine.predict task machine (task.transcript draw)) := by
  rw [fixedIdealOutput_eq_foldl machine draw last segments situation machine.initial h, horder]
  rfl

/-- The initial valid rectangle and the original encoding fiber enumerate
the same valid pairs, in the chosen active-first order. -/
def initialOrientedEncodingEquiv (o : task.Oracle) (situation : Bool) :
    task.EncodingFiber o ≃
      {z // z ∈ task.orientedRectangle situation o.val Finset.univ Finset.univ} where
  toFun Y := ⟨(Y.val situation, Y.val (!situation)),
    mem_orientedRectangle.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, by
      have hY := Y.property
      cases situation <;> simpa only [matchesOracle, Encodes, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] using hY⟩⟩
  invFun Z := ⟨fun s => if s = situation then Z.val.1 else Z.val.2, by
    have hZ := (mem_orientedRectangle.mp Z.property).2.2
    cases situation <;> simpa [matchesOracle, Encodes] using hZ⟩
  left_inv Y := by
    apply Subtype.ext
    funext s
    cases situation <;> cases s <;> simp
  right_inv Z := by
    apply Subtype.ext
    cases situation <;> simp

/-- An enumeration of a finite support pushes the uniform input
distribution to the uniform law on that support. -/
theorem observe_uniform_equiv_support {X Y : Type} [Fintype X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] (A : Finset Y) (hA : A.Nonempty)
    (e : X ≃ {y // y ∈ A}) :
    observe (uniformLaw X) (fun x => (e x).val) = uniformOnSupport A hA := by
  have hcard : Fintype.card X = A.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr e
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro y
  rw [observe_mass]
  by_cases hy : y ∈ A
  · let x := e.symm ⟨y, hy⟩
    have hx : (e x).val = y := by dsimp only [x]; simp
    rw [Finset.sum_eq_single x, ite_eq_left hx]
    · change (Fintype.card X : ℝ)⁻¹ = (if y ∈ A then (A.card : ℝ)⁻¹ else 0)
      rw [ite_eq_left hy, hcard]
    · intro x' _ hne
      exact ite_eq_right (fun he => hne (e.injective (Subtype.ext (he.trans hx.symm))))
    · exact fun hm => (hm (Finset.mem_univ x)).elim
  · have hnone (x : X) : (e x).val ≠ y := fun he => hy (he ▸ (e x).property)
    simp only [hnone, ite_false, Finset.sum_const_zero, uniformOnSupport, hy]

/-- The law of the ideal fixed-address output equals the actual learner's
output law on a uniform encoding with those addresses and situation bits. -/
theorem initialFixedIdealOutputLaw_eq_model (machine : task.Machine M S)
    (o : task.Oracle) (address : Fin M → Fin N) (α : task.BlockSituation M)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool)
    (h : SegmentsRespect α.val last segments situation)
    (horder : segments.flatten ++ last = List.finRange M) :
    let state := initialFixedSimulationState (params := params) situation machine.initial
    state.fixedIdealOutputLaw machine address segments last o.val
      (initialFixedSimulationState_valid_nonempty situation machine.initial o.val) =
    observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
      some (Machine.predict task machine (task.transcript ⟨Y, address, α⟩))) := by
  intro state
  let e := initialOrientedEncodingEquiv (task := task) o situation
  let read := fun Y : task.EncodingFiber o => (e Y).val
  have hp : observe (uniformLaw (task.EncodingFiber o)) read =
      state.idealPairLaw o.val (initialFixedSimulationState_valid_nonempty situation machine.initial o.val) :=
    observe_uniform_equiv_support _ _ e
  change observe (state.idealPairLaw o.val (initialFixedSimulationState_valid_nonempty situation machine.initial o.val))
    (fixedIdealOutput machine address last segments state.situation state.memory) = _
  rw [← hp, observe_comp_readout]
  congr 1
  funext Y
  exact fixedIdealOutput_eq_predict machine ⟨Y, address, α⟩ segments last situation h horder

/-- For every fixed address and compatible situation word, the modified
simulator approximates the genuine NOPE learner on a uniform encoding. -/
theorem initialFixedModifiedOutput_tv_le_model (machine : task.Machine M S)
    (o : task.Oracle) (address : Fin M → Fin N) (α : task.BlockSituation M)
    (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool)
    (h : SegmentsRespect α.val last segments situation)
    (horder : segments.flatten ++ last = List.finRange M) :
    let state := initialFixedSimulationState (params := params) situation machine.initial
    tvDist (fixedModifiedOutputLaw machine address o.val cutoff segments last (some state))
      (observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
        some (Machine.predict task machine (task.transcript ⟨Y, address, α⟩)))) ≤
      (segments.length : ℝ) * (2 * (2 : ℝ) ^ (-params.γ * b) + cutoff) +
        (2 : ℝ) ^ (-params.γ * b) := by
  intro state
  have hmodel := initialFixedIdealOutputLaw_eq_model (params := params) machine o address α
    segments last situation h horder
  dsimp only at hmodel
  rw [← hmodel]
  exact initialFixedModifiedOutput_tv_le machine address o.val cutoff hcutoff hunit segments last situation

/-- The source cutoff and segment count bound the combined local
error in (477), independently of the observable output. -/
theorem simulationSuffixCutoff_round_error (params : task.FixedSimulationParameters)
    (η : ℝ) (hη : 0 < η) (r : ℕ) (hr : r + 1 ≤ 2 * N * b)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) :
    let cutoff := simulationSuffixCutoff N b η
    0 ≤ cutoff ∧ cutoff ≤ 1 ∧
      (r : ℝ) * (2 * (2 : ℝ) ^ (-params.γ * b) + cutoff) + (2 : ℝ) ^ (-params.γ * b)
        ≤ (2 : ℝ) ^ (-η * b / 8 - 1) := by
  let cutoff := simulationSuffixCutoff N b η
  let D : ℝ := 2 * N * b
  let θ := (2 : ℝ) ^ (-params.γ * b)
  let δ := (2 : ℝ) ^ (-η * b / 8)
  have hn : (r : ℝ) + 1 ≤ D := by
    dsimp only [D]
    exact_mod_cast hr
  have hD : 0 < D := by linarith [show (0 : ℝ) ≤ r by positivity]
  have hδ : δ ≤ 1 := by
    dsimp only [δ]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le)
        (Nat.cast_nonneg b)) (by norm_num))
  have hDinv : 1 / D ≤ 1 := (div_le_iff₀ hD).mpr (by linarith [show (0 : ℝ) ≤ r by positivity])
  have hcut : 0 ≤ cutoff := by dsimp [cutoff, simulationSuffixCutoff]; positivity
  have hunit : cutoff ≤ 1 := by
    change (1 / 8 : ℝ) * δ * (1 / D) ≤ 1
    calc
      _ ≤ (1 / 8 : ℝ) * δ := mul_le_of_le_one_right (by positivity) hDinv
      _ ≤ 1 / 8 := mul_le_of_le_one_right (by norm_num) hδ
      _ ≤ 1 := by norm_num
  refine ⟨hcut, hunit, ?_⟩
  have hθ : θ ≤ cutoff := hlocal
  calc
    _ ≤ (3 * (r : ℝ) + 1) * cutoff := by
      change (r : ℝ) * (2 * θ + cutoff) + θ ≤ _
      nlinarith only [hθ, mul_le_mul_of_nonneg_left hθ (show (0 : ℝ) ≤ r by positivity)]
    _ ≤ (4 * D) * cutoff :=
      mul_le_mul_of_nonneg_right (by linarith only [hn, hD]) hcut
    _ = _ := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      change (4 * D) * ((1 / 8 : ℝ) * δ * (1 / D)) = δ / 2
      field_simp [hD.ne']
      ring


/-- At the source suffix cutoff, the accumulated disagreement satisfies
(477) whenever the available density margin gives the stated local
probability budget and the segment count obeys the source bound. -/
theorem sourceFixedModifiedOutput_tv_le_model (machine : task.Machine M S)
    (o : task.Oracle) (address : Fin M → Fin N) (α : task.BlockSituation M)
    (η : ℝ) (hη : 0 < η) (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool)
    (h : SegmentsRespect α.val last segments situation)
    (horder : segments.flatten ++ last = List.finRange M)
    (hsegments : segments.length + 1 ≤ 2 * N * b)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) :
    let state := initialFixedSimulationState (params := params) situation machine.initial
    tvDist (fixedModifiedOutputLaw machine address o.val (simulationSuffixCutoff N b η) segments last (some state))
      (observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
        some (Machine.predict task machine (task.transcript ⟨Y, address, α⟩)))) ≤
      (2 : ℝ) ^ (-η * b / 8 - 1) := by
  intro state
  obtain ⟨hcut, hunit, herror⟩ :=
    simulationSuffixCutoff_round_error params η hη segments.length hsegments hlocal
  have hTV := initialFixedModifiedOutput_tv_le_model (params := params) machine o address α
    (simulationSuffixCutoff N b η) hcut hunit segments last situation h horder
  exact hTV.trans herror

/-- Combining (470) and the fixed-address (477) bounds gives the comparison
for Algorithm 3 itself, with both caps and its actual terminal output. -/
theorem sourceFixedCappedOutput_tv_le_model (machine : task.Machine M S)
    (o : task.Oracle) (address : Fin M → Fin N) (α : task.BlockSituation M)
    (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1)
    (segments : List (List (Fin M))) (last : List (Fin M)) (situation : Bool)
    (h : SegmentsRespect α.val last segments situation)
    (horder : segments.flatten ++ last = List.finRange M)
    (hsegments : segments.length + 1 ≤ 2 * N * b)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) :
    let state := initialFixedSimulationState (params := params) situation machine.initial
    let cutoff := simulationSuffixCutoff N b η
    let E := executeFixedSimulation machine address o.val cutoff segments (some state)
    let C := fixedSimulationCap machine address o.val cutoff ((2 : ℝ) ^ (segments.length * S + b))⁻¹
      segments (some state) 1 (simulationQueryCap η b segments.length S)
    let terminal := fun w => fixedTerminalOutputLaw machine last address (E.final w)
    tvDist (observe (C.withTerminalLaw (zeroMemory S) (zeroCell task) terminal none) Prod.snd)
      (observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
        some (Machine.predict task machine (task.transcript ⟨Y, address, α⟩)))) ≤ (2 : ℝ) ^ (-η * b / 8) := by
  intro state cutoff E C terminal
  let p := observe (C.withTerminalLaw (zeroMemory S) (zeroCell task) terminal none) Prod.snd
  let q := fixedModifiedOutputLaw machine address o.val cutoff segments last (some state)
  let r := observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
    some (Machine.predict task machine (task.transcript ⟨Y, address, α⟩)))
  change tvDist p r ≤ _
  have hcap := initialFixedCappedSimulation_terminal_tv_le (params := params) machine address o.val
    η hη hη₂ hκ segments last situation machine.initial
  have hproj : tvDist p q ≤ (2 : ℝ) ^ (-η * b / 8 - 1) :=
    (observe_tv_contract (C.withTerminalLaw (zeroMemory S) (zeroCell task) terminal none)
      (conditionalPairLaw E.rounds.law terminal) Prod.snd).trans hcap
  have hmod : tvDist q r ≤ (2 : ℝ) ^ (-η * b / 8 - 1) :=
    sourceFixedModifiedOutput_tv_le_model machine o address α η hη segments last situation h horder hsegments hlocal
  calc
    _ ≤ tvDist p q + tvDist q r := readout_tv_triangle p q r
    _ ≤ (2 : ℝ) ^ (-η * b / 8 - 1) + (2 : ℝ) ^ (-η * b / 8 - 1) := add_le_add hproj hmod
    _ = _ := by rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, add_halves]

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
