module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationExecution

/-!

# The one-round suffix stopping probability

Equation (475) bounds the probability of stopping at a cell whose
remaining suffix mass is below the prescribed threshold.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

private theorem suffixWeight_lt_bound (weights : List ℝ)
    (hw : ∀ u ∈ weights, 0 ≤ u) (threshold : ℝ) (hthreshold : 0 ≤ threshold) :
    (∑ j : Fin weights.length,
      if (weights.drop j.val).sum < threshold then weights[j.val] else 0) ≤ threshold := by
  induction weights with
  | nil => simpa using hthreshold
  | cons w tail ih =>
    by_cases h : (w :: tail).sum < threshold
    · calc
        _ ≤ ∑ j : Fin (w :: tail).length, (w :: tail)[j.val] := by
          apply Finset.sum_le_sum
          intro j _
          split
          · rfl
          · exact hw _ (List.getElem_mem j.isLt)
        _ = (w :: tail).sum := by rw [← List.sum_ofFn, List.ofFn_getElem]
        _ ≤ threshold := h.le
    · change (∑ j : Fin (tail.length + 1),
        if ((w :: tail).drop j.val).sum < threshold then (w :: tail)[j.val] else 0) ≤ threshold
      rw [Fin.sum_univ_succ]
      change (if (w :: tail).sum < threshold then w else 0) +
        (∑ j : Fin tail.length,
          if (tail.drop j.val).sum < threshold then tail[j.val] else 0) ≤ threshold
      rw [ite_eq_right h, zero_add]
      exact ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))

namespace DensityRestoringPartition

variable {I C : Type*} {w : (I → C) → ℝ} {rate : ℝ} {D : Finset (I → C)}

/-- The probability of drawing a cell with suffix mass below the cutoff is
at most the cutoff. The cell law and the suffix are normalized by the
same total weight. -/
theorem cellLaw_suffix_stop_le (P : DensityRestoringPartition w rate D)
    (hD : 0 < supportMass w D) (hw : ∀ y, 0 ≤ w y) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) :
    eventMass (P.cellLaw hD hw)
      (fun j => (P.cellWeights.drop j.val).sum / supportMass w D < cutoff) ≤ cutoff := by
  let m := supportMass w D
  rw [eventMass, Finset.sum_filter]
  calc
    _ = (∑ j : Fin P.cellWeights.length,
        if (P.cellWeights.drop j.val).sum < cutoff * m then P.cellWeights[j.val] else 0) / m := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      change (if (P.cellWeights.drop j.val).sum / m < cutoff then
        P.cellWeights[j.val] / m else 0) = _
      by_cases hu : (P.cellWeights.drop j.val).sum / m < cutoff
      · have hv : (P.cellWeights.drop j.val).sum < cutoff * m := (div_lt_iff₀ hD).mp hu
        rw [ite_eq_left hu, ite_eq_left hv]
      · have hv : ¬(P.cellWeights.drop j.val).sum < cutoff * m := fun hv => hu ((div_lt_iff₀ hD).mpr hv)
        rw [ite_eq_right hu, ite_eq_right hv, zero_div]
    _ ≤ cutoff :=
      (div_le_iff₀ hD).mpr (suffixWeight_lt_bound P.cellWeights
        (P.cellWeights_nonneg hw) (cutoff * m) (mul_nonneg hcutoff hD.le))

end DensityRestoringPartition

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- Equation (475) on the actual simulator partition following any
positive-probability memory observation. -/
theorem FixedSimulationState.partitionLaw_suffix_stop_le (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (x : Fin (2 ^ S)) (hp : 0 < (state.messageLaw machine layers address).prob x)
    (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) :
    eventMass (state.partitionLaw machine layers address x hp)
      (fun j => state.suffixProbability machine layers address x j.val < cutoff) ≤ cutoff := by
  let D := state.observedSupport machine layers address x
  let P := state.observedPartition machine layers address x
  have he : supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D) =
      (D.card : ℝ) := by
    rw [projected_supportMass_eq_card, lift_projectedTableSupport]
  have hd : (0 : ℝ) < D.card := by
    exact_mod_cast (state.observedSupport_nonempty machine layers address x hp).card_pos
  have hn (y : state.free → BitString b) : 0 ≤ freeTableWeight state.free D y := by
    unfold freeTableWeight
    positivity
  have h := P.cellLaw_suffix_stop_le (he.symm ▸ hd) hn cutoff hcutoff
  have hs (j : Fin P.cellWeights.length) :
      state.suffixProbability machine layers address x j.val =
        (P.cellWeights.drop j.val).sum /
          supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D) := by
    change (P.cellWeights.drop j.val).sum / (D.card : ℝ) = _
    rw [he]
  calc
    _ = eventMass (P.cellLaw (he.symm ▸ hd) hn)
        (fun j => (P.cellWeights.drop j.val).sum /
          supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D) < cutoff) := by
      simp only [eventMass, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : state.suffixProbability machine layers address x j.val < cutoff
      · have hk : (P.cellWeights.drop j.val).sum /
            supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D) < cutoff :=
          hs j ▸ hj
        rw [ite_eq_left hj, ite_eq_left hk]
        rfl
      · have hk : ¬(P.cellWeights.drop j.val).sum /
            supportMass (freeTableWeight state.free D) (projectedTableSupport state.free D) < cutoff :=
          hs j ▸ hj
        rw [ite_eq_right hj, ite_eq_right hk]
    _ ≤ cutoff := h

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
