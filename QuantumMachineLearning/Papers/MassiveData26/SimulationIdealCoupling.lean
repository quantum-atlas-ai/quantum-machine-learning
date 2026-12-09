module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationIdealPosterior
public import QuantumMachineLearning.Papers.MassiveData26.SimulationSuffixStopping

/-!

# Coupling one simulated readout to the ideal encoded pair

First couple the labels. Within each ideal label, draw the encoding pair
with its original conditional law. The resulting finite law preserves
the ideal input distribution and gives the original rectangle update
on every positive branch of the successful readout.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling
  (coupling coupling_col coupling_mismatch coupling_row)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass ofPMF toPMF)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_mass observe_event observe_toPMF)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_or_le)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

section ReadoutCoupling

variable {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]

/-- The point weight obtained by coupling labels and then lifting the ideal
label using the original conditional law of the record. -/
def readoutCouplingWeight (p : FinDist A) (q : FinDist R) (read : R → A) (a : A) (z : R) : ℝ :=
  (coupling p (observe q read)).prob (a, read z) * (q.prob z / (observe q read).prob (read z))

/-- A record has mass at most the mass of its own label. -/
private theorem prob_le_own_readout_prob (q : FinDist R) (read : R → A) (z : R) :
    q.prob z ≤ (observe q read).prob (read z) := by
  rw [observe_mass]
  have hn (y : R) : 0 ≤ (if read y = read z then q.prob y else 0) := by
    split
    · exact q.nonneg y
    · exact le_rfl
  have h := Finset.single_le_sum (fun y _ => hn y) (Finset.mem_univ z)
  rwa [ite_eq_left rfl] at h

/-- Summing out the simulated label recovers the original ideal record law. -/
theorem readoutCouplingWeight_col (p : FinDist A) (q : FinDist R) (read : R → A) (z : R) :
    (∑ a, readoutCouplingWeight p q read a z) = q.prob z := by
  let m := (observe q read).prob (read z)
  simp only [readoutCouplingWeight, ← Finset.sum_mul, coupling_col]
  change m * (q.prob z / m) = q.prob z
  by_cases hm : m = 0
  · have hz : q.prob z = 0 :=
      ((prob_le_own_readout_prob q read z).trans_eq hm).antisymm (q.nonneg z)
    rw [hm, hz, zero_mul]
  · rw [mul_div_left_comm, div_self hm, mul_one]

/-- The lifted coupling has total mass one and retains both the ideal record
and the simulated readout. -/
def readoutCoupling (p : FinDist A) (q : FinDist R) (read : R → A) : FinDist (A × R) where
  prob z := readoutCouplingWeight p q read z.1 z.2
  nonneg z := mul_nonneg ((coupling p (observe q read)).nonneg _)
    (div_nonneg (q.nonneg z.2) ((observe q read).nonneg _))
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    simp only [readoutCouplingWeight_col, q.sum_one]

/-- The ideal record is an exact marginal of the lifted coupling. -/
theorem readoutCoupling_observe_snd [DecidableEq R] (p : FinDist A) (q : FinDist R) (read : R → A) :
    observe (readoutCoupling p q read) Prod.snd = q := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro z
  rw [observe_mass, Fintype.sum_prod_type_right]
  have hcol (y : R) : (∑ a, if y = z then (readoutCoupling p q read).prob (a, y) else 0) =
      if y = z then q.prob y else 0 := by
    by_cases hy : y = z
    · simp only [hy, ite_true, readoutCoupling, readoutCouplingWeight_col]
    · simp only [hy, ite_false, Finset.sum_const_zero]
  simp_rw [hcol]
  simp

/-- Reading the two labels from the lifted coupling recovers their maximal
coupling. In particular there is no mass over an ideal label of mass zero. -/
theorem readoutCoupling_observe_labels (p : FinDist A) (q : FinDist R) (read : R → A) :
    observe (readoutCoupling p q read) (fun z => (z.1, read z.2)) = coupling p (observe q read) := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  rintro ⟨a, b⟩
  let C := coupling p (observe q read)
  let m := (observe q read).prob b
  rw [observe_mass, Fintype.sum_prod_type]
  have hsum (x : A) : (∑ z, if (x, read z) = (a, b) then
      (readoutCoupling p q read).prob (x, z) else 0) =
      if x = a then C.prob (a, b) else 0 := by
    by_cases hx : x = a
    · subst x
      rw [ite_eq_left rfl]
      have hfactor (z : R) : (if (a, read z) = (a, b) then
          (readoutCoupling p q read).prob (a, z) else 0) =
          C.prob (a, b) * ((if read z = b then q.prob z else 0) / m) := by
        by_cases hz : read z = b
        · have hpair : (a, read z) = (a, b) := congrArg (Prod.mk a) hz
          rw [ite_eq_left hpair, ite_eq_left hz]
          change C.prob (a, read z) * (q.prob z / (observe q read).prob (read z)) = _
          rw [hz]
        · have hpair : (a, read z) ≠ (a, b) := fun h => hz (congrArg Prod.snd h)
          rw [ite_eq_right hpair, ite_eq_right hz, zero_div, mul_zero]
      simp_rw [hfactor]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← observe_mass]
      change C.prob (a, b) * (m / m) = C.prob (a, b)
      by_cases hm : m = 0
      · have hp : C.prob (a, b) ≤ m := by
          change _ ≤ (observe q read).prob b
          rw [← coupling_col p (observe q read) b]
          exact Finset.single_le_sum (fun x _ => C.nonneg (x, b)) (Finset.mem_univ a)
        have hz := (hp.trans_eq hm).antisymm (C.nonneg (a, b))
        simp only [hz, zero_mul]
      · rw [div_self hm, mul_one]
    · have hpair (z : R) : (x, read z) ≠ (a, b) := fun h => hx (congrArg Prod.fst h)
      simp only [hpair, hx, ite_false, Finset.sum_const_zero]
  simp_rw [hsum]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Lifting the maximal label coupling does not change its mismatch mass. -/
theorem readoutCoupling_mismatch (p : FinDist A) (q : FinDist R) (read : R → A) :
    eventMass (readoutCoupling p q read) (fun z => z.1 ≠ read z.2) =
      tvDist p (observe q read) := by
  have h := observe_event (readoutCoupling p q read) (fun z => (z.1, read z.2))
    (fun z => z.1 ≠ z.2)
  rw [readoutCoupling_observe_labels, eventMass, Finset.sum_filter, coupling_mismatch] at h
  exact h.symm

omit [DecidableEq A] in
/-- Observing a statistic of a readout is the same as observing it directly. -/
theorem observe_comp_readout {B : Type} [Fintype B] (q : FinDist R) (read : R → A)
    (f : A → B) : observe (observe q read) f = observe q (f ∘ read) := by
  change ofPMF ((toPMF (observe q read)).map f) = ofPMF ((toPMF q).map (f ∘ read))
  rw [observe_toPMF, PMF.map_comp]

/-- The simulated label is an exact marginal of the lifted coupling. -/
theorem readoutCoupling_observe_fst (p : FinDist A) (q : FinDist R) (read : R → A) :
    observe (readoutCoupling p q read) Prod.fst = p := by
  have h : observe (readoutCoupling p q read) Prod.fst =
      observe (coupling p (observe q read)) Prod.fst := by
    rw [← readoutCoupling_observe_labels p q read, observe_comp_readout]
    rfl
  rw [h]
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro a
  rw [observe_mass, Fintype.sum_prod_type]
  have hr (x : A) : (∑ y, if x = a then (coupling p (observe q read)).prob (x, y) else 0) =
      if x = a then p.prob x else 0 := by
    by_cases hx : x = a
    · simp only [hx, ite_true, coupling_row]
    · simp only [hx, ite_false, Finset.sum_const_zero]
  simp_rw [hr]
  simp

/-- Observing a deterministic label cannot increase total variation. -/
theorem observe_tv_contract [DecidableEq R] (p q : FinDist R) (read : R → A) :
    tvDist (observe p read) (observe q read) ≤ tvDist p q := by
  rw [tvDist_positive_event, tvDist_positive_event]
  let E (a : A) := (observe q read).prob a ≤ (observe p read).prob a
  have hp : sideEventMass (observe p read) E = sideEventMass p (E ∘ read) := by
    calc
      _ = eventMass (observe p read) E := by rw [sideEventMass, eventMass, Finset.sum_filter]
      _ = eventMass p (E ∘ read) := observe_event p read E
      _ = _ := by rw [sideEventMass, eventMass, Finset.sum_filter]
  have hq : sideEventMass (observe q read) E = sideEventMass q (E ∘ read) := by
    calc
      _ = eventMass (observe q read) E := by rw [sideEventMass, eventMass, Finset.sum_filter]
      _ = eventMass q (E ∘ read) := observe_event q read E
      _ = _ := by rw [sideEventMass, eventMass, Finset.sum_filter]
  change sideEventMass (observe p read) E - sideEventMass (observe q read) E ≤ _
  rw [hp, hq]
  simp only [sideEventMass, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : q.prob x ≤ p.prob x <;> by_cases hE : (E ∘ read) x <;>
    simp only [hx, hE, ite_true, ite_false, sub_self] <;> linarith

/-- The triangle inequality for the finite total variation used in each round. -/
theorem readout_tv_triangle [DecidableEq R] (p q r : FinDist R) : tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro x _
  rw [show p.prob x - r.prob x = (p.prob x - q.prob x) + (q.prob x - r.prob x) by ring]
  exact abs_add_le _ _

/-- Deleting a subset of the uniform support changes the law by exactly
the discarded mass. -/
private theorem uniform_tv_prune [DecidableEq R] (A K : Finset R)
    (hA : A.Nonempty) (hK : K.Nonempty) (hsub : K ⊆ A) :
    tvDist (uniformOnSupport K hK) (uniformOnSupport A hA) =
      1 - (K.card : ℝ) / A.card := by
  have hKpos : (0 : ℝ) < K.card := by exact_mod_cast hK.card_pos
  have hcard : (K.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card hsub
  have hrec : (A.card : ℝ)⁻¹ ≤ (K.card : ℝ)⁻¹ := by
    simpa only [one_div] using (one_div_le_one_div_of_le hKpos hcard)
  rw [tvDist_positive_event, sideEventMass, sideEventMass, ← Finset.sum_sub_distrib]
  let p := uniformOnSupport K hK
  let q := uniformOnSupport A hA
  have he (x : R) : (if q.prob x ≤ p.prob x then p.prob x else 0) -
      (if q.prob x ≤ p.prob x then q.prob x else 0) =
      if x ∈ K then (K.card : ℝ)⁻¹ - (A.card : ℝ)⁻¹ else 0 := by
    by_cases hx : x ∈ K
    · have hp : p.prob x = (K.card : ℝ)⁻¹ := ite_eq_left hx
      have hq : q.prob x = (A.card : ℝ)⁻¹ := ite_eq_left (hsub hx)
      simp only [hp, hq, hrec, hx, ite_true]
    · have hp : p.prob x = 0 := ite_eq_right hx
      by_cases hz : q.prob x ≤ 0
      · have hzero := le_antisymm hz (q.nonneg x)
        simp only [hp, hzero, sub_self, hx, ite_false]
      · simp only [hp, hz, sub_self, hx, ite_false]
  change (∑ x : R, ((if q.prob x ≤ p.prob x then p.prob x else 0) -
    (if q.prob x ≤ p.prob x then q.prob x else 0))) = _
  simp_rw [he]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun x => x ∈ K) = K := by ext x; simp
  rw [hset, Finset.sum_const, nsmul_eq_mul, mul_sub, mul_inv_cancel₀ hKpos.ne', div_eq_mul_inv]

end ReadoutCoupling

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- The ideal law at the start of a segment is uniform on all valid encoded
pairs in the current oriented rectangle. -/
def FixedSimulationState.idealPairLaw (state : task.FixedSimulationState params S) (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    FinDist (task.SideTable × task.SideTable) :=
  uniformOnSupport _ h

/-- The actual simulator segment and an ideal encoding share a joint law
whose ideal marginal is the full valid rectangle. -/
def FixedSimulationState.segmentCoupling (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    FinDist (Option (Fin (2 ^ S) × task.SimulationCellIndex) × (task.SideTable × task.SideTable)) :=
  readoutCoupling
    (observe (conditionalPairLaw (state.messageLaw machine layers address)
      (state.paddedCellLaw machine layers address)) some)
    (state.idealPairLaw oracle h) (fun z => state.segmentReadout machine layers address z.1)

/-- A coupled branch with a given ideal label factors into its label mass
and the uniform law of the next oriented rectangle. The simulated label
may be fixed independently of the ideal label. -/
theorem FixedSimulationState.segmentCoupling_branch_mass (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool)
    (hb : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty)
    (x : Fin (2 ^ S)) (hp : 0 < (state.messageLaw machine layers address).prob x)
    (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
    let after := ((state.updateAfterCell machine layers address oracle x hp j).next.map
      (fun next => task.orientedRectangle next.situation oracle next.active next.inactive)).getD ∅
    let read := fun z : task.SideTable × task.SideTable =>
      state.segmentReadout machine layers address z.1
    let label := some (x, j.castLE (state.partition_fits machine layers address x))
    let p := observe (conditionalPairLaw (state.messageLaw machine layers address)
      (state.paddedCellLaw machine layers address)) some
    let q := state.idealPairLaw oracle hb
    ∀ (ha : after.Nonempty) a z,
      (if read z = label then (state.segmentCoupling machine layers address oracle hb).prob (a, z) else 0) =
        (coupling p (observe q read)).prob (a, label) *
          (uniformOnSupport after ha).prob (z.2, z.1) := by
  intro after read label p q ha a z
  have hbayes := (state.updateAfterCell_posterior_bayes machine layers address oracle x hp j hb ha).2 z
  change (uniformOnSupport after ha).prob (z.2, z.1) =
    (if read z = label then q.prob z else 0) / eventMass q (fun y => read y = label) at hbayes
  have hm : (observe q read).prob label = eventMass q (fun y => read y = label) := by
    rw [observe_mass, eventMass, Finset.sum_filter]
  rw [hbayes, ← hm]
  by_cases hz : read z = label
  · rw [ite_eq_left hz, ite_eq_left hz]
    change (coupling p (observe q read)).prob (a, read z) *
      (q.prob z / (observe q read).prob (read z)) = _
    rw [hz]
  · rw [ite_eq_right hz, ite_eq_right hz, zero_div, mul_zero]

/-- The active law obtained by forgetting the inactive table of a valid
ideal encoded pair. -/
def FixedSimulationState.idealActiveLaw (state : task.FixedSimulationState params S) (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty) :
    FinDist task.SideTable :=
  observe (state.idealPairLaw oracle h) Prod.fst

/-- On a common rectangle, deleting dangerous tables and replacing the
uniform active law by the ideal marginal bounds the actual label mismatch. -/
theorem FixedSimulationState.segmentCoupling_mismatch_le (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty)
    (θ : ℝ)
    (hposterior : tvDist (uniformOnSupport state.active state.active_nonempty)
      (state.idealActiveLaw oracle h) ≤ θ) :
    eventMass (state.segmentCoupling machine layers address oracle h)
      (fun z => z.1 ≠ state.segmentReadout machine layers address z.2.1) ≤
      (2 : ℝ) ^ (-params.γ * b) + θ := by
  let read := state.segmentReadout machine layers address
  let U := uniformOnSupport state.active state.active_nonempty
  let V := uniformOnSupport state.pruned state.pruned_nonempty
  let I := state.idealActiveLaw oracle h
  let J := state.idealPairLaw oracle h
  have hmass : eventMass (state.segmentCoupling machine layers address oracle h)
      (fun z => z.1 ≠ read z.2.1) = tvDist (observe V read) (observe I read) := by
    rw [FixedSimulationState.segmentCoupling, readoutCoupling_mismatch,
      ← state.segmentReadout_law machine layers address]
    have hcomp : observe I read = observe J (fun z => read z.1) :=
      observe_comp_readout J Prod.fst read
    rw [← hcomp]
  have hsub : state.pruned ⊆ state.active := fun _ hy => (Finset.mem_filter.mp hy).1
  have hs : (1 - (2 : ℝ) ^ (-params.γ * b)) * state.active.card ≤ (state.pruned.card : ℝ) :=
    (task.removeDangerousTables_spec_of_parityBound params.parity_bound params.size_ge_two state.situation params.c_ge_four
      params.eps_pos params.eps_le_one params.gamma_pos params.eps_width params.width_bound params.density_le_one
      params.density_sum state.active_nonempty state.inactive_nonempty state.active_dense state.inactive_dense).2.1
  have hcard : (0 : ℝ) < state.active.card := by exact_mod_cast state.active_nonempty.card_pos
  have hprune : tvDist V U ≤ (2 : ℝ) ^ (-params.γ * b) := by
    rw [uniform_tv_prune _ _ _ _ hsub]
    linarith [(le_div_iff₀ hcard).mpr hs]
  rw [hmass]
  exact (readout_tv_triangle (observe V read) (observe U read) (observe I read)).trans
    (add_le_add ((observe_tv_contract V U read).trans hprune)
      ((observe_tv_contract U I read).trans hposterior))

/-- The padded index alphabet preserves the suffix-stop bound, including
unsupported memory states, at any cutoff in the unit interval. -/
private theorem FixedSimulationState.paddedSuffix_stop_le (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (x : Fin (2 ^ S)) (cutoff : ℝ) (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1) :
    eventMass (state.paddedCellLaw machine layers address x)
      (fun j => state.paddedSuffix machine layers address x j < cutoff) ≤ cutoff := by
  by_cases hp : 0 < (state.messageLaw machine layers address).prob x
  · rw [FixedSimulationState.paddedCellLaw, dite_eq_left hp, extendIndexLaw, observe_event]
    have htail := state.partitionLaw_suffix_stop_le machine layers address x hp cutoff hcutoff
    have he (j : Fin (state.observedPartition machine layers address x).cellWeights.length) :
        state.paddedSuffix machine layers address x
          (j.castLE (state.partition_fits machine layers address x)) =
          state.suffixProbability machine layers address x j.val := by
      rw [FixedSimulationState.paddedSuffix, ite_eq_left ⟨hp, j.isLt⟩]
      all_goals rfl
    refine le_trans ?_ htail
    rw [eventMass, eventMass, Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    simp only [he, le_refl]
  · simpa [eventMass, Finset.sum_filter, FixedSimulationState.paddedSuffix, hp, not_lt.mpr hunit] using hcutoff

/-- A successful comparison needs matching labels and survival of the
actual suffix check. The bound is conditional on the active-marginal
estimate for the current valid rectangle. -/
theorem FixedSimulationState.segmentCoupling_bad_le (state : task.FixedSimulationState params S)
    (machine : task.Machine M S) (layers : List (Fin M)) (address : Fin M → Fin N)
    (oracle : Fin N → Bool)
    (h : (task.orientedRectangle state.situation oracle state.active state.inactive).Nonempty)
    (θ cutoff : ℝ)
    (hposterior : tvDist (uniformOnSupport state.active state.active_nonempty)
      (state.idealActiveLaw oracle h) ≤ θ)
    (hcutoff : 0 ≤ cutoff) (hunit : cutoff ≤ 1) :
    let badSuffix := fun a : Option (Fin (2 ^ S) × task.SimulationCellIndex) =>
      match a with
      | none => False
      | some (x, j) => state.paddedSuffix machine layers address x j < cutoff
    eventMass (state.segmentCoupling machine layers address oracle h) (fun z =>
      z.1 ≠ state.segmentReadout machine layers address z.2.1 ∨ badSuffix z.1) ≤
      (2 : ℝ) ^ (-params.γ * b) + θ + cutoff := by
  intro badSuffix
  let L := state.segmentCoupling machine layers address oracle h
  let p := state.messageLaw machine layers address
  let q := state.paddedCellLaw machine layers address
  have hs : eventMass L (fun z => badSuffix z.1) ≤ cutoff := by
    rw [← observe_event L Prod.fst badSuffix]
    have hm : observe L Prod.fst = observe (conditionalPairLaw p q) some :=
      readoutCoupling_observe_fst _ _ _
    rw [hm, observe_event]
    calc
      _ = ∑ x, p.prob x * eventMass (q x)
          (fun j => state.paddedSuffix machine layers address x j < cutoff) := by
        simp only [eventMass, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro j _
        change (if state.paddedSuffix machine layers address x j < cutoff then
          p.prob x * (q x).prob j else 0) = _
        split <;> simp
      _ ≤ ∑ x, p.prob x * cutoff :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (state.paddedSuffix_stop_le machine layers address x cutoff hcutoff hunit) (p.nonneg x)
      _ = cutoff := by rw [← Finset.sum_mul, p.sum_one, one_mul]
  exact (eventMass_or_le L _ _).trans (add_le_add
    (state.segmentCoupling_mismatch_le machine layers address oracle h θ hposterior) hs)

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
