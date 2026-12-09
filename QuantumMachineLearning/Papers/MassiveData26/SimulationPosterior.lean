module

public import QuantumMachineLearning.Papers.MassiveData26.Model
public import QuantumMachineLearning.Papers.MassiveData26.PosteriorBalancedEvents
public import QuantumMachineLearning.Papers.MassiveData26.DensityRestoringPartition
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteMaximalCoupling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!

# Fixed-address conditioning in the NOPE simulation

For Algorithm 3 of arXiv:2604.07639v2, the simulator can sample the
address record before running the learner. Once the addresses of a
situation are fixed, the observed memory state is a deterministic event
on that side of the encoding rectangle. This gives the uniform posterior
over the restricted rectangle used in the coupling argument.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteMaximalCoupling
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)

open scoped Classical

noncomputable section
@[expose] public section

/-- Uniform probability on a nonempty finite support, represented
as a law on the ambient type. -/
def uniformOnSupport {U : Type} [Fintype U] [DecidableEq U]
    (support : Finset U) (h : support.Nonempty) : FinDist U where
  prob u := if u ∈ support then (support.card : ℝ)⁻¹ else 0
  nonneg u := by split <;> positivity
  sum_one := by
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun u => u ∈ support) = support := by ext u; simp
    rw [hfilter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast h.card_pos.ne')

/-- A uniform draw hits a finite event with its proportion of support. -/
theorem uniformOnSupport_event {U : Type} [Fintype U] [DecidableEq U]
    (support : Finset U) (h : support.Nonempty) (E : U → Prop) [DecidablePred E] :
    eventMass (uniformOnSupport support h) E = ((support.filter E).card : ℝ) / support.card := by
  unfold eventMass
  simp only [uniformOnSupport, ← Finset.sum_filter]
  have hs : (Finset.univ.filter E).filter (fun u => u ∈ support) = support.filter E := by
    ext u
    simp [and_comm]
  rw [hs, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Holding all random addresses fixed, the endpoint of a segment is a
function of its starting learner state and the table for its situation. -/
def NOPE.Machine.runFixedSituation {N T b M S : ℕ} {task : NOPE N T b}
    (machine : task.Machine M S) (layers : List (Fin M)) (start : Fin (2 ^ S))
    (address : Fin M → Fin N) (situation : Bool) (table : Fin N → BitString b) : Fin (2 ^ S) :=
  layers.foldl (fun state i => machine.next i state (address i, table (address i), situation)) start

/-- Running the segment of a genuine encoding draw agrees exactly with
running the fixed-address simulator on the table for that situation. -/
theorem NOPE.Machine.runFixedSituation_eq {N T b M S : ℕ} {task : NOPE N T b}
    (machine : task.Machine M S) {o : task.Oracle} (draw : task.SampledData o M)
    (layers : List (Fin M)) (start : Fin (2 ^ S)) (situation : Bool)
    (h : ∀ i ∈ layers, draw.situation.val i = situation) :
    machine.runFixedSituation layers start draw.address situation (draw.encoding.val situation) =
      layers.foldl (fun state i => machine.next i state (task.transcript draw i)) start := by
  induction layers generalizing start with
  | nil => rfl
  | cons i rest ih =>
    have hi := h i (List.mem_cons_self ..)
    unfold NOPE.Machine.runFixedSituation
    rw [List.foldl_cons, List.foldl_cons]
    simpa only [NOPE.transcript, NOPE.sample, hi, NOPE.Machine.runFixedSituation] using
      ih (machine.next i start (draw.address i, draw.encoding.val situation (draw.address i), situation))
        (fun j hj => h j (List.mem_cons_of_mem _ hj))

namespace NOPE

variable {N T b : ℕ} (task : NOPE N T b)

/-- A complete table for a single situation. -/
abbrev SideTable (_task : NOPE N T b) := Fin N → BitString b

/-- The valid oracle encodings inside a pair of current supports. -/
def rectangleEncodings (left right : Finset task.SideTable) (o : Fin N → Bool) :
    Finset (task.SideTable × task.SideTable) :=
  (left.product right).filter (fun z => ∀ i, task.encoding (z.1 i) (z.2 i) = o i)

/-- The currently active table of an encoding pair. -/
def activeTable (situation : Bool)
    (z : task.SideTable × task.SideTable) : task.SideTable :=
  if situation then z.2 else z.1

/-- Keep on the active side only the tables giving the observed state
under the already sampled addresses. -/
def restrictMemory {M S : ℕ} (machine : task.Machine M S)
    (layers : List (Fin M)) (start observed : Fin (2 ^ S)) (address : Fin M → Fin N)
    (situation : Bool) (side : Finset task.SideTable) : Finset task.SideTable :=
  side.filter fun y => machine.runFixedSituation layers start address situation y = observed

/-- The memory-state event on actual oracle encodings restricts exactly
one side of the encoding rectangle, even though the two valid tables
are correlated by the encoded oracle. -/
theorem rectangle_memory_restriction {M S : ℕ} (machine : task.Machine M S)
    (layers : List (Fin M)) (start observed : Fin (2 ^ S)) (address : Fin M → Fin N)
    (situation : Bool) (left right : Finset task.SideTable) (o : Fin N → Bool) :
    ((task.rectangleEncodings left right o).filter (fun z =>
      machine.runFixedSituation layers start address situation (activeTable task situation z) = observed)) =
      if situation then
        task.rectangleEncodings left (task.restrictMemory machine layers start observed address situation right) o
      else
        task.rectangleEncodings (task.restrictMemory machine layers start observed address situation left) right o := by
  ext z
  cases situation <;>
    simp [rectangleEncodings, restrictMemory, activeTable, and_assoc, and_left_comm, and_comm]

/-- Bayesian update for the encoded pair after a fixed-address segment.
The posterior is uniform on the exact filtered rectangle, and the
conditioning probability is the fraction of valid pairs retained. -/
theorem rectangle_memory_bayes {M S : ℕ} (machine : task.Machine M S)
    (layers : List (Fin M)) (start observed : Fin (2 ^ S)) (address : Fin M → Fin N)
    (situation : Bool) (left right : Finset task.SideTable) (o : Fin N → Bool) :
    let U := task.rectangleEncodings left right o
    let E := fun z => machine.runFixedSituation layers start address situation (activeTable task situation z) =
      observed
    let V := if situation then
        task.rectangleEncodings left (task.restrictMemory machine layers start observed address situation right) o
      else
        task.rectangleEncodings (task.restrictMemory machine layers start observed address situation left) right o
    ∀ (hU : U.Nonempty) (hV : V.Nonempty),
      eventMass (uniformOnSupport U hU) E = (V.card : ℝ) / U.card ∧
      ∀ z, (uniformOnSupport V hV).prob z =
        (if E z then (uniformOnSupport U hU).prob z else 0) /
          eventMass (uniformOnSupport U hU) E := by
  intro U E V hU hV
  have he : U.filter E = V :=
    task.rectangle_memory_restriction machine layers start observed address situation left right o
  have hm := uniformOnSupport_event U hU E
  rw [he] at hm
  refine ⟨hm, fun z => ?_⟩
  have hz : z ∈ V ↔ z ∈ U ∧ E z := by rw [← he, Finset.mem_filter]
  have hu0 : (U.card : ℝ) ≠ 0 := by exact_mod_cast hU.card_pos.ne'
  have hv0 : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.card_pos.ne'
  rw [hm]
  change (if z ∈ V then (V.card : ℝ)⁻¹ else 0) =
    (if E z then (if z ∈ U then (U.card : ℝ)⁻¹ else 0) else 0) / _
  by_cases hmem : z ∈ U
  · by_cases hE : E z
    · simp only [hz, hmem, hE, true_and, ite_true]
      field_simp [hu0, hv0]
    · simp [hz, hE]
  · simp [hz, hmem]

/-- The ideal encodings satisfy the oracle in the original side order,
even when the active table is the second one. -/
def matchesOracle (situation : Bool) (o : Fin N → Bool) (active inactive : task.SideTable) : Prop :=
  ∀ i, (if situation then task.encoding (inactive i) (active i)
    else task.encoding (active i) (inactive i)) = o i

/-- Filter the inactive support using only the queried coordinates and
the fixed active values of the selected density-restoring cell. -/
def restrictQueriedValues (situation : Bool) (I : Finset (Fin N))
    (values : task.SideTable) (answers : Fin N → Bool) (R : Finset task.SideTable) :
    Finset task.SideTable :=
  R.filter fun y => ∀ i ∈ I, (if situation then task.encoding (y i) (values i)
    else task.encoding (values i) (y i)) = answers i

/-- After the density-restoring cell fixes its active coordinates, the
query-answer check preserves exactly the valid pairs in that cell. In
particular it preserves the conditional uniform law of the ideal pair. -/
theorem queried_filter_preserves_valid_pairs (situation : Bool)
    (I : Finset (Fin N)) (values : task.SideTable) (o : Fin N → Bool)
    (L R : Finset task.SideTable) :
    ((densityFiber L I values).product (task.restrictQueriedValues situation I values o R)).filter
      (fun z => task.matchesOracle situation o z.1 z.2) =
    (((densityFiber L I values).product R).filter (fun z => task.matchesOracle situation o z.1 z.2)) := by
  apply Finset.ext
  intro z
  constructor
  · intro hz
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hz
    obtain ⟨hL, hR⟩ := Finset.mem_product.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL, (Finset.mem_filter.mp hR).1⟩, hv⟩
  · intro hz
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hz
    obtain ⟨hL, hR⟩ := Finset.mem_product.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL, Finset.mem_filter.mpr ⟨hR, ?_⟩⟩, hv⟩
    intro i hi
    have he := (mem_densityFiber.mp hL).2 i hi
    simpa only [he] using (hv i)

/-- Equation (473) on the actual learner segment. Apply the same memory
and cell readout to a maximal coupling of the simulated side and the
oracle-conditioned side. A mismatch in what is read requires a mismatch
of the coupled tables. -/
theorem memory_cell_mismatch_le {M S : ℕ} {J : Type}
    (machine : task.Machine M S) (layers : List (Fin M)) (start : Fin (2 ^ S))
    (address : Fin M → Fin N) (situation : Bool) (o : Fin N → Bool)
    (cell : Fin (2 ^ S) → task.SideTable → J) (p q : FinDist task.SideTable)
    {reference θ : ℝ} (href : 0 < reference) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hglobal :
      (1 - θ / 8) * reference ≤ p.expect (rowLikelihood q (task.matchesOracle situation o)) ∧
      p.expect (rowLikelihood q (task.matchesOracle situation o)) ≤ (1 + θ / 8) * reference)
    (hcond : ∀ E : task.SideTable → Prop, 1 / 2 ≤ sideEventMass p E →
      (1 - θ / 4) * reference * sideEventMass p E ≤
        jointSideEventMass p q (task.matchesOracle situation o) E ∧
      jointSideEventMass p q (task.matchesOracle situation o) E ≤
        (1 + θ / 4) * reference * sideEventMass p E) :
    let hpos := (mul_pos (by linarith : 0 < 1 - θ / 8) href).trans_le hglobal.1
    let ideal := posteriorProductMarginal p q (task.matchesOracle situation o) hpos
    let read := fun y =>
      let state := machine.runFixedSituation layers start address situation y
      (state, cell state y)
    eventMass (coupling p ideal) (fun z => read z.1 ≠ read z.2) ≤ θ := by
  classical
  intro hpos ideal read
  have htv : tvDist p ideal ≤ θ :=
    posterior_tv_of_balanced_events p q (task.matchesOracle situation o) href hθ hθ₁ hglobal hcond
  have hc : eventMass (coupling p ideal) (fun z => z.1 ≠ z.2) = tvDist p ideal := by
    rw [eventMass, Finset.sum_filter]
    exact coupling_mismatch p ideal
  exact (eventMass_mono (coupling p ideal) _ _ (fun z h he => h (congrArg read he))).trans
    (hc.le.trans htv)

end NOPE

/-- In the two-address example, every candidate can give the observed
zero when the address is averaged out. Conditioning on that observation
nevertheless reweights the two candidates to two thirds and one third. -/
theorem positive_likelihood_support_not_posterior :
    let prior := uniformLaw Bool
    let event := fun candidate address : Bool => (address && candidate) = false
    (∀ candidate, 0 < rowLikelihood prior event candidate) ∧
    ∃ h : 0 < prior.expect (rowLikelihood prior event),
      (posteriorProductMarginal prior prior event h).prob false = 2 / 3 ∧
      (posteriorProductMarginal prior prior event h).prob true = 1 / 3 := by
  intro p E
  have h0 : rowLikelihood p E false = 1 := by
    norm_num [rowLikelihood, p, E, uniformLaw, Fintype.sum_bool]
  have h1 : rowLikelihood p E true = 1 / 2 := by
    norm_num [rowLikelihood, p, E, uniformLaw, Fintype.sum_bool]
  have htotal : p.expect (rowLikelihood p E) = 3 / 4 := by
    simp only [FinDist.expect, Fintype.sum_bool, h0, h1]
    norm_num [p, uniformLaw]
  refine ⟨fun c => ?_, ⟨by rw [htotal]; norm_num, ?_, ?_⟩⟩
  · cases c <;> norm_num [h0, h1]
  · change p.prob false * rowLikelihood p E false / p.expect (rowLikelihood p E) = _
    rw [h0, htotal]
    norm_num [p, uniformLaw]
  · change p.prob true * rowLikelihood p E true / p.expect (rowLikelihood p E) = _
    rw [h1, htotal]
    norm_num [p, uniformLaw]

end
end
end QuantumMachineLearning.Papers.MassiveData26
