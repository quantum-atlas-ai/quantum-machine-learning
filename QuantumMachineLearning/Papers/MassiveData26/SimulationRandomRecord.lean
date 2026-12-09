module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationSituationSchedule

/-!

# Averaging the E.24 simulator over its random data record

The address word and the block-constant situation word form the
simulator's initial random record. The original learner additionally
draws a uniform valid encoding independently. Averaging the
fixed-record bounds therefore compares both simulators to the
original NOPE prediction law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt
  (observe observe_expect observe_mass)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- Sample the seed and return only the result of the finite kernel at
that seed. -/
def finiteMixtureLaw {A Y : Type} [Fintype A] [Fintype Y]
    (p : FinDist A) (K : A → FinDist Y) : FinDist Y :=
  observe (conditionalPairLaw p K) Prod.snd

/-- The law of the mixed result has the weighted masses of its kernels. -/
theorem finiteMixtureLaw_prob {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y]
    (p : FinDist A) (K : A → FinDist Y) (y : Y) :
    (finiteMixtureLaw p K).prob y = ∑ a, p.prob a * (K a).prob y := by
  rw [finiteMixtureLaw, observe_mass, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp [conditionalPairLaw]

/-- A mixture of readouts of an independent draw is the readout of the
joint seed and independent record. -/
theorem finiteMixtureLaw_independent_observe {A X Y : Type} [Fintype A] [Fintype X] [Fintype Y]
    (p : FinDist A) (q : FinDist X) (f : A → X → Y) :
    finiteMixtureLaw p (fun a => observe q (f a)) =
      observe (conditionalPairLaw p (fun _ => q)) (fun z => f z.1 z.2) := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro y
  rw [finiteMixtureLaw_prob, observe_mass, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [observe_mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f a x = y <;> simp [h, conditionalPairLaw]

/-- Averaging two families with the same seed law preserves a uniform
bound on their conditional total variation. -/
theorem finiteMixtureLaw_tv_le {A Y : Type} [Fintype A] [Fintype Y] [DecidableEq Y]
    (p : FinDist A) (K L : A → FinDist Y) (δ : ℝ) (h : ∀ a, tvDist (K a) (L a) ≤ δ) :
    tvDist (finiteMixtureLaw p K) (finiteMixtureLaw p L) ≤ δ := by
  let k := finiteMixtureLaw p K
  let l := finiteMixtureLaw p L
  let f := fun y : Y => if l.prob y ≤ k.prob y then (1 : ℝ) else 0
  have hf₀ (y : Y) : 0 ≤ f y := by dsimp only [f]; split <;> norm_num
  have hf₁ (y : Y) : f y ≤ 1 := by dsimp only [f]; split <;> norm_num
  have hf (r : FinDist Y) : r.expect f = sideEventMass r (fun y => l.prob y ≤ k.prob y) := by
    simp only [FinDist.expect, f, mul_ite, mul_one, mul_zero, sideEventMass]
  change tvDist k l ≤ δ
  rw [tvDist_positive_event, ← hf k, ← hf l]
  simp only [k, l, finiteMixtureLaw, observe_expect, conditionalPairLaw_expect]
  change (∑ a, p.prob a * (K a).expect f) - (∑ a, p.prob a * (L a).expect f) ≤ δ
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ a, p.prob a * δ := Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      ((bounded_expect_gap_le_tv (K a) (L a) f hf₀ hf₁).trans (h a)) (p.nonneg a)
    _ = δ := by rw [← Finset.sum_mul, p.sum_one, one_mul]

/-- Two independent uniform finite draws give the uniform product law. -/
private theorem conditionalPairLaw_uniform {A X : Type} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] :
    conditionalPairLaw (uniformLaw A) (fun _ => uniformLaw X) = uniformLaw (A × X) := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro z
  change (Fintype.card A : ℝ)⁻¹ * (Fintype.card X : ℝ)⁻¹ = (Fintype.card (A × X) : ℝ)⁻¹
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, mul_comm]

/-- A bijective readout of a uniform draw remains uniform. -/
private theorem observe_uniformLaw_equiv {A X : Type} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (e : A ≃ X) : observe (uniformLaw A) e = uniformLaw X := by
  apply Qatlib.Concepts.ProbabilityCore.Concentration.FinDist.ext
  intro x
  rw [observe_mass, Finset.sum_eq_single (e.symm x), ite_eq_left (Equiv.apply_symm_apply e x)]
  · change (Fintype.card A : ℝ)⁻¹ = (Fintype.card X : ℝ)⁻¹
    rw [Fintype.card_congr e]
  · intro a _ ha
    exact ite_eq_right fun he => ha (e.injective (he.trans (e.apply_symm_apply x).symm))
  · exact fun h => (h (Finset.mem_univ _)).elim

namespace NOPE

variable {N T b M S : ℕ} {task : NOPE N T b} {params : task.FixedSimulationParameters}

/-- The random choices shared by the simulator and the original learner. -/
abbrev SimulationRecord (task : NOPE N T b) (M : ℕ) :=
  (Fin M → Fin N) × task.BlockSituation M

instance : Nonempty (task.SimulationRecord M) :=
  ⟨⟨fun _ => ⟨0, task.Npos⟩, ⟨fun _ => false, fun _ _ _ => rfl⟩⟩⟩

/-- The independent record and encoding enumerate the original finite
sample data product. -/
def recordEncodingEquiv (o : task.Oracle) (M : ℕ) :
    (task.SimulationRecord M × task.EncodingFiber o) ≃ task.SampledData o M where
  toFun z := ⟨z.2, z.1.1, z.1.2⟩
  invFun z := ((z.address, z.situation), z.encoding)
  left_inv z := by cases z; rfl
  right_inv z := by cases z; rfl

/-- The original data law is exactly a uniform record and an independent
uniform valid encoding. -/
theorem dataLaw_eq_independent_record (o : task.Oracle) (M : ℕ) :
    task.dataLaw o M = observe (conditionalPairLaw (uniformLaw (task.SimulationRecord M))
      (fun _ => uniformLaw (task.EncodingFiber o))) (recordEncodingEquiv o M) := by
  rw [conditionalPairLaw_uniform, observe_uniformLaw_equiv]
  rfl

/-- The modified simulator's conditional output uses the schedule of the
sampled situation word. -/
def recordModifiedOutputLaw (params : task.FixedSimulationParameters) (machine : task.Machine M S)
    (oracle : Fin N → Bool) (η : ℝ) (record : task.SimulationRecord M) : FinDist (Option Bool) :=
  let schedule := fixedSituationSchedule record.2.val
  let state := initialFixedSimulationState (params := params) schedule.first machine.initial
  fixedModifiedOutputLaw machine record.1 oracle (simulationSuffixCutoff N b η)
    schedule.segments schedule.last (some state)

/-- The conditional output of the actual capped simulator of Algorithm 3. -/
def recordCappedOutputLaw (params : task.FixedSimulationParameters) (machine : task.Machine M S)
    (oracle : Fin N → Bool) (η : ℝ) (record : task.SimulationRecord M) : FinDist (Option Bool) :=
  let schedule := fixedSituationSchedule record.2.val
  let state := initialFixedSimulationState (params := params) schedule.first machine.initial
  let cutoff := simulationSuffixCutoff N b η
  let E := executeFixedSimulation machine record.1 oracle cutoff schedule.segments (some state)
  let C := fixedSimulationCap machine record.1 oracle cutoff
    ((2 : ℝ) ^ (schedule.segments.length * S + b))⁻¹
    schedule.segments (some state) 1 (simulationQueryCap η b schedule.segments.length S)
  let terminal := fun w => fixedTerminalOutputLaw machine schedule.last record.1 (E.final w)
  observe (C.withTerminalLaw (zeroMemory S) (zeroCell task) terminal none) Prod.snd

/-- The law of the original learner's output conditional on the sampled
record, retaining the original uniform encoding distribution. -/
def recordGenuineOutputLaw (machine : task.Machine M S) (o : task.Oracle)
    (record : task.SimulationRecord M) : FinDist (Option Bool) :=
  observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
    some (Machine.predict task machine (task.transcript ⟨Y, record.1, record.2⟩)))

/-- Mixing the genuine conditional output laws recovers the learner's
prediction on the original NOPE sample distribution. -/
theorem recordGenuineOutputLaw_average_eq (machine : task.Machine M S) (o : task.Oracle) :
    finiteMixtureLaw (uniformLaw (task.SimulationRecord M)) (recordGenuineOutputLaw machine o) =
      observe (task.dataLaw o M) (fun draw =>
        some (Machine.predict task machine (task.transcript draw))) := by
  rw [dataLaw_eq_independent_record, observe_comp_readout]
  exact finiteMixtureLaw_independent_observe _ _ _

/-- Equation (478), averaging the fixed-record comparison of the
modified simulator over the actual random address and situation words. -/
theorem modifiedOutputLaw_average_tv_le (machine : task.Machine M S) (o : task.Oracle)
    (η : ℝ) (hη : 0 < η) (hM : M ≤ (2 * N * b) * T)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) :
    tvDist (finiteMixtureLaw (uniformLaw (task.SimulationRecord M))
      (recordModifiedOutputLaw params machine o.val η))
      (observe (task.dataLaw o M) (fun draw =>
        some (Machine.predict task machine (task.transcript draw)))) ≤
      (2 : ℝ) ^ (-η * b / 8 - 1) := by
  rw [← recordGenuineOutputLaw_average_eq machine o]
  apply finiteMixtureLaw_tv_le
  intro record
  let schedule := fixedSituationSchedule record.2.val
  exact sourceFixedModifiedOutput_tv_le_model (params := params) machine o record.1 record.2 η hη
    schedule.segments schedule.last schedule.first schedule.respects schedule.order
    (fixedSituationSchedule_length_le record.2 hM) hlocal

/-- Averaging the capped simulator proves the full E.3.3 output
comparison on the original NOPE sample law. -/
theorem cappedOutputLaw_average_tv_le (machine : task.Machine M S) (o : task.Oracle)
    (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1) (hM : M ≤ (2 * N * b) * T)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) :
    tvDist (finiteMixtureLaw (uniformLaw (task.SimulationRecord M))
      (recordCappedOutputLaw params machine o.val η))
      (observe (task.dataLaw o M) (fun draw =>
        some (Machine.predict task machine (task.transcript draw)))) ≤ (2 : ℝ) ^ (-η * b / 8) := by
  rw [← recordGenuineOutputLaw_average_eq machine o]
  apply finiteMixtureLaw_tv_le
  intro record
  let schedule := fixedSituationSchedule record.2.val
  exact sourceFixedCappedOutput_tv_le_model machine o record.1 record.2 η hη hη₂ hκ
    schedule.segments schedule.last schedule.first schedule.respects schedule.order
    (fixedSituationSchedule_length_le record.2 hM) hlocal

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
