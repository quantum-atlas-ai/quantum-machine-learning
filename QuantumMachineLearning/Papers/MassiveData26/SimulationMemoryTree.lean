module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationMemoryRecord
public import QuantumMachineLearning.Papers.MassiveData26.SimulationSourceLower
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationTask

/-!

# The E.24 query tree with its full transcript as output

A fixed situation record determines the number of observed memories.
The finite output space records that length together with the memory
word and final Boolean. The compiled tree law is independent of the
oracle and has a common depth for all records and learner seeds.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist tvDist)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe)
open scoped Classical

noncomputable section
@[expose] public section

/-- A successful transcript has at most one memory entry per sample.
Its actual number of entries is part of the observable result. -/
abbrev BoundedMemoryTranscript (M S : ℕ) := Σ r : Fin (M + 1), MemoryTranscript S r.val

/-- Include a fixed-length transcript into the common finite output type. -/
def includeMemoryTranscript {M S r : ℕ} (hr : r ≤ M) :
    Option (MemoryTranscript S r) → Option (BoundedMemoryTranscript M S) :=
  Option.map (fun z => ⟨⟨r, Nat.lt_succ_of_le hr⟩, z⟩)

/-- Encode each memory state by its S-bit label and append the final
answer as the last bit of the source transcript. -/
def memoryTranscriptBitsEquiv (S r : ℕ) : MemoryTranscript S r ≃ BitString (r * S + 1) :=
  (Equiv.prodCongr
    ((Equiv.arrowCongr (Equiv.refl (Fin r)) (forrelationAddressEquiv S)).trans (flattenBlocks r S))
    (Equiv.refl Bool)).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (r * S + 1) => Bool)))

/-- The transcript encoding preserves the last-bit readout. -/
theorem memoryTranscriptBitsEquiv_last {S r : ℕ} (z : MemoryTranscript S r) :
    memoryTranscriptBitsEquiv S r z (Fin.last (r * S)) = z.2 := by
  simp [memoryTranscriptBitsEquiv, Fin.snocEquiv]

/-- The bit form of a transcript carries its actual number of memory blocks. -/
abbrev BoundedMemoryTranscriptBits (M S : ℕ) := Σ r : Fin (M + 1), BitString (r.val * S + 1)

/-- The tagged memory and bit transcripts enumerate the same outputs. -/
def boundedMemoryTranscriptBitsEquiv (M S : ℕ) :
    BoundedMemoryTranscript M S ≃ BoundedMemoryTranscriptBits M S :=
  Equiv.sigmaCongrRight (fun r => memoryTranscriptBitsEquiv S r.val)

namespace BoundedOracleTree

variable {σ X Y : Type}

/-- Change a tree's leaf output without changing its queries. -/
def mapOutput (f : X → Y) : (d : ℕ) → BoundedOracleTree σ X d → BoundedOracleTree σ Y d
  | 0, x => f x
  | d + 1, (i, left, right) => (i, mapOutput f d left, mapOutput f d right)

/-- Leaf postprocessing commutes with running the query tree. -/
theorem eval_mapOutput (f : X → Y) (o : σ → Bool) (d : ℕ) (t : BoundedOracleTree σ X d) :
    eval o d (mapOutput f d t) = f (eval o d t) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨i, l, r⟩ := t
    change eval o d (if o i then mapOutput f d r else mapOutput f d l) =
      f (eval o d (if o i then r else l))
    cases o i <;> simp [ih]

end BoundedOracleTree

namespace NOPE

open BoundedOracleTree

variable {N T b M S : ℕ} {task : NOPE N T b}

/-- There are at most as many observed memories as samples. -/
theorem fixedSituationSchedule_memoryLength_le (α : task.BlockSituation M) :
    (fixedSituationSchedule α.val).segments.length ≤ M :=
  (fixedSituationSchedule_nonterminal_le α).trans (Nat.div_le_self M T)

/-- Read the original learner's transcript from its actual sample data. -/
def Machine.readRecordedMemoryTranscript (machine : task.Machine M S)
    {o : task.Oracle} (draw : task.SampledData o M) :
    Option (BoundedMemoryTranscript M S) :=
  let schedule := fixedSituationSchedule draw.situation.val
  includeMemoryTranscript (fixedSituationSchedule_memoryLength_le draw.situation)
    (some (machine.recordedMemoryTranscript (task.transcript draw) schedule.last schedule.segments machine.initial))

/-- The final bit of the transcript is the prediction on the original samples. -/
theorem Machine.readRecordedMemoryTranscript_answer (machine : task.Machine M S)
    {o : task.Oracle} (draw : task.SampledData o M) :
    (machine.readRecordedMemoryTranscript draw).map (fun z => z.2.2) =
      some (Machine.predict task machine (task.transcript draw)) := by
  let schedule := fixedSituationSchedule draw.situation.val
  change some (machine.recordedMemoryTranscript (task.transcript draw) schedule.last
    schedule.segments machine.initial).2 = _
  rw [Machine.recordedMemoryTranscript_answer, schedule.order]
  rfl

/-- The observable transcript of the actual capped simulator conditional
on the sampled public record. -/
def recordCappedMemoryTranscriptLaw (params : task.FixedSimulationParameters) (machine : task.Machine M S)
    (oracle : Fin N → Bool) (η : ℝ) (record : task.SimulationRecord M) :
    FinDist (Option (BoundedMemoryTranscript M S)) :=
  let schedule := fixedSituationSchedule record.2.val
  let state := initialFixedSimulationState (params := params) schedule.first machine.initial
  let floor := ((2 : ℝ) ^ (schedule.segments.length * S + b))⁻¹
  let budget := simulationQueryCap η b schedule.segments.length S
  fixedCappedReadoutLaw machine record.1 oracle (simulationSuffixCutoff N b η) floor
    schedule.segments schedule.last (some state) 1 budget none
    (fun w y => includeMemoryTranscript (fixedSituationSchedule_memoryLength_le record.2) (readMemoryTranscript w y))

/-- The genuine conditional transcript retains the uniform valid
encoding of the fixed oracle. -/
def recordGenuineMemoryTranscriptLaw (machine : task.Machine M S) (o : task.Oracle)
    (record : task.SimulationRecord M) : FinDist (Option (BoundedMemoryTranscript M S)) :=
  observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
    machine.readRecordedMemoryTranscript ⟨Y, record.1, record.2⟩)

/-- Adding the length tag preserves the fixed-record total variation bound. -/
theorem recordCappedMemoryTranscript_tv_le (params : task.FixedSimulationParameters)
    (machine : task.Machine M S) (o : task.Oracle) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1) (hM : M ≤ (2 * N * b) * T)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η)
    (record : task.SimulationRecord M) :
    tvDist (recordCappedMemoryTranscriptLaw params machine o.val η record)
      (recordGenuineMemoryTranscriptLaw machine o record) ≤ (2 : ℝ) ^ (-η * b / 8) := by
  let schedule := fixedSituationSchedule record.2.val
  let state := initialFixedSimulationState (params := params) schedule.first machine.initial
  let floor := ((2 : ℝ) ^ (schedule.segments.length * S + b))⁻¹
  let budget := simulationQueryCap η b schedule.segments.length S
  let tag := includeMemoryTranscript (S := S) (fixedSituationSchedule_memoryLength_le record.2)
  let p := fixedCappedReadoutLaw machine record.1 o.val (simulationSuffixCutoff N b η) floor
    schedule.segments schedule.last (some state) 1 budget none readMemoryTranscript
  let q := observe (uniformLaw (task.EncodingFiber o)) (fun Y =>
    some (machine.recordedMemoryTranscript (task.transcript ⟨Y, record.1, record.2⟩)
      schedule.last schedule.segments machine.initial))
  have hp : observe p tag = recordCappedMemoryTranscriptLaw params machine o.val η record := by
    dsimp only [p]
    rw [observe_fixedCappedReadoutLaw]
    rfl
  have hq : observe q tag = recordGenuineMemoryTranscriptLaw machine o record := by
    dsimp only [q]
    rw [observe_comp_readout]
    rfl
  rw [← hp, ← hq]
  refine (observe_tv_contract p q tag).trans ?_
  exact sourceFixedCappedMemoryTranscript_tv_le_model machine o record.1 record.2 η hη hη₂ hκ
    schedule.segments schedule.last schedule.first schedule.respects
    (fixedSituationSchedule_length_le record.2 hM) hlocal

/-- Genuine conditional transcripts average to the transcript drawn
from the actual learner's data law. -/
theorem recordGenuineMemoryTranscript_average_eq (machine : task.Machine M S) (o : task.Oracle) :
    finiteMixtureLaw (uniformLaw (task.SimulationRecord M)) (recordGenuineMemoryTranscriptLaw machine o) =
      observe (task.dataLaw o M) machine.readRecordedMemoryTranscript := by
  rw [dataLaw_eq_independent_record, observe_comp_readout]
  exact finiteMixtureLaw_independent_observe _ _ _

/-- The tree for one record, padded to a budget independent of that record. -/
def compileRecordMemoryTreeLaw (params : task.FixedSimulationParameters) (machine : task.Machine M S)
    (η : ℝ) (hη : 0 ≤ η) (record : task.SimulationRecord M) :
    FinDist (BoundedOracleTree (Fin N) (Option (BoundedMemoryTranscript M S)) (simulationQueryCap η b (M / T) S)) :=
  let schedule := fixedSituationSchedule record.2.val
  let state := initialFixedSimulationState (params := params) schedule.first machine.initial
  let floor := ((2 : ℝ) ^ (schedule.segments.length * S + b))⁻¹
  let localCap := simulationQueryCap η b schedule.segments.length S
  let cap := simulationQueryCap η b (M / T) S
  let hcap : localCap ≤ cap := simulationQueryCap_mono_rounds hη b S
    (fixedSituationSchedule_nonterminal_le record.2)
  let compiler := compileFixedCappedReadoutTreeLaw machine record.1 (simulationSuffixCutoff N b η) floor
    schedule.last (none : Option (BoundedMemoryTranscript M S)) schedule.segments
    (fun w y => includeMemoryTranscript (fixedSituationSchedule_memoryLength_le record.2) (readMemoryTranscript w y))
    (some state) 1 localCap
  observe compiler (fun t => cast (Nat.add_sub_of_le hcap) (pad ⟨0, task.Npos⟩ t (cap - localCap)))

/-- Evaluating the fixed-record tree yields exactly the capped
observable transcript law. -/
theorem observe_eval_compileRecordMemoryTreeLaw (params : task.FixedSimulationParameters)
    (machine : task.Machine M S) (η : ℝ) (hη : 0 ≤ η)
    (record : task.SimulationRecord M) (oracle : Fin N → Bool) :
    observe (compileRecordMemoryTreeLaw params machine η hη record) (eval oracle (simulationQueryCap η b (M / T) S)) =
      recordCappedMemoryTranscriptLaw params machine oracle η record := by
  rw [compileRecordMemoryTreeLaw, observe_comp_readout]
  simp only [Function.comp_def, eval_cast, eval_pad]
  rw [observe_eval_compileFixedCappedReadoutTreeLaw]
  rfl

/-- Sample the learner seed and the public record before drawing the
deterministic tree that will read the unknown oracle. -/
def compileLearnerMemoryTreeLaw {r : ℕ} (params : task.FixedSimulationParameters)
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 ≤ η) :
    FinDist (BoundedOracleTree (Fin N) (Option (BoundedMemoryTranscript M S)) (simulationQueryCap η b (M / T) S)) :=
  finiteMixtureLaw (learnerSeedLaw learner) (fun s => finiteMixtureLaw (uniformLaw (task.SimulationRecord M))
    (compileRecordMemoryTreeLaw params (learner.machine s) η hη))

/-- The genuine transcript distribution includes the learner seed and
the original NOPE sample distribution. -/
def genuineLearnerMemoryTranscriptLaw {r : ℕ} (learner : task.RandomizedMachine M S r) (o : task.Oracle) :
    FinDist (Option (BoundedMemoryTranscript M S)) :=
  finiteMixtureLaw (learnerSeedLaw learner) (fun s =>
    observe (task.dataLaw o M) (learner.machine s).readRecordedMemoryTranscript)

/-- The full transcript error is uniform after averaging the learner
seed and the public record, with the same depth for every oracle. -/
theorem compileLearnerMemoryTreeLaw_tv_le {r : ℕ} (params : task.FixedSimulationParameters)
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hκ : η * b / 6920 ≤ (1 - params.δ) * b - 1) (hM : M ≤ (2 * N * b) * T)
    (hlocal : (2 : ℝ) ^ (-params.γ * b) ≤ simulationSuffixCutoff N b η) (o : task.Oracle) :
    tvDist (observe (compileLearnerMemoryTreeLaw params learner η hη.le)
      (eval o.val (simulationQueryCap η b (M / T) S))) (genuineLearnerMemoryTranscriptLaw learner o) ≤
      (2 : ℝ) ^ (-η * b / 8) := by
  rw [compileLearnerMemoryTreeLaw, observe_finiteMixtureLaw, genuineLearnerMemoryTranscriptLaw]
  apply finiteMixtureLaw_tv_le
  intro s
  rw [observe_finiteMixtureLaw, ← recordGenuineMemoryTranscript_average_eq]
  apply finiteMixtureLaw_tv_le
  intro record
  rw [observe_eval_compileRecordMemoryTreeLaw]
  exact recordCappedMemoryTranscript_tv_le params (learner.machine s) o η hη hη₂ hκ hM hlocal record

/-- The full-transcript consequence of E.24, with the numerical width
assumptions and an explicit worst-case query bound. -/
theorem sourceLowDiscrepancy_memoryTranscript_tree {r : ℕ}
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2) (hN : 2 ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hlogWidth : sourceSimulationScale η * Real.logb 2 (b : ℝ) ≤ 2 * b)
    (hS : 1 ≤ S) (hM : M ≤ 2 * N * T * b) :
    ∃ (q : ℕ) (p : FinDist (BoundedOracleTree (Fin N) (Option (BoundedMemoryTranscript M S)) q)),
      (q : ℝ) ≤ (34600 / η + 1) * ((M : ℝ) * S / ((T : ℝ) * b) + 1) ∧
      ∀ o : task.Oracle, tvDist (observe p (eval o.val q)) (genuineLearnerMemoryTranscriptLaw learner o) ≤
        (2 : ℝ) ^ (-η * b / 8) := by
  obtain ⟨params, hκ, hlocal⟩ :=
    exists_sourceLowDiscrepancySimulationParameters η hη hη₂ hN hg hwidth hlogWidth
  let p := compileLearnerMemoryTreeLaw params learner η hη.le
  have hM' : M ≤ (2 * N * b) * T := by simpa only [Nat.mul_right_comm] using hM
  exact ⟨_, p, simulationQueryCap_sampleSpace_le task (M := M) η hη hS,
    compileLearnerMemoryTreeLaw_tv_le params learner η hη hη₂ hκ hM' hlocal⟩

/-- At a sufficiently large source size, E.24 follows from the
discrepancy condition and the paper's width requirement. -/
theorem theoremE24 {r : ℕ}
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hS : 1 ≤ S) (hM : M ≤ 2 * N * T * b) :
    ∃ (q : ℕ) (p : FinDist (BoundedOracleTree (Fin N) (Option (BoundedMemoryTranscript M S)) q)),
      (q : ℝ) ≤ (34600 / η + 1) * ((M : ℝ) * S / ((T : ℝ) * b) + 1) ∧
      ∀ o : task.Oracle, tvDist (observe p (eval o.val q)) (genuineLearnerMemoryTranscriptLaw learner o) ≤
        (2 : ℝ) ^ (-η * b / 8) := by
  have h₁ : (2 : ℕ) ^ 1 ≤ 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hN₂ : 2 ≤ N := by simpa only [pow_one] using h₁.trans hN
  exact sourceLowDiscrepancy_memoryTranscript_tree learner η hη hη₂ hN₂ hg hwidth
    (sourceLogWidth_of_threshold (sourceSimulationScale_pos η hη hη₂) hN hwidth) hS hM

/-- E.24 with the entire bit transcript as the tree's actual output. -/
theorem theoremE24_bits {r : ℕ}
    (learner : task.RandomizedMachine M S r) (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hS : 1 ≤ S) (hM : M ≤ 2 * N * T * b) :
    ∃ (q : ℕ) (p : FinDist (BoundedOracleTree (Fin N) (Option (BoundedMemoryTranscriptBits M S)) q)),
      (q : ℝ) ≤ (34600 / η + 1) * ((M : ℝ) * S / ((T : ℝ) * b) + 1) ∧
      ∀ o : task.Oracle, tvDist (observe p (eval o.val q))
        (observe (genuineLearnerMemoryTranscriptLaw learner o) (Option.map (boundedMemoryTranscriptBitsEquiv M S)))
          ≤ (2 : ℝ) ^ (-η * b / 8) := by
  obtain ⟨q, p, hq, hp⟩ := theoremE24 learner η hη hη₂ hN hg hwidth hS hM
  let encode := Option.map (boundedMemoryTranscriptBitsEquiv M S)
  refine ⟨q, observe p (mapOutput encode q), hq, ?_⟩
  intro o
  rw [observe_comp_readout]
  have he : eval o.val q ∘ mapOutput encode q = encode ∘ eval o.val q :=
    funext fun t => eval_mapOutput encode o.val q t
  rw [he, ← observe_comp_readout]
  exact (observe_tv_contract _ _ encode).trans (hp o)

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
