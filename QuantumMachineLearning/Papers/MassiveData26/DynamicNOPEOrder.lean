module

public import QuantumMachineLearning.Papers.MassiveData26.DistributionalSampleSpace
public import QuantumMachineLearning.Papers.MassiveData26.IndependentXor
public import Mathlib.Data.List.OfFn

/-!

# Random and round-robin streams in dynamic NOPE

A bank stores the independently drawn labelled NOPE streams. Every round reads
a block of N records from each copy in the ordered law and from one uniformly chosen
copy in the random law. A fixed seed selects the copy in each round and induces a
layer-specific branching program on the ordered stream.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist independentSampleLaw)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

/-- A length-indexed, one-pass branching program with `S` bits of memory. -/
structure StreamingBranchingProgram (X : Type) (M S : ℕ) where
  initial : BitString S
  step : Fin M → BitString S → X → BitString S
  answer : BitString S → Bool

namespace StreamingBranchingProgram

/-- Apply the layers in stream order and read the final state. -/
def predict {X : Type} {M S : ℕ} (program : StreamingBranchingProgram X M S) (z : Fin M → X) : Bool :=
  program.answer ((List.finRange M).foldl (fun state i => program.step i state (z i)) program.initial)

/-- Folding through row-major layers is equivalent to folding each row in order. -/
theorem foldl_finRange_mul {State : Type} {m n : ℕ}
    (step : State → Fin (m * n) → State) (start : State) :
    (List.finRange (m * n)).foldl step start =
      (List.finRange m).foldl (fun state i => (List.finRange n).foldl
        (fun current j => step current (finProdFinEquiv (i, j))) state) start := by
  have hindex : (List.finRange (m * n)) =
      ((List.finRange m).map fun i => (List.finRange n).map fun j =>
        finProdFinEquiv (i, j)).flatten := by
    rw [List.finRange, List.ofFn_mul]
    congr 1
    simp only [List.finRange, List.map_ofFn, Function.comp_def]
    congr 1
    funext i
    congr 1
    funext j
    apply Fin.ext
    change i.val * n + j.val = j.val + n * i.val
    ac_rfl
  rw [hindex, List.foldl_flatten, List.foldl_map]
  congr 1
  funext state i
  rw [List.foldl_map]

private theorem foldl_selected {State I : Type} [DecidableEq I] (select : I) (step : State → State)
    (indices : List I) (hnodup : indices.Nodup) (hmem : select ∈ indices) (start : State) :
    indices.foldl (fun state i => if i = select then step state else state) start = step start := by
  induction indices generalizing start with
  | nil => simp at hmem
  | cons i tail ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.foldl_cons]
    by_cases hi : i = select
    · subst i
      rw [ite_eq_left rfl]
      have hfilter : tail.filter (fun j => decide (j = select)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        simp only [decide_eq_true_eq]
        exact fun h => hnodup.1 (h ▸ hj)
      have hfold := List.foldl_filter (p := fun j => decide (j = select))
        (f := fun state _ => step state) (l := tail) (init := step start)
      simpa only [hfilter, List.foldl_nil, decide_eq_true_eq] using hfold.symm
    · rw [ite_eq_right hi]
      apply ih hnodup.2
      exact (List.mem_cons.mp hmem).resolve_left (Ne.symm hi)

/-- Read only the selected sub-block in each ordered round. The selection is fixed
before processing, so each layer knows whether to apply the original transition. -/
def selectRoundBlocks {X : Type} {A L N S : ℕ} (program : StreamingBranchingProgram X (A * N) S)
    (choose : Fin A → Fin L) : StreamingBranchingProgram X ((A * L) * N) S where
  initial := program.initial
  step t state sample :=
    let ((a, β), i) := (Prod.map finProdFinEquiv.symm id) (finProdFinEquiv.symm t)
    if β = choose a then program.step (finProdFinEquiv (a, i)) state sample else state
  answer := program.answer

/-- At each round, the discarded blocks act as the identity on the state. -/
theorem selectRoundBlocks_predict {X : Type} {A L N S : ℕ}
    (program : StreamingBranchingProgram X (A * N) S) (choose : Fin A → Fin L)
    (z : Fin ((A * L) * N) → X) :
    (program.selectRoundBlocks choose).predict z =
      program.predict (fun t =>
        let (a, i) := finProdFinEquiv.symm t
        z (finProdFinEquiv (finProdFinEquiv (a, choose a), i))) := by
  simp only [predict, selectRoundBlocks]
  congr 1
  rw [foldl_finRange_mul, foldl_finRange_mul, foldl_finRange_mul]
  congr 1
  funext state a
  trans (List.finRange L).foldl (fun current β => if β = choose a then
    (List.finRange N).foldl (fun mem i =>
      program.step (finProdFinEquiv (a, i)) mem (z (finProdFinEquiv (finProdFinEquiv (a, β), i)))) current
    else current) state
  · congr 1
    funext current β
    simp only [Equiv.symm_apply_apply, Prod.map_apply, id_eq]
    split
    · rfl
    · simp
  · simp only [Equiv.symm_apply_apply]
    let runSelected (current : BitString S) := (List.finRange N).foldl (fun mem i =>
      program.step (finProdFinEquiv (a, i)) mem
        (z (finProdFinEquiv (finProdFinEquiv (a, choose a), i)))) current
    calc
      _ = (List.finRange L).foldl (fun current β => if β = choose a then runSelected current else current) state := by
        congr 1
        funext current β
        split
        · rename_i h
          simp only [runSelected, h]
        · rfl
      _ = _ := foldl_selected (choose a) runSelected (List.finRange L)
        (List.nodup_finRange L) (List.mem_finRange _) state

end StreamingBranchingProgram

/-- A finite random tape, averaged independently of the incoming stream. -/
structure RandomizedStreamingProgram (X : Type) (M S : ℕ) (Seed : Type) [Fintype Seed] where
  seedLaw : FinDist Seed
  program : Seed → StreamingBranchingProgram X M S

namespace RandomizedStreamingProgram

/-- Average over both the labelled stream and the independent random tape. -/
def success {X Seed : Type} [Fintype X] [Fintype Seed] {M S : ℕ}
    (learner : RandomizedStreamingProgram X M S Seed)
    (input : FinDist (Bool × (Fin M → X))) : ℝ :=
  input.expect fun z => learner.seedLaw.expect fun s =>
    if (learner.program s).predict z.2 = z.1 then 1 else 0

end RandomizedStreamingProgram

namespace NOPE

variable {N b A L : ℕ} (task : NOPE N N b)

/-- One bank entry contains the hidden class and `A` blocks of `N` samples. -/
abbrev DynamicBank (A L : ℕ) := Fin L → Bool × (Fin (A * N) → task.Sample)

/-- The visible record includes the copy index following the original NOPE record. -/
abbrev DynamicSample (L : ℕ) := task.Sample × Fin L

/-- The genuine law of one copy, including its uniform class, class-conditioned
oracle and the NOPE encoding and samples. -/
def dynamicCopyLaw (p : Bool → FinDist task.Oracle) (A : ℕ) :
    FinDist (Bool × (Fin (A * N) → task.Sample)) :=
  finiteMixtureLaw (uniformLaw Bool) fun γ =>
    finiteMixtureLaw (p γ) fun o =>
      observe (task.dataLaw o (A * N)) fun draw => (γ, task.transcript draw)

/-- Draw the labelled copies independently, using the same copy law for each. -/
def dynamicBankLaw (p : Bool → FinDist task.Oracle) (A L : ℕ) : FinDist (task.DynamicBank A L) :=
  independentSampleLaw fun _ => task.dynamicCopyLaw p A

/-- The copy label changes only between consecutive blocks of length `N`. -/
def dynamicSelectedStream (bank : task.DynamicBank A L) (choose : Fin A → Fin L) :
    Fin (A * N) → task.DynamicSample L := fun t =>
  let (a, _) := finProdFinEquiv.symm t
  ((bank (choose a)).2 t, choose a)

/-- Round-robin order as in Eq. (506) of the source. -/
def dynamicOrderedStream (bank : task.DynamicBank A L) :
    Fin ((A * L) * N) → task.DynamicSample L := fun t =>
  let ((a, β), i) := (Prod.map finProdFinEquiv.symm id) (finProdFinEquiv.symm t)
  ((bank β).2 (finProdFinEquiv (a, i)), β)

/-- The random dynamic block together with its hidden XOR label. -/
def dynamicRandomBlockLaw (p : Bool → FinDist task.Oracle) (A L : ℕ) [Nonempty (Fin L)] :
    FinDist (Bool × (Fin (A * N) → task.DynamicSample L)) :=
  observe (conditionalPairLaw (task.dynamicBankLaw p A L) (fun _ => uniformLaw (Fin A → Fin L)))
    (fun z => (xorRecord (fun β => (z.1 β).1), task.dynamicSelectedStream z.1 z.2))

/-- The ordered dynamic block together with its hidden XOR label. -/
def dynamicOrderedBlockLaw (p : Bool → FinDist task.Oracle) (A L : ℕ) :
    FinDist (Bool × (Fin ((A * L) * N) → task.DynamicSample L)) :=
  observe (task.dynamicBankLaw p A L)
    (fun bank => (xorRecord (fun β => (bank β).1), task.dynamicOrderedStream bank))

/-- Fix the selector together with the original tape. All choices are independent
of the bank, and layer transitions are allowed to depend on the fixed tape. -/
def orderDynamicLearner {Seed : Type} [Fintype Seed] [Nonempty (Fin L)] {S : ℕ}
    (learner : RandomizedStreamingProgram (task.DynamicSample L) (A * N) S Seed) :
    RandomizedStreamingProgram (task.DynamicSample L) ((A * L) * N) S ((Fin A → Fin L) × Seed) where
  seedLaw := conditionalPairLaw (uniformLaw (Fin A → Fin L)) (fun _ => learner.seedLaw)
  program z := (learner.program z.2).selectRoundBlocks z.1

/-- Lemma E.30. The equality holds in the nonuniform branching-program model
at the original width, since the fixed selector is built into each layer. -/
theorem lemmaE30 {Seed : Type} [Fintype Seed] [Nonempty (Fin L)] {S : ℕ}
    (p : Bool → FinDist task.Oracle)
    (learner : RandomizedStreamingProgram (task.DynamicSample L) (A * N) S Seed) :
    (task.orderDynamicLearner learner).success (task.dynamicOrderedBlockLaw p A L) =
      learner.success (task.dynamicRandomBlockLaw p A L) := by
  simp only [RandomizedStreamingProgram.success, dynamicOrderedBlockLaw, dynamicRandomBlockLaw,
    orderDynamicLearner, observe_expect, conditionalPairLaw_expect,
    StreamingBranchingProgram.selectRoundBlocks_predict]
  have hvisible (bank : task.DynamicBank A L) (choose : Fin A → Fin L) :
      (fun t : Fin (A * N) =>
        let (a, i) := finProdFinEquiv.symm t
        task.dynamicOrderedStream bank (finProdFinEquiv (finProdFinEquiv (a, choose a), i))) =
      task.dynamicSelectedStream bank choose := by
    funext t
    rcases h : finProdFinEquiv.symm t with ⟨a, i⟩
    have ht := finProdFinEquiv.apply_symm_apply t
    rw [h] at ht
    simp only [dynamicSelectedStream, h, dynamicOrderedStream, Equiv.symm_apply_apply, Prod.map_apply, id_eq, ht]
  simp_rw [hvisible]

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
