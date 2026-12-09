module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEOrder
public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEBlackboard

/-!

# Ordered dynamic NOPE as a blackboard protocol

The next speaker processes its current block of N records from the previous
memory state and publishes the resulting state. The protocol uses one message of
S bits per block and implements the streaming decision on every input bank.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

namespace NOPE

variable {N b A L S : ℕ} (task : NOPE N N b)

/-- Run the layers belonging to one ordered length-`N` block on the
speaker's private samples. -/
def runOrderedBlock (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (block : Fin (A * L)) (state : BitString S) (input : Fin (A * N) → task.Sample) : BitString S :=
  let (a, β) : Fin A × Fin L := finProdFinEquiv.symm block
  (List.finRange N).foldl (fun current i =>
    learner.step (finProdFinEquiv (block, i)) current (input (finProdFinEquiv (a, i)), β)) state

/-- The communication protocol of E.31, with one `S`-bit message per block.
The message uses the private samples and the previous public memory. -/
def orderedBlackboard (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S) :
    BlackboardProtocol L (Bool × (Fin (A * N) → task.Sample)) (BitString S) where
  speaker n := ⟨n % L, Nat.mod_lt n hL⟩
  send n past input :=
    if h : n < A * L then task.runOrderedBlock learner ⟨n, h⟩ (past.headD learner.initial) input.2
    else past.headD learner.initial

private theorem orderedBlackboard_speaker (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (block : Fin (A * L)) :
    (task.orderedBlackboard hL learner).speaker block.val = (finProdFinEquiv.symm block).2 := by
  apply Fin.ext
  rfl

private theorem orderedBlackboard_headD (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (bank : task.DynamicBank A L) (j : ℕ) (hj : j ≤ A * L) :
    ((task.orderedBlackboard hL learner).transcript bank j).headD learner.initial =
      ((List.finRange (A * L)).take j).foldl (fun state block =>
        task.runOrderedBlock learner block state (bank (finProdFinEquiv.symm block).2).2) learner.initial := by
  induction j with
  | zero => rfl
  | succ n ih =>
    have hn : n < A * L := by omega
    have hlen : n < (List.finRange (A * L)).length := by simpa using hn
    simp only [BlackboardProtocol.transcript, List.headD_cons]
    rw [orderedBlackboard_speaker task hL learner ⟨n, hn⟩]
    simp only [orderedBlackboard, hn, dite_true]
    rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.getElem_finRange, ← ih (Nat.le_of_lt hn)]
    rfl

/-- The completed blackboard has exactly the same final answer as the
ordered learner on every bank. -/
theorem orderedBlackboard_predict (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (bank : task.DynamicBank A L) :
    learner.answer (((task.orderedBlackboard hL learner).transcript bank (A * L)).headD learner.initial) =
      learner.predict (task.dynamicOrderedStream bank) := by
  rw [orderedBlackboard_headD task hL learner bank (A * L) le_rfl]
  have htake : (List.finRange (A * L)).take (A * L) = List.finRange (A * L) :=
    List.take_of_length_le (by simp)
  rw [htake, StreamingBranchingProgram.predict,
    StreamingBranchingProgram.foldl_finRange_mul (m := A * L) (n := N)]
  apply congrArg learner.answer
  apply congrArg (fun step => (List.finRange (A * L)).foldl step learner.initial)
  funext state block
  rcases h : (finProdFinEquiv.symm block : Fin A × Fin L) with ⟨a, β⟩
  simp only [runOrderedBlock, dynamicOrderedStream, Equiv.symm_apply_apply, Prod.map_apply, id_eq, h]

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
