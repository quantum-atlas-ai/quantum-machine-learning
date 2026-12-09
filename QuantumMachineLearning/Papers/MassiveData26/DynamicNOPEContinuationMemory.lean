module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEProtocol
public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEContinuation
public import Mathlib.Data.List.FinRange

/-!

# The continuation's bounded blackboard memory

A tape with one slot per ordered block encodes the public messages of a
single-player continuation. After every completed block, its written prefix
replays the public transcript exactly. The same tape leaves the current block's
slot available for the partial memory of the original learner.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

/-- One `S`-bit message slot for every layer of the blackboard protocol. -/
abbrev BlackboardMemory (M S : ℕ) := Fin M → BitString S

namespace BlackboardMemory

/-- A rectangular tape of messages is equivalent to exactly `M*S` bits. -/
def bitsEquiv (M S : ℕ) : BitString (M * S) ≃ BlackboardMemory M S where
  toFun bits i j := bits (finProdFinEquiv (i, j))
  invFun tape k := tape (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv bits := by
    funext k
    exact congrArg bits (finProdFinEquiv.apply_symm_apply k)
  right_inv tape := by
    funext i j
    simp only [Equiv.symm_apply_apply]

/-- Read the written slots in reverse chronological order, as on the blackboard. -/
def readPrefix {M S : ℕ} (tape : BlackboardMemory M S) (n : ℕ) : List (BitString S) :=
  (((List.finRange M).take n).map tape).reverse

/-- Updating the next message slot does not change the existing prefix. -/
theorem prefix_update {M S : ℕ} (tape : BlackboardMemory M S) (i : Fin M) (msg : BitString S) :
    readPrefix (Function.update tape i msg) i.val = readPrefix tape i.val := by
  unfold readPrefix
  apply congrArg List.reverse
  apply List.map_congr_left
  intro j hj
  have hlt : j.val < i.val := by
    simpa only [List.idxOf_finRange] using (List.mem_take_iff_idxOf_lt (List.mem_finRange j)).mp hj
  exact Function.update_of_ne (fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)) msg tape

/-- Appending one public message creates exactly one newly visible slot. -/
theorem prefix_update_succ {M S : ℕ} (tape : BlackboardMemory M S) (i : Fin M) (msg : BitString S) :
    readPrefix (Function.update tape i msg) (i.val + 1) = msg :: readPrefix tape i.val := by
  have hi : i.val < (List.finRange M).length := by simp
  have helem : (List.finRange M)[i.val] = i := by
    apply Fin.ext
    simp
  calc
    _ = Function.update tape i msg i :: readPrefix (Function.update tape i msg) i.val := by
      rw [readPrefix, List.take_succ_eq_append_getElem hi, helem]
      simp [readPrefix]
    _ = _ := by rw [Function.update_self, prefix_update]

end BlackboardMemory

namespace BlackboardProtocol

variable {L : ℕ} {X Message : Type} (π : BlackboardProtocol L X Message)

/-- The single-player continuation viewed one completed message at a time.
The other-message policy receives the remaining budget of the whole run. -/
def soloPrefix (player : Fin L) (other : ℕ → ℕ → List Message → Message)
    (x : X) (total : ℕ) : ℕ → List Message
  | 0 => []
  | n + 1 =>
    let board := soloPrefix player other x total n
    let msg := if π.speaker n = player then π.send n board x else other (total - (n + 1)) n board
    msg :: board

/-- The forward view agrees with the actual continuation initialized at a prefix. -/
theorem soloBoard_soloPrefix (player : Fin L) (other : ℕ → ℕ → List Message → Message) (x : X)
    (r n : ℕ) :
    π.soloBoard player other x r n (π.soloPrefix player other x (n + r) n) =
      π.soloPrefix player other x (n + r) (n + r) := by
  induction r generalizing n with
  | zero => simp only [Nat.add_zero, soloBoard]
  | succ r ih =>
    have ht : n + (r + 1) = n + 1 + r := by omega
    rw [ht, soloBoard]
    have hsub : n + 1 + r - (n + 1) = r := by omega
    have hnext := ih (n + 1)
    rw [soloPrefix, hsub] at hnext
    exact hnext

end BlackboardProtocol

namespace NOPE

variable {N b A L S : ℕ} (task : NOPE N N b)

/-- Run one whole ordered block on the player's samples, or supply one
adaptive public message for another player, then store the new message. -/
def updateSoloTape (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (input : Fin (A * N) → task.Sample) (tape : BlackboardMemory (A * L) S) (block : Fin (A * L)) :
    BlackboardMemory (A * L) S :=
  let π := task.orderedBlackboard hL learner
  let board := BlackboardMemory.readPrefix tape block.val
  let msg := if π.speaker block.val = player then π.send block.val board (false, input)
    else other (A * L - (block.val + 1)) block.val board
  Function.update tape block msg

/-- The active tape prefix agrees with the exact single-player continuation after
each whole block, using just one slot per ordered block. -/
theorem updateSoloTape_prefix (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (input : Fin (A * N) → task.Sample) (init : BlackboardMemory (A * L) S)
    (j : ℕ) (hj : j ≤ A * L) :
    BlackboardMemory.readPrefix
      (((List.finRange (A * L)).take j).foldl (task.updateSoloTape hL learner player other input) init) j =
      (task.orderedBlackboard hL learner).soloPrefix player other (false, input) (A * L) j := by
  induction j with
  | zero => rfl
  | succ n ih =>
    have hn : n < A * L := by omega
    have hlen : n < (List.finRange (A * L)).length := by simpa using hn
    have helem : (List.finRange (A * L))[n] = (⟨n, hn⟩ : Fin (A * L)) := by
      apply Fin.ext
      simp
    rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, List.foldl_cons, List.foldl_nil, helem]
    simp only [updateSoloTape, BlackboardMemory.prefix_update_succ, ih (Nat.le_of_lt hn),
      BlackboardProtocol.soloPrefix]

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
