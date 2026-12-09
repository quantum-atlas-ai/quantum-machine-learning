module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEContinuationMemory

/-!

# Streaming execution of a single-player continuation

The nonuniform transitions execute the other players' public-message policy
between blocks. One tape slot is reserved for each ordered message. During
the selected player's block, that slot holds the original learner's current
state and becomes the public message at the end of the block.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

namespace NOPE

variable {N b A L S : ℕ} (task : NOPE N N b)

/-- Write a non-owner's message using just the written part of the tape. -/
def writeOtherMessage (other : ℕ → ℕ → List (BitString S) → BitString S)
    (tape : BlackboardMemory (A * L) S) (block : Fin (A * L)) : BlackboardMemory (A * L) S :=
  Function.update tape block (other (A * L - (block.val + 1)) block.val (BlackboardMemory.readPrefix tape block.val))

private theorem orderedSpeaker_row (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (a : Fin A) (i : Fin L) :
    (task.orderedBlackboard hL learner).speaker (finProdFinEquiv (a, i)).val = i := by
  change ((finProdFinEquiv.symm (finProdFinEquiv (a, i)) : Fin A × Fin L).2) = i
  rw [Equiv.symm_apply_apply]

/-- Apply the other public writes before the selected player's block, then start
the original learner in the state handed over by the previous public writer. -/
def prepareSoloBlock (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (a : Fin A) (tape : BlackboardMemory (A * L) S) : BlackboardMemory (A * L) S :=
  let prior := ((List.finRange L).take player.val).foldl
    (fun state i => writeOtherMessage other state (finProdFinEquiv (a, i))) tape
  let block := finProdFinEquiv (a, player)
  Function.update prior block ((BlackboardMemory.readPrefix prior block.val).headD learner.initial)

/-- After the selected player's block, supply the remaining public messages in this round. -/
def finishSoloBlock (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (a : Fin A) (tape : BlackboardMemory (A * L) S) : BlackboardMemory (A * L) S :=
  ((List.finRange L).drop (player.val + 1)).foldl
    (fun state i => writeOtherMessage other state (finProdFinEquiv (a, i))) tape

/-- Feed one genuine sample into the live message slot of the original program. -/
def soloInputStep (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (a : Fin A) (i : Fin N) (tape : BlackboardMemory (A * L) S)
    (sample : task.Sample) : BlackboardMemory (A * L) S :=
  let block := finProdFinEquiv (a, player)
  Function.update tape block (learner.step (finProdFinEquiv (block, i)) (tape block) (sample, player))

/-- One input layer on the message tape, including the other public writes at
the first and last samples of the selected block. -/
def soloTapeStep (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (index : Fin (A * N)) (tape : BlackboardMemory (A * L) S)
    (sample : task.Sample) : BlackboardMemory (A * L) S :=
  let (a, i) : Fin A × Fin N := finProdFinEquiv.symm index
  let ready := if i.val = 0 then task.prepareSoloBlock learner player other a tape else tape
  let current := task.soloInputStep learner player a i ready sample
  if i.val + 1 = N then finishSoloBlock player other a current else current

/-- The exact width of E.32 suffices to implement an arbitrary adaptive solo policy.
The sample at each layer belongs to the designated player. -/
def compileSoloContinuation (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S) (guess : List (BitString S) → Bool) :
    StreamingBranchingProgram task.Sample (A * N) ((A * L) * S) where
  initial := fun _ => false
  step index bits sample :=
    let e := BlackboardMemory.bitsEquiv (A * L) S
    e.symm (task.soloTapeStep learner player other index (e bits) sample)
  answer bits := guess (BlackboardMemory.readPrefix (BlackboardMemory.bitsEquiv (A * L) S bits) (A * L))

private theorem foldl_finRange_boundary {State : Type} {m : ℕ} (hm : 0 < m)
    (step : Fin m → State → State) (first last : State → State) (init : State) :
    (List.finRange m).foldl (fun state i =>
      let ready := if i.val = 0 then first state else state
      let current := step i ready
      if i.val + 1 = m then last current else current) init =
    last ((List.finRange m).foldl (fun state i => step i state) (first init)) := by
  let f (state : State) (i : Fin m) := step i state
  let g (state : State) (i : Fin m) :=
    let ready := if i.val = 0 then first state else state
    let current := step i ready
    if i.val + 1 = m then last current else current
  have hp (k : ℕ) (hk : k ≤ m) :
      ((List.finRange m).take k).foldl g init =
      if k = 0 then init else
        if k = m then last (((List.finRange m).take k).foldl f (first init))
        else ((List.finRange m).take k).foldl f (first init) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < m := by omega
      have hlen : k < (List.finRange m).length := by simpa using hk'
      have helem : (List.finRange m)[k] = (⟨k, hk'⟩ : Fin m) := by
        apply Fin.ext
        simp
      rw [List.take_succ_eq_append_getElem hlen, List.foldl_append, List.foldl_append, helem]
      simp only [List.foldl_cons, List.foldl_nil, ih hk'.le, g, f, Nat.succ_ne_zero, ite_false,
        Nat.ne_of_lt hk']
      by_cases hzero : k = 0
      · subst k
        simp
      · simp [hzero]
  simpa [List.take_of_length_le (by simp : (List.finRange m).length ≤ m), hm.ne'] using hp m le_rfl

private theorem foldl_eq_of_mem {State I : Type} (f g : State → I → State)
    (indices : List I) (h : ∀ i ∈ indices, ∀ state, f state i = g state i) (init : State) :
    indices.foldl f init = indices.foldl g init := by
  induction indices generalizing init with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons, h i (List.mem_cons_self ..)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj)) _

private theorem foldl_soloInputStep (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (a : Fin A) (input : Fin (A * N) → task.Sample)
    (indices : List (Fin N)) (tape : BlackboardMemory (A * L) S) (memory : BitString S) :
    indices.foldl (fun state i =>
      task.soloInputStep learner player a i state (input (finProdFinEquiv (a, i))))
      (Function.update tape (finProdFinEquiv (a, player)) memory) =
    Function.update tape (finProdFinEquiv (a, player))
      (indices.foldl (fun state i => learner.step
        (finProdFinEquiv (finProdFinEquiv (a, player), i)) state (input (finProdFinEquiv (a, i)), player)) memory) := by
  induction indices generalizing memory with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons, soloInputStep, Function.update_self, Function.update_idem]
    exact ih _

private theorem foldl_soloRound (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (input : Fin (A * N) → task.Sample) (a : Fin A) (tape : BlackboardMemory (A * L) S) :
    (List.finRange N).foldl (fun state i =>
      let ready := if i.val = 0 then task.prepareSoloBlock learner player other a state else state
      let current := task.soloInputStep learner player a i ready (input (finProdFinEquiv (a, i)))
      if i.val + 1 = N then finishSoloBlock player other a current else current) tape =
    (List.finRange L).foldl (fun state i =>
      task.updateSoloTape hL learner player other input state (finProdFinEquiv (a, i))) tape := by
  let slots := List.finRange L
  let prior := slots.take player.val
  let later := slots.drop (player.val + 1)
  have hlen : player.val < slots.length := by simp [slots]
  have hsplit : prior ++ player :: later = slots := by
    have helem : slots[player.val] = player := by
      apply Fin.ext
      simp [slots]
    simpa only [prior, later, List.take_succ_eq_append_getElem hlen, helem, List.append_assoc,
      List.singleton_append] using List.take_append_drop (player.val + 1) slots
  have hn : (prior ++ player :: later).Nodup := by
    rw [hsplit]
    exact List.nodup_finRange L
  rw [List.nodup_append, List.nodup_cons] at hn
  have hnotPrior : player ∉ prior := fun h => hn.2.2 player h _ (List.mem_cons_self ..) rfl
  have hnotLater : player ∉ later := hn.2.1.1
  let silent (state : BlackboardMemory (A * L) S) (i : Fin L) :=
    writeOtherMessage other state (finProdFinEquiv (a, i))
  let actual (state : BlackboardMemory (A * L) S) (i : Fin L) :=
    task.updateSoloTape hL learner player other input state (finProdFinEquiv (a, i))
  have hsilent (i : Fin L) (hi : i ≠ player) (state : BlackboardMemory (A * L) S) :
      actual state i = silent state i := by
    simp only [actual, silent, updateSoloTape, writeOtherMessage, orderedSpeaker_row task hL learner, hi, ite_false]
  have hfold (xs : List (Fin L)) (hm : player ∉ xs) (state : BlackboardMemory (A * L) S) :
      xs.foldl actual state = xs.foldl silent state :=
    foldl_eq_of_mem actual silent xs (fun i hi => hsilent i (fun h => hm (h ▸ hi))) state
  rw [foldl_finRange_boundary task.Npos
    (fun i state => task.soloInputStep learner player a i state (input (finProdFinEquiv (a, i))))
    (task.prepareSoloBlock learner player other a) (finishSoloBlock player other a) tape]
  change finishSoloBlock player other a _ = slots.foldl actual tape
  rw [← hsplit, List.foldl_append, List.foldl_cons, hfold prior hnotPrior, hfold later hnotLater]
  unfold prepareSoloBlock
  rw [foldl_soloInputStep task]
  apply congrArg (fun state => later.foldl silent state)
  simp only [actual, updateSoloTape, orderedSpeaker_row task hL learner]
  let block : Fin (A * L) := finProdFinEquiv (a, player)
  have hsend (board : List (BitString S)) :
      (task.orderedBlackboard hL learner).send block.val board (false, input) =
        task.runOrderedBlock learner block (board.headD learner.initial) input := by
    simp only [orderedBlackboard, dite_eq_left block.isLt]
  rw [hsend]
  have hdecode : (finProdFinEquiv.symm block : Fin A × Fin L) = (a, player) :=
    finProdFinEquiv.symm_apply_apply _
  simp only [runOrderedBlock, hdecode, ite_true]
  rfl

/-- A change of state coordinates commutes with the ordered run. -/
theorem foldl_decode_tape {State Bits I : Type} (e : Bits ≃ State)
    (step : State → I → State) (indices : List I) (bits : Bits) :
    e (indices.foldl (fun b i => e.symm (step (e b) i)) bits) =
      indices.foldl step (e bits) := by
  induction indices generalizing bits with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons, ih, Equiv.apply_symm_apply]

/-- The actual sample-at-a-time continuation compiler produces the public transcript
of the designated-player run, with no extra live memory beyond the message tape. -/
theorem compileSoloContinuation_predict (hL : 0 < L)
    (learner : StreamingBranchingProgram (task.DynamicSample L) ((A * L) * N) S)
    (player : Fin L) (other : ℕ → ℕ → List (BitString S) → BitString S)
    (guess : List (BitString S) → Bool) (input : Fin (A * N) → task.Sample) :
    (task.compileSoloContinuation learner player other guess).predict input =
      guess ((task.orderedBlackboard hL learner).soloBoard player other (false, input) (A * L) 0 []) := by
  let π := task.orderedBlackboard hL learner
  have hsolo : π.soloBoard player other (false, input) (A * L) 0 [] =
      π.soloPrefix player other (false, input) (A * L) (A * L) := by
    simpa only [Nat.zero_add, BlackboardProtocol.soloPrefix] using
      π.soloBoard_soloPrefix player other (false, input) (A * L) 0
  rw [hsolo, ← task.updateSoloTape_prefix hL learner player other input
    (BlackboardMemory.bitsEquiv (A * L) S (fun _ => false)) (A * L) le_rfl]
  unfold StreamingBranchingProgram.predict compileSoloContinuation
  simp only
  apply congrArg guess
  apply congrArg (fun tape => BlackboardMemory.readPrefix tape (A * L))
  rw [foldl_decode_tape (BlackboardMemory.bitsEquiv (A * L) S)
    (fun tape i => task.soloTapeStep learner player other i tape (input i)),
    StreamingBranchingProgram.foldl_finRange_mul (m := A) (n := N)]
  rw [List.take_of_length_le (by simp : (List.finRange (A * L)).length ≤ A * L),
    StreamingBranchingProgram.foldl_finRange_mul (m := A) (n := L)]
  apply congrArg (fun step => (List.finRange A).foldl step _)
  funext state a
  simp only [soloTapeStep, Equiv.symm_apply_apply]
  exact foldl_soloRound task hL learner player other input a state

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
