module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEOrder

/-!

# Streaming programs on prefixes and with fixed exterior blocks

A stream can be extended by ignored samples at the original width. For the
hybrid reduction a single-block program can instead incorporate any fixed
prefix in its initial state and any fixed suffix into its final readout.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

namespace StreamingBranchingProgram

variable {X : Type} {M K S n τ : ℕ}

/-- Concatenate rows in the same order as the flattened time layers. -/
def concatenateBlocks (blocks : Fin M → Fin τ → X) : Fin (M * τ) → X := fun t =>
  let (i, j) : Fin M × Fin τ := finProdFinEquiv.symm t
  blocks i j

/-- Read the current block at its original time layers. -/
def runBlock (learner : StreamingBranchingProgram X (M * τ) S) (i : Fin M)
    (block : Fin τ → X) (state : BitString S) : BitString S :=
  (List.finRange τ).foldl (fun s j => learner.step (finProdFinEquiv (i, j)) s (block j)) state

private theorem foldl_eq_of_mem {State I : Type} (f g : State → I → State)
    (indices : List I) (h : ∀ i ∈ indices, ∀ state, f state i = g state i) (init : State) :
    indices.foldl f init = indices.foldl g init := by
  induction indices generalizing init with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons, h i (List.mem_cons_self ..)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem i hj)) _

private theorem take_finRange_eq_map (h : M ≤ K) :
    (List.finRange K).take M = (List.finRange M).map (Fin.castLE h) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hleft hright
    apply Fin.ext
    simp

/-- Append ignored layers, preserving the original memory width. -/
def ignoreTail (learner : StreamingBranchingProgram X M S) (_h : M ≤ K) :
    StreamingBranchingProgram X K S where
  initial := learner.initial
  step i s z := if hi : i.val < M then learner.step ⟨i.val, hi⟩ s z else s
  answer := learner.answer

/-- The padded program returns the prediction on exactly the original prefix. -/
theorem ignoreTail_predict (learner : StreamingBranchingProgram X M S) (h : M ≤ K) (z : Fin K → X) :
    (learner.ignoreTail h).predict z = learner.predict (fun i => z (Fin.castLE h i)) := by
  unfold predict
  apply congrArg learner.answer
  let step (s : BitString S) (i : Fin K) := (learner.ignoreTail h).step i s (z i)
  change (List.finRange K).foldl step learner.initial = _
  rw [← List.take_append_drop M (List.finRange K), List.foldl_append]
  have htail (i : Fin K) (hi : i ∈ (List.finRange K).drop M) (s : BitString S) : step s i = s := by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hi
    have hn : ¬ ((List.finRange K).drop M)[j].val < M := by
      simp [List.getElem_drop]
    simp only [step, ignoreTail, dite_eq_right hn]
  have hkeep (xs : List (Fin K)) (s : BitString S) : xs.foldl (fun state _ => state) s = s := by
    induction xs with
    | nil => rfl
    | cons a tail ih => exact ih
  rw [foldl_eq_of_mem step (fun s _ => s) ((List.finRange K).drop M) htail, hkeep,
    take_finRange_eq_map h, List.foldl_map]
  apply congrArg (fun update => (List.finRange M).foldl update learner.initial)
  funext s i
  simp only [step, ignoreTail, Fin.val_castLE, dite_eq_left i.isLt]

/-- Run a fixed exterior block. The selected slot has no effect here, and can
therefore stay empty during construction of the prefix and suffix transitions. -/
def runExteriorBlock (learner : StreamingBranchingProgram X ((n + 1) * τ) S)
    (i : Fin (n + 1)) (rest : Fin n → Fin τ → X) (s : BitString S) (j : Fin (n + 1)) : BitString S :=
  (Fin.insertNth (α := fun _ => Option (Fin τ → X)) i none (fun u => some (rest u)) j).elim s
    (fun block => learner.runBlock j block s)

/-- Read only the selected block, hard-coding all other samples into the initial
state and final readout. The program has the same width as the full stream. -/
def restrictBlock (learner : StreamingBranchingProgram X ((n + 1) * τ) S)
    (i : Fin (n + 1)) (rest : Fin n → Fin τ → X) : StreamingBranchingProgram X τ S where
  initial := ((List.finRange (n + 1)).take i.val).foldl (learner.runExteriorBlock i rest) learner.initial
  step j := learner.step (finProdFinEquiv (i, j))
  answer s := learner.answer (((List.finRange (n + 1)).drop (i.val + 1)).foldl
    (learner.runExteriorBlock i rest) s)

private theorem runExteriorBlock_eq (learner : StreamingBranchingProgram X ((n + 1) * τ) S)
    (i : Fin (n + 1)) (rest : Fin n → Fin τ → X) (actual : Fin τ → X)
    (j : Fin (n + 1)) (hj : j ≠ i) (s : BitString S) :
    learner.runExteriorBlock i rest s j = learner.runBlock j (Fin.insertNth (α := fun _ => Fin τ → X) i actual rest j) s := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  simp [runExteriorBlock]

/-- On every selected block, the restricted program matches the full prediction
with those exact exterior samples. -/
theorem restrictBlock_predict (learner : StreamingBranchingProgram X ((n + 1) * τ) S)
    (i : Fin (n + 1)) (rest : Fin n → Fin τ → X) (actual : Fin τ → X) :
    (learner.restrictBlock i rest).predict actual =
      learner.predict (concatenateBlocks (Fin.insertNth (α := fun _ => Fin τ → X) i actual rest)) := by
  let slots := List.finRange (n + 1)
  let prior := slots.take i.val
  let later := slots.drop (i.val + 1)
  have hlen : i.val < slots.length := by simpa only [slots, List.length_finRange] using i.isLt
  have hsplit : prior ++ i :: later = slots := by
    have helem : slots[i.val] = i := by
      apply Fin.ext
      simp [slots]
    simpa only [prior, later, List.take_succ_eq_append_getElem hlen, helem, List.append_assoc,
      List.singleton_append] using List.take_append_drop (i.val + 1) slots
  have hn : (prior ++ i :: later).Nodup := by
    rw [hsplit]
    exact List.nodup_finRange (n + 1)
  rw [List.nodup_append, List.nodup_cons] at hn
  have hnotPrior : i ∉ prior := fun h => hn.2.2 i h _ (List.mem_cons_self ..) rfl
  have hnotLater : i ∉ later := hn.2.1.1
  let run (s : BitString S) (j : Fin (n + 1)) := learner.runBlock j (Fin.insertNth (α := fun _ => Fin τ → X) i actual rest j) s
  have hfold (xs : List (Fin (n + 1))) (hm : i ∉ xs) (s : BitString S) :
      xs.foldl (learner.runExteriorBlock i rest) s = xs.foldl run s :=
    foldl_eq_of_mem _ _ xs (fun j hj => runExteriorBlock_eq learner i rest actual j (fun he => hm (he ▸ hj))) s
  unfold predict
  rw [foldl_finRange_mul (m := n + 1) (n := τ)]
  simp only [concatenateBlocks, Equiv.symm_apply_apply]
  change learner.answer (later.foldl (learner.runExteriorBlock i rest)
    (learner.runBlock i actual (prior.foldl (learner.runExteriorBlock i rest) learner.initial))) =
    learner.answer (slots.foldl run learner.initial)
  rw [hfold prior hnotPrior, hfold later hnotLater, ← hsplit, List.foldl_append, List.foldl_cons]
  simp only [run, Fin.insertNth_apply_same]

end StreamingBranchingProgram
end
end
end QuantumMachineLearning.Papers.MassiveData26
