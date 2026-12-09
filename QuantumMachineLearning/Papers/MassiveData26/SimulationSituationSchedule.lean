module

public import QuantumMachineLearning.Papers.MassiveData26.SimulationFixedIdealModel
import Mathlib.Data.List.Sort
import Mathlib.Data.List.SplitBy

/-!

# Situation segments of the NOPE data record

The situation word determines the maximal runs of constant situation
used by E.24. Their concatenation is the original sequence of layers.
A new run requires an increase of the original block index.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

public section

namespace NOPE

variable {N T b M : ℕ} {task : NOPE N T b}

/-- The native condition for two adjacent input layers to share a situation. -/
private def sameSituation (α : Fin M → Bool) (a d : Fin M) : Bool := α a == α d

/-- The actual maximal situation runs, in the learner's input order. -/
def situationRuns (α : Fin M → Bool) : List (List (Fin M)) :=
  (List.finRange M).splitBy (sameSituation α)

/-- The situation used by a run. An empty run is only needed when the
entire input is empty, where its value is immaterial. -/
private def runSituation (α : Fin M → Bool) (run : List (Fin M)) : Bool :=
  (run.head?.map α).getD false

/-- Every run produced by splitting at situation changes is constant. -/
private theorem const_of_sameSituation_chain {α : Fin M → Bool} {run : List (Fin M)}
    (h : run.IsChain (fun a d => sameSituation α a d)) :
    ∀ i ∈ run, α i = runSituation α run := by
  induction run with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp [runSituation]
    | cons d tail =>
      obtain ⟨had, htail⟩ := List.isChain_cons_cons.mp h
      have he : α a = α d := beq_iff_eq.mp had
      intro i hi
      rcases List.mem_cons.mp hi with hia | hi
      · subst i
        rfl
      · exact (ih htail i hi).trans he.symm

/-- A certified choice of split, including the final unchanged-situation
segment and the first situation of a given record. -/
structure FixedSituationSchedule (α : Fin M → Bool) where
  segments : List (List (Fin M))
  last : List (Fin M)
  first : Bool
  respects : SegmentsRespect α last segments first
  order : segments.flatten ++ last = List.finRange M

/-- The split into nonterminal runs and a last run preserves the
alternating situation requirement, including when the input is empty. -/
private theorem respects_of_runs (α : Fin M → Bool) (runs : List (List (Fin M)))
    (hhom : ∀ run ∈ runs, ∀ i ∈ run, α i = runSituation α run)
    (hchain : runs.IsChain (fun a d => ∃ ha hd,
      sameSituation α (a.getLast ha) (d.head hd) = false)) :
    SegmentsRespect α (runs.getLastD []) runs.dropLast (runSituation α (runs.headD [])) := by
  induction runs with
  | nil =>
    intro i hi
    exact (List.not_mem_nil hi).elim
  | cons a rest ih =>
    cases rest with
    | nil => exact hhom a (List.mem_cons_self ..)
    | cons d tail =>
      obtain ⟨⟨ha, hd, hdiff⟩, htail⟩ := List.isChain_cons_cons.mp hchain
      have hhead := hhom d (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ (List.head_mem hd)
      have hlast := hhom a (List.mem_cons_self ..) _ (List.getLast_mem ha)
      have hne : runSituation α d ≠ runSituation α a := by
        intro he
        have hab : α (a.getLast ha) = α (d.head hd) := hlast.trans (he.symm.trans hhead.symm)
        have ht : sameSituation α (a.getLast ha) (d.head hd) = true := beq_iff_eq.mpr hab
        rw [ht] at hdiff
        contradiction
      have hre := ih (fun run hr => hhom run (List.mem_cons_of_mem _ hr)) htail
      change SegmentsRespect α ((a :: d :: tail).getLastD [])
        (a :: (d :: tail).dropLast) (runSituation α a)
      have hEnd : (a :: d :: tail).getLastD [] = (d :: tail).getLastD [] := by
        simp only [List.getLastD_eq_getLast?]
        rfl
      rw [hEnd]
      exact ⟨hhom a (List.mem_cons_self ..), (Bool.eq_not_of_ne hne) ▸ hre⟩

/-- The deterministic Algorithm 3 schedule obtained from the actual
situation word, preserving all input layers in their original order. -/
def fixedSituationSchedule (α : Fin M → Bool) : FixedSituationSchedule α where
  segments := (situationRuns α).dropLast
  last := (situationRuns α).getLastD []
  first := runSituation α ((situationRuns α).headD [])
  respects := respects_of_runs α (situationRuns α)
    (fun _ h => const_of_sameSituation_chain (List.isChain_of_mem_splitBy h))
    (List.isChain_getLast_head_splitBy (sameSituation α) (List.finRange M))
  order := by
    let runs := situationRuns α
    have hf : runs.flatten = List.finRange M := List.flatten_splitBy (sameSituation α) (List.finRange M)
    change runs.dropLast.flatten ++ runs.getLastD [] = _
    by_cases hn : runs = []
    · simpa [hn] using hf
    · have he : runs.dropLast ++ [runs.getLastD []] = runs := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn]
        exact List.dropLast_append_getLast hn
      have hf' := congrArg List.flatten he
      simpa only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using hf'.trans hf

/-- Each absent match in the split loop consumes at least one increase
of a monotone block index. -/
private theorem splitByLoop_length_add_key_le {A : Type} (r : A → A → Bool) (key : A → ℕ)
    (hmatch : ∀ a d, key a = key d → r a d = true) (B : ℕ) (l : List A)
    (a : A) (g : List A) (gs : List (List A))
    (hchain : (a :: l).IsChain (fun x y => key x ≤ key y))
    (hB : ∀ x, key x < B) :
    (List.splitBy.loop r l a g gs).length + key a ≤ B + gs.length := by
  induction l generalizing a g gs with
  | nil =>
    simp only [List.splitBy.loop, List.reverse_cons, List.length_append, List.length_reverse,
      List.length_singleton]
    have := hB a
    omega
  | cons d rest ih =>
    obtain ⟨hle, ht⟩ := List.isChain_cons_cons.mp hchain
    rw [List.splitBy.loop]
    split
    · have hh := ih d (a :: g) gs ht
      omega
    · rename_i hdiff
      have hne : key a ≠ key d := fun he => Bool.false_ne_true (hdiff.symm.trans (hmatch a d he))
      have hh := ih d [] ((a :: g).reverse :: gs) ht
      simp only [List.length_cons] at hh
      omega

/-- With the model's block-constant situation word, the number of maximal
runs is at most the number of available time blocks. -/
theorem situationRuns_length_le_blocks (α : task.BlockSituation M) {B : ℕ}
    (hM : M ≤ B * T) : (situationRuns α.val).length ≤ B := by
  let key (i : Fin M) := i.val / T
  have hchain : (List.finRange M).IsChain (fun i j => key i ≤ key j) :=
    ((List.sortedLT_finRange M).pairwise.imp
      (fun {i j} hij => Nat.div_le_div_right (show i.val ≤ j.val from hij.le))).isChain
  have hB (i : Fin M) : key i < B := (Nat.div_lt_iff_lt_mul task.Tpos).mpr (i.isLt.trans_le hM)
  have hmatch (i j : Fin M) (h : key i = key j) : sameSituation α.val i j = true :=
    beq_iff_eq.mpr (α.property i j h)
  unfold situationRuns
  generalize hl : List.finRange M = l at hchain ⊢
  cases l with
  | nil => simp
  | cons a rest =>
    have hh := splitByLoop_length_add_key_le (sameSituation α.val) key hmatch B rest a [] [] hchain hB
    change (List.splitBy.loop (sameSituation α.val) rest a [] []).length ≤ B
    simp only [List.length_nil, add_zero] at hh
    omega

/-- The number of segments including the terminal segment meets the
bound used in (477), also for the empty sample. -/
theorem fixedSituationSchedule_length_le (α : task.BlockSituation M)
    (hM : M ≤ (2 * N * b) * T) :
    (fixedSituationSchedule α.val).segments.length + 1 ≤ 2 * N * b := by
  have hB : 0 < 2 * N * b := Nat.mul_pos (Nat.mul_pos (by decide) task.Npos) task.bpos
  have h := situationRuns_length_le_blocks α hM
  change (situationRuns α.val).dropLast.length + 1 ≤ _
  rw [List.length_dropLast]
  omega

/-- The number of nonterminal segments is at most the integer quotient
of the sample count by the block length. This gives a uniform query cap. -/
theorem fixedSituationSchedule_nonterminal_le (α : task.BlockSituation M) :
    (fixedSituationSchedule α.val).segments.length ≤ M / T := by
  have hM : M ≤ (M / T + 1) * T :=
    ((Nat.div_lt_iff_lt_mul task.Tpos).mp (Nat.lt_succ_self _)).le
  have h : (situationRuns α.val).length ≤ M / T + 1 := situationRuns_length_le_blocks α hM
  change (situationRuns α.val).dropLast.length ≤ _
  rw [List.length_dropLast]
  exact (Nat.sub_le_sub_right h 1).trans_eq (Nat.add_sub_cancel _ _)

end NOPE
end
end QuantumMachineLearning.Papers.MassiveData26
