module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianPotential
import Mathlib.Tactic.FinCases

/-!

# A non-minimal order at equality in the depth bound

The classical Forrelation query analysis has three blocks of two marked
coordinates in this example. A leaf of the actual mismatch recursion reaches
all six sites in two steps, with no depth defect. The construction works for
either possible first mismatch selected by the recursion.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

/-- The two-coordinate supports of the three character blocks. -/
def tightLeafSupport : Fin 3 → Finset (Fin 4) := ![{0, 1}, {0, 2}, {0, 1}]

/-- The two initial links have different coordinates in their common block. -/
def tightLeafLinks (q : Fin 2) : ForrelationLinkChoice tightLeafSupport q :=
  Fin.cases (motive := fun j => ForrelationLinkChoice tightLeafSupport j)
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
    (fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨⟨2, by decide⟩, ⟨1, by decide⟩⟩) q

local notation "tightInitial" =>
  forrelationGaussianInitialProfile tightLeafSupport tightLeafLinks

private abbrev addRight : ForrelationGaussianStep 4 2 := .right 0 1 2
private abbrev addLeft : ForrelationGaussianStep 4 2 := .left 1 0 0

private theorem tightInitial_nonempty : Nonempty (ForrelationGaussianMismatch tightInitial) :=
  ⟨.right 0 1 2 (by decide) (by decide) (by decide)⟩

private theorem initial_tight_step (m : ForrelationGaussianMismatch tightInitial) :
    addRight ∈ m.steps tightLeafSupport ∨ addLeft ∈ m.steps tightLeafSupport := by
  cases m with
  | left q p a hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases a <;>
      first
      | exact False.elim ((by decide : ¬ _) hb)
      | exact False.elim ((by decide : ¬ _) hu)
      | exact False.elim ((by decide : ¬ _) hm)
      | exact Or.inr (of_decide_eq_true rfl)
  | right q p b hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases b <;>
      first
      | exact False.elim ((by decide : ¬ _) hb)
      | exact False.elim ((by decide : ¬ _) hu)
      | exact False.elim ((by decide : ¬ _) hm)
      | exact Or.inl (of_decide_eq_true rfl)

private theorem after_right_nonempty :
    Nonempty (ForrelationGaussianMismatch (addRight.apply tightInitial)) :=
  ⟨.left 1 0 0 (by decide) (by decide) (by decide)⟩

private theorem after_left_nonempty :
    Nonempty (ForrelationGaussianMismatch (addLeft.apply tightInitial)) :=
  ⟨.right 0 1 2 (by decide) (by decide) (by decide)⟩

private theorem left_after_right (m : ForrelationGaussianMismatch (addRight.apply tightInitial)) :
    addLeft ∈ m.steps tightLeafSupport := by
  cases m with
  | left q p a hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases a <;>
      first
      | exact False.elim ((by decide : ¬ _) hb)
      | exact False.elim ((by decide : ¬ _) hu)
      | exact False.elim ((by decide : ¬ _) hm)
      | exact of_decide_eq_true rfl
  | right q p b hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases b <;>
      first
      | exact False.elim ((by decide : ¬ _) hb)
      | exact False.elim ((by decide : ¬ _) hu)
      | exact False.elim ((by decide : ¬ _) hm)

private theorem right_after_left (m : ForrelationGaussianMismatch (addLeft.apply tightInitial)) :
    addRight ∈ m.steps tightLeafSupport := by
  cases m with
  | left q p a hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases a <;>
      first
      | exact False.elim ((by decide : ¬ _) hb)
      | exact False.elim ((by decide : ¬ _) hu)
      | exact False.elim ((by decide : ¬ _) hm)
  | right q p b hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases b <;>
      first
      | exact False.elim ((by decide : ¬ _) hb)
      | exact False.elim ((by decide : ¬ _) hu)
      | exact False.elim ((by decide : ¬ _) hm)
      | exact of_decide_eq_true rfl

private theorem tight_profile_order :
    addLeft.apply (addRight.apply tightInitial) =
      addRight.apply (addLeft.apply tightInitial) := by
  funext q c
  fin_cases q <;> cases c with
  | inl a => fin_cases a <;> rfl
  | inr a => fin_cases a <;> rfl

private theorem tight_terminal :
    ¬ Nonempty (ForrelationGaussianMismatch (addLeft.apply (addRight.apply tightInitial))) := by
  rintro ⟨m⟩
  cases m with
  | left q p a hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases a <;>
      first
      | exact (by decide : ¬ _) hb
      | exact (by decide : ¬ _) hu
      | exact (by decide : ¬ _) hm
  | right q p b hb hu hm =>
    fin_cases q <;> fin_cases p <;> fin_cases b <;>
      first
      | exact (by decide : ¬ _) hb
      | exact (by decide : ¬ _) hu
      | exact (by decide : ¬ _) hm

private theorem terminal_leaf (f : ForrelationGaussianProfile 4 2)
    (hf : ¬ Nonempty (ForrelationGaussianMismatch f)) (fuel : ℕ) :
    [] ∈ forrelationGaussianLeafPathsUpTo tightLeafSupport fuel f := by
  cases fuel
  · simp [forrelationGaussianLeafPathsUpTo]
  · simp [forrelationGaussianLeafPathsUpTo, hf]

private theorem prepend_tight_step {f : ForrelationGaussianProfile 4 2}
    (hf : Nonempty (ForrelationGaussianMismatch f)) {fuel : ℕ}
    {step : ForrelationGaussianStep 4 2} {tail : List (ForrelationGaussianStep 4 2)}
    (hs : step ∈ (Classical.choice hf).steps tightLeafSupport)
    (ht : tail ∈ forrelationGaussianLeafPathsUpTo tightLeafSupport fuel (step.apply f)) :
    step :: tail ∈ forrelationGaussianLeafPathsUpTo tightLeafSupport (fuel + 1) f := by
  rw [forrelationGaussianLeafPathsUpTo, dite_eq_left hf, Multiset.mem_bind]
  exact ⟨step, hs, Multiset.mem_map.mpr ⟨tail, ht, rfl⟩⟩

private theorem tight_defects :
    forrelationGaussianPathDefect tightInitial [addRight, addLeft] = 0 ∧
      forrelationGaussianPathDefect tightInitial [addLeft, addRight] = 0 := by
  have h₁ : ¬ (tightInitial).leftMark (0, 1) := by
    rintro ⟨q, hb, hm⟩
    fin_cases q <;> first | exact (by decide : ¬ _) hb | exact (by decide : ¬ _) hm
  have h₂ : ¬ (addRight.apply tightInitial).rightMark (2, 0) := by
    rintro ⟨q, hb, hm⟩
    fin_cases q <;> first | exact (by decide : ¬ _) hb | exact (by decide : ¬ _) hm
  have h₃ : ¬ (tightInitial).rightMark (2, 0) := by
    rintro ⟨q, hb, hm⟩
    fin_cases q <;> first | exact (by decide : ¬ _) hb | exact (by decide : ¬ _) hm
  have h₄ : ¬ (addLeft.apply tightInitial).leftMark (0, 1) := by
    rintro ⟨q, hb, hm⟩
    fin_cases q <;> first | exact (by decide : ¬ _) hb | exact (by decide : ¬ _) hm
  constructor
  · classical
    change (if (tightInitial).leftMark (0, 1) then 2 else 0) +
      ((if (addRight.apply tightInitial).rightMark (2, 0) then 2 else 0) + 0) = 0
    rw [ite_eq_right h₁, ite_eq_right h₂]
  · classical
    change (if (tightInitial).rightMark (2, 0) then 2 else 0) +
      ((if (addLeft.apply tightInitial).leftMark (0, 1) then 2 else 0) + 0) = 0
    rw [ite_eq_right h₃, ite_eq_right h₄]

/-- A leaf at total marked order six saturates the depth bound in the
three-block case. The bound counts two initial links followed by two steps. -/
theorem forrelation_gaussian_tight_leaf_witness :
    ∃ path ∈ forrelationGaussianLeafPaths tightLeafSupport tightInitial,
      path.length = 2 ∧ forrelationGaussianPathDefect tightInitial path = 0 ∧
      ∑ j, (forrelationGaussianMarkedBlock
        (forrelationGaussianPathProfile tightInitial path) j).card = 6 := by
  have hfuel : forrelationGaussianUnmarkedCount tightInitial = 12 := by decide
  have hcard (path : List (ForrelationGaussianStep 4 2))
      (hp : path ∈ forrelationGaussianLeafPaths tightLeafSupport tightInitial)
      (hlen : path.length = 2) (hd : forrelationGaussianPathDefect tightInitial path = 0) :
      ∑ j, (forrelationGaussianMarkedBlock
        (forrelationGaussianPathProfile tightInitial path) j).card = 6 := by
    have h := forrelation_gaussian_initial_leaf_defect_identity tightLeafSupport tightLeafLinks
      path hp
    change 3 * (2 + path.length) =
      2 * (∑ j, (forrelationGaussianMarkedBlock
        (forrelationGaussianPathProfile tightInitial path) j).card) +
        forrelationGaussianPathDefect tightInitial path at h
    rw [hlen, hd] at h
    omega
  rcases initial_tight_step (Classical.choice tightInitial_nonempty) with hs | hs
  · have hp : [addRight, addLeft] ∈ forrelationGaussianLeafPaths tightLeafSupport tightInitial := by
      rw [forrelationGaussianLeafPaths, hfuel]
      exact prepend_tight_step tightInitial_nonempty hs <|
        prepend_tight_step after_right_nonempty (left_after_right _) (terminal_leaf _ tight_terminal 10)
    exact ⟨_, hp, rfl, tight_defects.1, hcard _ hp rfl tight_defects.1⟩
  · have hp : [addLeft, addRight] ∈ forrelationGaussianLeafPaths tightLeafSupport tightInitial := by
      rw [forrelationGaussianLeafPaths, hfuel]
      apply prepend_tight_step tightInitial_nonempty hs
      apply prepend_tight_step after_left_nonempty (right_after_left _)
      rw [← tight_profile_order]
      exact terminal_leaf _ tight_terminal 10
    exact ⟨_, hp, rfl, tight_defects.2, hcard _ hp rfl tight_defects.2⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
