import QuantumMachineLearning.QuantumParameterGeneration.PairPhysicalFeasibility

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration

example (l u : ℝ) (h : l ≤ u) :
    l ≤ pairZeroClamp l u ∧ pairZeroClamp l u ≤ u :=
  pairZeroClamp_mem l u h

example (l u x : ℝ) (h : l ≤ x ∧ x ≤ u) :
    min 0 x ≤ pairZeroClamp l u ∧ pairZeroClamp l u ≤ max 0 x :=
  pairZeroClamp_between l u x h

example : pairZeroClamp (-(1/2)) (1/2) = 0 := by norm_num [pairZeroClamp]
example : pairZeroClamp (1/4) (1/2) = 1/4 := by norm_num [pairZeroClamp]
example : pairZeroClamp (-(1/2)) (-(1/4)) = -(1/4) := by norm_num [pairZeroClamp]

example (la ra lb rb lc rc : ℝ)
    (ha : -(1/2 : ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1/2)
    (hb : -(1/2 : ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1/2)
    (hc : -(1/2 : ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1/2) :
    (pairPhysicalBox la ra lb rb lc rc).Nonempty ↔
      pairSpinAdmissible (pairZeroClamp la ra) (pairZeroClamp lb rb)
        (pairZeroClamp lc rc) :=
  pairPhysicalBox_nonempty_iff_witness la ra lb rb lc rc ha hb hc

-- The actual witness has no chosen point or caller-supplied feasibility proof.
example : pairPhysicalWitness? (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2) =
    some (0, 0, 0) := by
  norm_num [pairPhysicalWitness?, pairPhysicalWitness, pairZeroClamp, pairSpinAdmissible]

-- A line touching the physical boundary, with one zero probability atom.
example : pairPhysicalWitness? (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) =
    some (1/2, 1/2, 0) := by
  norm_num [pairPhysicalWitness?, pairPhysicalWitness, pairZeroClamp, pairSpinAdmissible]

example : ((1/2 : ℝ), 1/2, 0) ∈
    pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) :=
  pairPhysicalWitness?_sound _ _ _ _ _ _ _
    (by norm_num [pairPhysicalWitness?, pairPhysicalWitness, pairZeroClamp, pairSpinAdmissible])

example : ((1 + (1/2 : ℝ) + 1/2 + 0)/4,
    (1 + (1/2 : ℝ) - 1/2 - 0)/4,
    (1 - (1/2 : ℝ) + 1/2 - 0)/4,
    (1 - (1/2 : ℝ) - 1/2 + 0)/4) = (1/2, 1/4, 1/4, 0) := by norm_num

-- Ordered source endpoints can still describe an empty physical intersection.
example : pairPhysicalWitness? (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2)) =
    none := by
  norm_num [pairPhysicalWitness?, pairZeroClamp, pairSpinAdmissible]

example : ¬ (pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2))).Nonempty := by
  rw [pairPhysicalBox_nonempty_iff_witness]
  · norm_num [pairZeroClamp, pairSpinAdmissible]
  all_goals norm_num

example : pairPhysicalWitness? (1/2) (1/2) (-(1/2)) (-(1/2)) (1/2) (1/2) =
    none := by
  norm_num [pairPhysicalWitness?, pairZeroClamp, pairSpinAdmissible]

-- The check distinguishes an exact boundary from a one-grid-step violation.
example : pairPhysicalWitness? (1/2) (1/2) (1/2) (1/2) (-(1/65536)) (-(1/65536)) =
    none := by
  norm_num [pairPhysicalWitness?, pairZeroClamp, pairSpinAdmissible]

example : pairPhysicalWitness? (1/2) (1/2) (1/2) (1/2) 0 0 =
    some (1/2, 1/2, 0) := by
  norm_num [pairPhysicalWitness?, pairPhysicalWitness, pairZeroClamp, pairSpinAdmissible]

-- A nonuniform plane and mixed-sign interval box have concrete witnesses.
example : pairPhysicalWitness? (1/2) (1/2) 0 (1/2) (-(1/2)) 0 =
    some (1/2, 0, 0) := by
  norm_num [pairPhysicalWitness?, pairPhysicalWitness, pairZeroClamp, pairSpinAdmissible]

example : pairPhysicalWitness? (1/4) (1/2) (-(1/2)) (-(1/4)) (-(1/2)) (1/2) =
    some (1/4, -(1/4), 0) := by
  norm_num [pairPhysicalWitness?, pairPhysicalWitness, pairZeroClamp, pairSpinAdmissible]

example : pairPhysicalWitness? (1/4) 0 0 0 0 0 = none := by
  norm_num [pairPhysicalWitness?]

-- The source half-cube restriction is logically necessary, not decorative.
example : (pairPhysicalBox 1 1 1 1 0 1).Nonempty := by
  exact ⟨(1, 1, 1), by norm_num [pairPhysicalBox, pairSpinAdmissible]⟩

example : ¬ pairSpinAdmissible (pairZeroClamp 1 1) (pairZeroClamp 1 1)
    (pairZeroClamp 0 1) := by
  norm_num [pairZeroClamp, pairSpinAdmissible]

example : pairPhysicalWitness? 1 1 1 1 0 1 = none := by
  norm_num [pairPhysicalWitness?]

example (la ra lb rb lc rc : ℝ) (x : ℝ × ℝ × ℝ)
    (h : pairPhysicalWitness? la ra lb rb lc rc = some x) :
    x ∈ pairPhysicalBox la ra lb rb lc rc :=
  pairPhysicalWitness?_sound la ra lb rb lc rc x h

#print axioms pairZeroClamp_between
#print axioms pairSpinAdmissible_shrink_first
#print axioms pairSpinAdmissible_shrink_second
#print axioms pairSpinAdmissible_shrink_third
#print axioms pairPhysicalWitness_of_mem
#print axioms pairPhysicalBox_nonempty_iff_witness
#print axioms pairPhysicalWitness?_sound
#print axioms pairPhysicalWitness?_eq_none

end Qatlib.QuantumParameterGeneration
