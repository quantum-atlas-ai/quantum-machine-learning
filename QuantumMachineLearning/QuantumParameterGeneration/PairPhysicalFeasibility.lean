module

public import QuantumMachineLearning.QuantumParameterGeneration.PairPhysicalConfidence

/-!
# A concrete feasibility witness for source pair boxes

Inside the source half cube, moving any one coordinate toward zero preserves
the four physical mass inequalities. Hence a rectangular source box intersects
the physical tetrahedron exactly when its coordinatewise nearest-to-zero point
is physical. The half-cube hypotheses are essential; fitted moments may range
over the larger cube and must not silently be used as source endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical

/-- The interval point closest to zero, provided the interval is ordered. -/
noncomputable def pairZeroClamp (l u : ℝ) : ℝ := max l (min u 0)

theorem pairZeroClamp_mem (l u : ℝ) (h : l ≤ u) :
    l ≤ pairZeroClamp l u ∧ pairZeroClamp l u ≤ u :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem pairZeroClamp_between (l u x : ℝ) (hx : l ≤ x ∧ x ≤ u) :
    min 0 x ≤ pairZeroClamp l u ∧ pairZeroClamp l u ≤ max 0 x := by
  constructor
  · calc
      min 0 x ≤ min 0 u := min_le_min le_rfl hx.2
      _ = min u 0 := min_comm _ _
      _ ≤ pairZeroClamp l u := le_max_right _ _
  · exact max_le (hx.1.trans (le_max_right _ _))
      ((min_le_right _ _).trans (le_max_left _ _))

theorem pairZeroClamp_half (l u : ℝ)
    (h : -(1 / 2 : ℝ) ≤ l ∧ l ≤ u ∧ u ≤ 1 / 2) :
    -(1 / 2 : ℝ) ≤ pairZeroClamp l u ∧ pairZeroClamp l u ≤ 1 / 2 :=
  ⟨h.1.trans (pairZeroClamp_mem l u h.2.1).1,
    (pairZeroClamp_mem l u h.2.1).2.trans h.2.2⟩

/-- Holding two half-bounded coordinates fixed, the first can move toward zero. -/
theorem pairSpinAdmissible_shrink_first (a b c a' : ℝ)
    (h : pairSpinAdmissible a b c)
    (hb : -(1 / 2 : ℝ) ≤ b ∧ b ≤ 1 / 2)
    (hc : -(1 / 2 : ℝ) ≤ c ∧ c ≤ 1 / 2)
    (ha' : min 0 a ≤ a' ∧ a' ≤ max 0 a) :
    pairSpinAdmissible a' b c := by
  rcases h with ⟨h₀, h₁, h₂, h₃⟩
  rcases le_total 0 a with ha | ha
  · simp only [min_eq_left ha, max_eq_right ha] at ha'
    unfold pairSpinAdmissible
    exact ⟨by linarith [hb.1, hc.1, ha'.1],
      by linarith [hb.2, hc.2, ha'.1],
      by linarith [ha'.2], by linarith [ha'.2]⟩
  · simp only [min_eq_right ha, max_eq_left ha] at ha'
    unfold pairSpinAdmissible
    exact ⟨by linarith [ha'.1], by linarith [ha'.1],
      by linarith [hb.1, hc.2, ha'.2],
      by linarith [hb.2, hc.1, ha'.2]⟩

theorem pairSpinAdmissible_shrink_second (a b c b' : ℝ)
    (h : pairSpinAdmissible a b c)
    (ha : -(1 / 2 : ℝ) ≤ a ∧ a ≤ 1 / 2)
    (hc : -(1 / 2 : ℝ) ≤ c ∧ c ≤ 1 / 2)
    (hb' : min 0 b ≤ b' ∧ b' ≤ max 0 b) :
    pairSpinAdmissible a b' c := by
  have hswap : pairSpinAdmissible b a c := by
    rcases h with ⟨h₀, h₁, h₂, h₃⟩
    unfold pairSpinAdmissible
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases pairSpinAdmissible_shrink_first b a c b' hswap ha hc hb' with
    ⟨h₀, h₁, h₂, h₃⟩
  unfold pairSpinAdmissible
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem pairSpinAdmissible_shrink_third (a b c c' : ℝ)
    (h : pairSpinAdmissible a b c)
    (ha : -(1 / 2 : ℝ) ≤ a ∧ a ≤ 1 / 2)
    (hb : -(1 / 2 : ℝ) ≤ b ∧ b ≤ 1 / 2)
    (hc' : min 0 c ≤ c' ∧ c' ≤ max 0 c) :
    pairSpinAdmissible a b c' := by
  have hswap : pairSpinAdmissible c b a := by
    rcases h with ⟨h₀, h₁, h₂, h₃⟩
    unfold pairSpinAdmissible
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases pairSpinAdmissible_shrink_first c b a c' hswap hb ha hc' with
    ⟨h₀, h₁, h₂, h₃⟩
  unfold pairSpinAdmissible
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A witness is determined by the six endpoints, with no existential choice. -/
noncomputable def pairPhysicalWitness (la ra lb rb lc rc : ℝ) : ℝ × ℝ × ℝ :=
  (pairZeroClamp la ra, pairZeroClamp lb rb, pairZeroClamp lc rc)

theorem pairPhysicalWitness_of_mem (la ra lb rb lc rc : ℝ)
    (ha : -(1 / 2 : ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1 / 2)
    (hb : -(1 / 2 : ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1 / 2)
    (hc : -(1 / 2 : ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1 / 2)
    (x : ℝ × ℝ × ℝ) (hx : x ∈ pairPhysicalBox la ra lb rb lc rc) :
    pairPhysicalWitness la ra lb rb lc rc ∈ pairPhysicalBox la ra lb rb lc rc := by
  have hxb : -(1 / 2 : ℝ) ≤ x.2.1 ∧ x.2.1 ≤ 1 / 2 :=
    ⟨hb.1.trans hx.2.1.1, hx.2.1.2.trans hb.2.2⟩
  have hxc : -(1 / 2 : ℝ) ≤ x.2.2 ∧ x.2.2 ≤ 1 / 2 :=
    ⟨hc.1.trans hx.2.2.1.1, hx.2.2.1.2.trans hc.2.2⟩
  have h₁ := pairSpinAdmissible_shrink_first x.1 x.2.1 x.2.2
    (pairZeroClamp la ra) hx.2.2.2 hxb hxc (pairZeroClamp_between _ _ _ hx.1)
  have h₂ := pairSpinAdmissible_shrink_second (pairZeroClamp la ra) x.2.1 x.2.2
    (pairZeroClamp lb rb) h₁ (pairZeroClamp_half _ _ ha) hxc
    (pairZeroClamp_between _ _ _ hx.2.1)
  have h₃ := pairSpinAdmissible_shrink_third (pairZeroClamp la ra)
    (pairZeroClamp lb rb) x.2.2 (pairZeroClamp lc rc) h₂
    (pairZeroClamp_half _ _ ha) (pairZeroClamp_half _ _ hb)
    (pairZeroClamp_between _ _ _ hx.2.2.1)
  exact ⟨pairZeroClamp_mem _ _ ha.2.1, pairZeroClamp_mem _ _ hb.2.1,
    pairZeroClamp_mem _ _ hc.2.1, h₃⟩

/-- Four explicit mass checks at the nearest-to-zero point decide feasibility. -/
theorem pairPhysicalBox_nonempty_iff_witness (la ra lb rb lc rc : ℝ)
    (ha : -(1 / 2 : ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1 / 2)
    (hb : -(1 / 2 : ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1 / 2)
    (hc : -(1 / 2 : ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1 / 2) :
    (pairPhysicalBox la ra lb rb lc rc).Nonempty ↔
      pairSpinAdmissible (pairZeroClamp la ra) (pairZeroClamp lb rb)
        (pairZeroClamp lc rc) := by
  constructor
  · rintro ⟨x, hx⟩
    exact (pairPhysicalWitness_of_mem _ _ _ _ _ _ ha hb hc x hx).2.2.2
  · intro h
    exact ⟨pairPhysicalWitness la ra lb rb lc rc,
      pairZeroClamp_mem _ _ ha.2.1, pairZeroClamp_mem _ _ hb.2.1,
      pairZeroClamp_mem _ _ hc.2.1, h⟩

/-- Endpoint checks plus four scalar inequalities; no supremum or point search. -/
noncomputable def pairPhysicalWitness? (la ra lb rb lc rc : ℝ) :
    Option (ℝ × ℝ × ℝ) :=
  if -(1 / 2 : ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1 / 2 ∧
      -(1 / 2 : ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1 / 2 ∧
      -(1 / 2 : ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1 / 2 ∧
      pairSpinAdmissible (pairZeroClamp la ra) (pairZeroClamp lb rb)
        (pairZeroClamp lc rc) then
    some (pairPhysicalWitness la ra lb rb lc rc)
  else none

theorem pairPhysicalWitness?_eq_some (la ra lb rb lc rc : ℝ)
    (ha : -(1 / 2 : ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1 / 2)
    (hb : -(1 / 2 : ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1 / 2)
    (hc : -(1 / 2 : ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1 / 2) :
    pairPhysicalWitness? la ra lb rb lc rc =
        some (pairPhysicalWitness la ra lb rb lc rc) ↔
      (pairPhysicalBox la ra lb rb lc rc).Nonempty := by
  rw [pairPhysicalBox_nonempty_iff_witness _ _ _ _ _ _ ha hb hc]
  simp only [pairPhysicalWitness?, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2,
    hc.1, hc.2.1, hc.2.2, true_and]
  split_ifs <;> simp_all

theorem pairPhysicalWitness?_sound (la ra lb rb lc rc : ℝ) (x : ℝ × ℝ × ℝ)
    (h : pairPhysicalWitness? la ra lb rb lc rc = some x) :
    x ∈ pairPhysicalBox la ra lb rb lc rc := by
  unfold pairPhysicalWitness? at h
  split_ifs at h with hc
  · have hx : pairPhysicalWitness la ra lb rb lc rc = x := Option.some.inj h
    subst x
    exact ⟨pairZeroClamp_mem _ _ hc.2.1, pairZeroClamp_mem _ _ hc.2.2.2.2.1,
      pairZeroClamp_mem _ _ hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩

theorem pairPhysicalWitness?_eq_none (la ra lb rb lc rc : ℝ)
    (ha : -(1 / 2 : ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1 / 2)
    (hb : -(1 / 2 : ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1 / 2)
    (hc : -(1 / 2 : ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1 / 2) :
    pairPhysicalWitness? la ra lb rb lc rc = none ↔
      ¬ (pairPhysicalBox la ra lb rb lc rc).Nonempty := by
  rw [pairPhysicalBox_nonempty_iff_witness _ _ _ _ _ _ ha hb hc]
  simp only [pairPhysicalWitness?, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2,
    hc.1, hc.2.1, hc.2.2, true_and]
  split_ifs <;> simp_all

end Qatlib.QuantumParameterGeneration
