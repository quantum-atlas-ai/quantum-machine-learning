module

public import QuantumMachineLearning.QuantumParameterGeneration.PairDyadicPayload
public import QuantumMachineLearning.QuantumParameterGeneration.PairFinitePolicy

/-!
# Optional lawful prefix candidates and checked first-eligible policies

Missing candidates are skipped. Unrounded clipped intervals are checked before
outward grid rounding; rounded endpoints and physical nonemptiness are then
checked before the actual combined certificate becomes available. The policy
searches public positions in look-major order. Real comparison and physical
feasibility are mathematical, not a refinement of Python exception handling.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

noncomputable def pairUnroundedLower (mean radius : ℝ) : ℝ :=
  max (-(1/2:ℝ)) (mean-radius)

noncomputable def pairUnroundedUpper (mean radius : ℝ) : ℝ :=
  min (1/2:ℝ) (mean+radius)

/-- Endpoint checks made before a source-half-cube physical certificate. -/
def pairEligibleBoxBounds {ι : Type*} (l u : Fin 3 → ι → ℝ) : Prop :=
  ∀ k i, -(1/2:ℝ) ≤ l k i ∧ l k i ≤ u k i ∧ u k i ≤ (1/2:ℝ)

def pairEligiblePhysical {ι : Type*} (l u : Fin 3 → ι → ℝ) : Prop :=
  ∀ i, (pairPhysicalBox (l 0 i) (u 0 i) (l 1 i) (u 1 i) (l 2 i) (u 2 i)).Nonempty

/-- No number is returned for an invalid or physically empty box. -/
noncomputable def pairCheckedCombined {ι : Type*} [Fintype ι]
    (l u f : Fin 3 → ι → ℝ) : Option ℝ :=
  if pairEligibleBoxBounds l u ∧ pairEligiblePhysical l u then
    some (pairCombinedBound (l 0) (u 0) (l 1) (u 1) (l 2) (u 2) (f 0) (f 1) (f 2))
  else none

theorem pairCheckedCombined_eq_some {ι : Type*} [Fintype ι]
    (l u f : Fin 3 → ι → ℝ) (q : ℝ) :
    pairCheckedCombined l u f = some q ↔
      pairEligibleBoxBounds l u ∧ pairEligiblePhysical l u ∧
        pairCombinedBound (l 0) (u 0) (l 1) (u 1) (l 2) (u 2) (f 0) (f 1) (f 2) = q := by
  by_cases h : pairEligibleBoxBounds l u ∧ pairEligiblePhysical l u
  · simp only [pairCheckedCombined, if_pos h, Option.some.injEq]
    exact ⟨fun hq => ⟨h.1,h.2,hq⟩, fun hq => hq.2.2⟩
  · simp only [pairCheckedCombined, if_neg h, reduceCtorEq, false_iff]
    exact fun hq => h ⟨hq.1,hq.2.1⟩

theorem pairCheckedCombined_eq_none {ι : Type*} [Fintype ι]
    (l u f : Fin 3 → ι → ℝ) :
    pairCheckedCombined l u f = none ↔
      ¬(pairEligibleBoxBounds l u ∧ pairEligiblePhysical l u) := by
  by_cases h : pairEligibleBoxBounds l u ∧ pairEligiblePhysical l u <;>
    simp [pairCheckedCombined, h]

theorem pairCheckedCombined_none_of_inverted {ι : Type*} [Fintype ι]
    (l u f : Fin 3 → ι → ℝ) (k : Fin 3) (i : ι) (h : u k i < l k i) :
    pairCheckedCombined l u f = none := by
  apply (pairCheckedCombined_eq_none l u f).mpr
  intro hv
  exact (not_le_of_gt h) ((hv.1 k i).2.1)

theorem pairCheckedCombined_none_of_empty {ι : Type*} [Fintype ι]
    (l u f : Fin 3 → ι → ℝ) (i : ι)
    (h : ¬(pairPhysicalBox (l 0 i) (u 0 i) (l 1 i) (u 1 i) (l 2 i) (u 2 i)).Nonempty) :
    pairCheckedCombined l u f = none := by
  apply (pairCheckedCombined_eq_none l u f).mpr
  intro hv
  exact h (hv.2 i)

/-- A missing candidate is an ordinary optional value, not an execution error. -/
abbrev PairOptionalPrefixRows (X ι : Type*) (m : ℕ) :=
  (t : Option (Fin 15)) → (Fin (pairLookSampleSize t) → X) →
    Fin m → Option (ι → PairDyadicRow)

def pairEligibleRowsAt {X ι : Type*} {m : ℕ} (rows : PairOptionalPrefixRows X ι m)
    (ω : ℕ → X) (t : Option (Fin 15)) (j : Fin m) : Option (ι → PairDyadicRow) :=
  rows t (pairRecordPrefix (pairLookSampleSize t) ω) j

-- The exposed total fit reduces through this private fallback row.
set_option backward.privateInPublic true in
private def eligibleDefaultRow : PairDyadicRow := ⟨1024,1024,1024,1024,by decide⟩

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Total arguments for the existing RMS interface; missing rows remain ineligible. -/
noncomputable def pairEligibleFits {X ι : Type*} {m : ℕ}
    (rows : PairOptionalPrefixRows X ι m) : PairPrefixFits X ι m :=
  fun t v j k i => pairDyadicMoment (((rows t v j).getD (fun _ => eligibleDefaultRow)) i) k

theorem pairEligibleFits_of_some {X ι : Type*} {m : ℕ}
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X) (t : Option (Fin 15))
    (j : Fin m) (q : ι → PairDyadicRow) (h : pairEligibleRowsAt rows ω t j = some q)
    (k : Fin 3) (i : ι) :
    pairPrefixFit (pairEligibleFits rows) k ω t j i = pairDyadicMoment (q i) k := by
  change rows t (pairRecordPrefix (pairLookSampleSize t) ω) j = some q at h
  simp only [pairPrefixFit, pairEligibleFits, h, Option.getD_some]

noncomputable def pairEligibleRawLower {X Y ι : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (ω : ℕ → X) :
    Option (Fin 15) → Fin 3 → ι → ℝ
  | none, _, _ => -(1/2:ℝ)
  | some t, k, i => pairUnroundedLower
      (pairSampleMean (pairRecordObservations e (fun z ω => ω z) k i)
        (pairPositiveSampleSize t) ω) (r t)

noncomputable def pairEligibleRawUpper {X Y ι : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (ω : ℕ → X) :
    Option (Fin 15) → Fin 3 → ι → ℝ
  | none, _, _ => (1/2:ℝ)
  | some t, k, i => pairUnroundedUpper
      (pairSampleMean (pairRecordObservations e (fun z ω => ω z) k i)
        (pairPositiveSampleSize t) ω) (r t)

def pairEligibleRawValid {X Y ι : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) : Prop :=
  ∀ k i, pairEligibleRawLower e r ω t k i ≤ pairEligibleRawUpper e r ω t k i

noncomputable def pairEligibleGridLower {X Y ι : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) : Fin 3 → ι → ℝ :=
  fun k => pairScheduledLower (pairRecordObservations e (fun z ω => ω z) k) r ω t

noncomputable def pairEligibleGridUpper {X Y ι : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) : Fin 3 → ι → ℝ :=
  fun k => pairScheduledUpper (pairRecordObservations e (fun z ω => ω z) k) r ω t

/-- Raw inversion, missing rows, endpoint validity, and physical feasibility are checked. -/
noncomputable def pairEligibleCertificate {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) : Option ℝ :=
  if pairEligibleRawValid e r ω t ∧ (pairEligibleRowsAt rows ω t j).isSome then
    pairCheckedCombined (pairEligibleGridLower e r ω t) (pairEligibleGridUpper e r ω t)
      (fun k => pairPrefixFit (pairEligibleFits rows) k ω t j)
  else none

theorem pairEligibleCertificate_eq_some {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (q : ℝ) :
    pairEligibleCertificate e r rows ω t j = some q ↔
      pairEligibleRawValid e r ω t ∧ (pairEligibleRowsAt rows ω t j).isSome ∧
      pairEligibleBoxBounds (pairEligibleGridLower e r ω t) (pairEligibleGridUpper e r ω t) ∧
      pairEligiblePhysical (pairEligibleGridLower e r ω t) (pairEligibleGridUpper e r ω t) ∧
      pairPrefixCombinedScore e r (pairEligibleFits rows) ω t j = q := by
  unfold pairEligibleCertificate
  by_cases h : pairEligibleRawValid e r ω t ∧ (pairEligibleRowsAt rows ω t j).isSome
  · rw [if_pos h, pairCheckedCombined_eq_some]
    exact ⟨fun hs => ⟨h.1,h.2,hs.1,hs.2.1,hs.2.2⟩,
      fun hs => ⟨hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2⟩⟩
  · rw [if_neg h]
    constructor
    · intro hc
      cases hc
    · intro hs
      exact (h ⟨hs.1,hs.2.1⟩).elim

theorem pairEligibleCertificate_eq_none {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) :
    pairEligibleCertificate e r rows ω t j = none ↔
      ¬(pairEligibleRawValid e r ω t ∧ (pairEligibleRowsAt rows ω t j).isSome ∧
        pairEligibleBoxBounds (pairEligibleGridLower e r ω t) (pairEligibleGridUpper e r ω t) ∧
        pairEligiblePhysical (pairEligibleGridLower e r ω t) (pairEligibleGridUpper e r ω t)) := by
  constructor
  · intro hn hv
    have hs := (pairEligibleCertificate_eq_some e r rows ω t j
      (pairPrefixCombinedScore e r (pairEligibleFits rows) ω t j)).mpr
        ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,rfl⟩
    rw [hn] at hs
    cases hs
  · intro hv
    cases hc : pairEligibleCertificate e r rows ω t j with
    | none => rfl
    | some q =>
      have hs := (pairEligibleCertificate_eq_some e r rows ω t j q).mp hc
      exact (hv ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1⟩).elim

theorem pairEligibleCertificate_none_of_missing {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (h : pairEligibleRowsAt rows ω t j = none) :
    pairEligibleCertificate e r rows ω t j = none := by
  apply (pairEligibleCertificate_eq_none e r rows ω t j).mpr
  rintro ⟨_,ha,_,_⟩
  simp [h] at ha

theorem pairEligibleCertificate_none_of_rawInverted {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (k : Fin 3) (i : ι)
    (h : pairEligibleRawUpper e r ω t k i < pairEligibleRawLower e r ω t k i) :
    pairEligibleCertificate e r rows ω t j = none := by
  apply (pairEligibleCertificate_eq_none e r rows ω t j).mpr
  intro hv
  exact (not_le_of_gt h) (hv.1 k i)

theorem pairEligibleCertificate_none_of_empty {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (i : ι)
    (h : ¬(pairPhysicalBox
      (pairEligibleGridLower e r ω t 0 i) (pairEligibleGridUpper e r ω t 0 i)
      (pairEligibleGridLower e r ω t 1 i) (pairEligibleGridUpper e r ω t 1 i)
      (pairEligibleGridLower e r ω t 2 i) (pairEligibleGridUpper e r ω t 2 i)).Nonempty) :
    pairEligibleCertificate e r rows ω t j = none := by
  apply (pairEligibleCertificate_eq_none e r rows ω t j).mpr
  intro hv
  exact h (hv.2.2.2 i)

def pairEligibleAt {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) : Prop :=
  ∃ q, pairEligibleCertificate e r rows ω t j = some q ∧ q ≤ η^2

noncomputable def pairEligiblePickIndex {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X) : Option (Fin (16*m)) :=
  pairFirstHit (fun i => pairEligibleAt e r rows η ω
    (pairPolicyCellEquiv m i).1 (pairPolicyCellEquiv m i).2)

noncomputable def pairEligiblePick {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X) :
    Option (Option (Fin 15) × Fin m) :=
  (pairEligiblePickIndex e r rows η ω).map (pairPolicyCellEquiv m)

theorem pairEligiblePick_eq_some {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) :
    pairEligiblePick e r rows η ω = some (t,j) ↔
      pairEligiblePickIndex e r rows η ω = some ((pairPolicyCellEquiv m).symm (t,j)) := by
  unfold pairEligiblePick
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,hi,he⟩
    have he' : i = (pairPolicyCellEquiv m).symm (t,j) :=
      (pairPolicyCellEquiv m).apply_eq_iff_eq_symm_apply.mp he
    simpa only [he'] using hi
  · intro hi
    exact ⟨_,hi,(pairPolicyCellEquiv m).apply_symm_apply (t,j)⟩

theorem pairEligiblePick_certificate {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (h : pairEligiblePick e r rows η ω = some (t,j)) :
    ∃ q, pairEligibleCertificate e r rows ω t j = some q ∧ q ≤ η^2 := by
  have hi := (pairEligiblePick_eq_some e r rows η ω t j).mp h
  have ha := ((pairFirstHit_eq_some _ _).mp hi).1
  simpa [pairEligibleAt, Equiv.apply_symm_apply] using ha

theorem pairEligiblePick_accepts {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (h : pairEligiblePick e r rows η ω = some (t,j)) :
    pairPrefixCombinedScore e r (pairEligibleFits rows) ω t j ≤ η^2 := by
  rcases pairEligiblePick_certificate e r rows η ω t j h with ⟨q,hq,hη⟩
  have hs := (pairEligibleCertificate_eq_some e r rows ω t j q).mp hq
  exact hs.2.2.2.2.trans_le hη

theorem pairEligiblePick_rows {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (h : pairEligiblePick e r rows η ω = some (t,j)) :
    ∃ q, pairEligibleRowsAt rows ω t j = some q := by
  rcases pairEligiblePick_certificate e r rows η ω t j h with ⟨q,hq,_⟩
  exact Option.isSome_iff_exists.mp
    ((pairEligibleCertificate_eq_some e r rows ω t j q).mp hq).2.1

theorem pairEligiblePick_payload_law {X Y ι : Type*}
    [Fintype X] [Fintype Y] [Nonempty Y] [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (h : pairEligiblePick e r rows η ω = some (t,j)) :
    ∃ q, pairEligibleRowsAt rows ω t j = some q ∧
      (∀ i, pairDyadicDecode (pairDyadicEncode (q i)) = some (q i)) ∧
      (∀ x, 0 ≤ pairRecordProb e
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) x) ∧
      (∑ x, pairRecordProb e
        (fun i => pairDyadicMoment (q i) 0) (fun i => pairDyadicMoment (q i) 1)
        (fun i => pairDyadicMoment (q i) 2) x) = 1 := by
  rcases pairEligiblePick_rows e r rows η ω t j h with ⟨q,hq⟩
  exact ⟨q,hq,fun i => pairDyadicDecode_encode (q i),pairDyadicRecordProb_is_law e q⟩

theorem pairEligiblePick_first {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (h : pairEligiblePick e r rows η ω = some (t,j))
    (i : Fin (16*m)) (hi : i < (pairPolicyCellEquiv m).symm (t,j)) :
    ¬pairEligibleAt e r rows η ω (pairPolicyCellEquiv m i).1 (pairPolicyCellEquiv m i).2 :=
  ((pairFirstHit_eq_some _ _).mp
    ((pairEligiblePick_eq_some e r rows η ω t j).mp h)).2 i hi

theorem pairEligiblePick_eq_none {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (ω : ℕ → X) :
    pairEligiblePick e r rows η ω = none ↔ ∀ t j, ¬pairEligibleAt e r rows η ω t j := by
  simp only [pairEligiblePick, Option.map_eq_none_iff, pairEligiblePickIndex,
    pairFirstHit_eq_none]
  constructor
  · intro h t j
    simpa only [Equiv.apply_symm_apply] using h ((pairPolicyCellEquiv m).symm (t,j))
  · intro h i
    exact h _ _

private theorem eligibleEndpoints_congr {X Y ι : Type*}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (t : Option (Fin 15))
    {ω ω' : ℕ → X} (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairEligibleRawLower e r ω t = pairEligibleRawLower e r ω' t ∧
    pairEligibleRawUpper e r ω t = pairEligibleRawUpper e r ω' t ∧
    pairEligibleGridLower e r ω t = pairEligibleGridLower e r ω' t ∧
    pairEligibleGridUpper e r ω t = pairEligibleGridUpper e r ω' t := by
  have hm (k : Fin 3) (i : ι) :
      pairSampleMean (pairRecordObservations e (fun z ω => ω z) k i)
        (pairLookSampleSize t) ω =
      pairSampleMean (pairRecordObservations e (fun z ω => ω z) k i)
        (pairLookSampleSize t) ω' := by
    unfold pairSampleMean
    congr 1
    apply Finset.sum_congr rfl
    intro z hz
    exact congrArg (pairRecordMoment e k i) (h z (Finset.mem_range.mp hz))
  constructor
  · funext k i
    cases t with
    | none => rfl
    | some t => exact congrArg (fun a => pairUnroundedLower a (r t)) (hm k i)
  constructor
  · funext k i
    cases t with
    | none => rfl
    | some t => exact congrArg (fun a => pairUnroundedUpper a (r t)) (hm k i)
  constructor
  · funext k i
    cases t with
    | none => rfl
    | some t => exact congrArg (fun a => pairSampleLowerGrid a (r t)) (hm k i)
  · funext k i
    cases t with
    | none => rfl
    | some t => exact congrArg (fun a => pairSampleUpperGrid a (r t)) (hm k i)

theorem pairEligibleCertificate_congr {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (t : Option (Fin 15)) (j : Fin m)
    {ω ω' : ℕ → X} (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairEligibleCertificate e r rows ω t j = pairEligibleCertificate e r rows ω' t j := by
  rcases eligibleEndpoints_congr e r t h with ⟨hrl,hru,hgl,hgu⟩
  have hrows : pairEligibleRowsAt rows ω t j = pairEligibleRowsAt rows ω' t j := by
    simp only [pairEligibleRowsAt, pairRecordPrefix_eq h]
  have hf : (fun k => pairPrefixFit (pairEligibleFits rows) k ω t j) =
      (fun k => pairPrefixFit (pairEligibleFits rows) k ω' t j) :=
    funext fun k => pairPrefixFit_congr (pairEligibleFits rows) k t j h
  unfold pairEligibleCertificate pairEligibleRawValid
  rw [hrl,hru,hrows,hgl,hgu,hf]

theorem pairEligiblePick_prefix {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (t : Option (Fin 15)) (j : Fin m)
    {ω ω' : ℕ → X} (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairEligiblePick e r rows η ω = some (t,j) ↔
      pairEligiblePick e r rows η ω' = some (t,j) := by
  rw [pairEligiblePick_eq_some, pairEligiblePick_eq_some]
  apply pairFirstHit_eq_some_congr
  intro k hki
  unfold pairEligibleAt
  rw [pairEligibleCertificate_congr e r rows _ _
    (fun z hz => h z (by
      have hm := pairPolicyCellSize_mono m hki
      simp only [Equiv.apply_symm_apply] at hm
      exact hz.trans_le hm))]

theorem pairEligiblePick_congr_cap {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) {ω ω' : ℕ → X}
    (h : ∀ z < 2^19, ω z = ω' z) :
    pairEligiblePick e r rows η ω = pairEligiblePick e r rows η ω' := by
  apply Option.ext
  rintro ⟨t,j⟩
  exact pairEligiblePick_prefix e r rows η t j
    (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))

theorem measurableSet_pairEligiblePick_eq_some {X Y ι : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] {m : ℕ} (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (t : Option (Fin 15)) (j : Fin m) :
    MeasurableSet {ω | pairEligiblePick e r rows η ω = some (t,j)} :=
  measurableSet_of_pairPrefix (pairLookSampleSize t) _
    (fun _ _ h => pairEligiblePick_prefix e r rows η t j h)

def pairEligibleBadReturn {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) : Set (ℕ → X) :=
  pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2)
    (pairPrefixFit (pairEligibleFits rows) 0) (pairPrefixFit (pairEligibleFits rows) 1)
    (pairPrefixFit (pairEligibleFits rows) 2) (pairEligiblePick e r rows η) η

theorem measurableSet_pairEligibleBadReturn {X Y ι : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Fintype ι] {m : ℕ} (e : X ≃ (ι → Bool × Bool) × Y)
    (θ : Fin 3 → ι → ℝ) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) :
    MeasurableSet (pairEligibleBadReturn e θ r rows η) := by
  apply measurableSet_of_pairPrefix (2^19)
  intro ω ω' h
  have hp := pairEligiblePick_congr_cap e r rows η h
  have hf (k : Fin 3) (t : Option (Fin 15)) (j : Fin m) :
      pairPrefixFit (pairEligibleFits rows) k ω t j =
        pairPrefixFit (pairEligibleFits rows) k ω' t j :=
    pairPrefixFit_congr (pairEligibleFits rows) k t j
      (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))
  simp only [pairEligibleBadReturn, pairAdaptiveBadReturn, Set.mem_setOf_eq, hp, hf]

/-- The actual optional-row policy supplies both availability and acceptance. -/
theorem measure_pairEligibleBadReturn_le {X Y ι : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (rows : PairOptionalPrefixRows X ι m) (η : ℝ) (hη : 0 ≤ η) :
    (pairRecordIID e θ hp) (pairEligibleBadReturn e θ r rows η) ≤ (1/40:ℝ≥0∞) :=
  measure_pairRecordIIDBadReturn_le_combined e θ hp hθ r hr
    (pairPrefixFit (pairEligibleFits rows) 0) (pairPrefixFit (pairEligibleFits rows) 1)
    (pairPrefixFit (pairEligibleFits rows) 2) (pairEligiblePick e r rows η) η hη
    (fun ω t j h => pairEligiblePick_accepts e r rows η ω t j h)

/-- A single look preserves an explicit evaluation error; ordinary absence stays ok none.
This adapter does not identify a particular Python exception with the supplied error. -/
noncomputable def pairEligibleEvaluate {ε X Y ι : Type*} [Fintype ι]
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (evaluated : Except ε (Option (ι → PairDyadicRow))) (ω : ℕ → X)
    (t : Option (Fin 15)) : Except ε (Option ℝ) :=
  match evaluated with
  | .error err => .error err
  | .ok none => .ok none
  | .ok (some q) =>
    if pairEligibleRawValid e r ω t then
      .ok (pairCheckedCombined (pairEligibleGridLower e r ω t) (pairEligibleGridUpper e r ω t)
        (fun k i => pairDyadicMoment (q i) k))
    else .ok none

theorem pairEligibleEvaluate_error {ε X Y ι : Type*} [Fintype ι]
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (err : ε)
    (ω : ℕ → X) (t : Option (Fin 15)) :
    pairEligibleEvaluate e r (.error err) ω t = .error err := rfl

theorem pairEligibleEvaluate_missing {ε X Y ι : Type*} [Fintype ι]
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (ω : ℕ → X) (t : Option (Fin 15)) :
    pairEligibleEvaluate (ε := ε) e r (.ok none) ω t = .ok none := rfl

theorem pairEligibleEvaluate_some_of_rows {ε X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (rows : PairOptionalPrefixRows X ι m) (ω : ℕ → X)
    (t : Option (Fin 15)) (j : Fin m) (q : ι → PairDyadicRow)
    (h : pairEligibleRowsAt rows ω t j = some q) :
    pairEligibleEvaluate (ε := ε) e r (.ok (some q)) ω t =
      .ok (pairEligibleCertificate e r rows ω t j) := by
  have hf : (fun k => pairPrefixFit (pairEligibleFits rows) k ω t j) =
      (fun k i => pairDyadicMoment (q i) k) :=
    funext fun k => funext fun i => pairEligibleFits_of_some rows ω t j q h k i
  unfold pairEligibleEvaluate pairEligibleCertificate
  rw [h]
  simp only [Option.isSome_some, and_true]
  rw [hf]
  split_ifs <;> rfl

end Qatlib.QuantumParameterGeneration
