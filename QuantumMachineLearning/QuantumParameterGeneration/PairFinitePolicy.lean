module

public import QuantumMachineLearning.QuantumParameterGeneration.PairCertifiedSampling
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite first-certified policies with prefix inputs

A candidate is a function of the records available at its look. The policy
searches public candidate positions in look-major order and uses the actual
combined certificate. Real comparison is noncomputable; this is an operational
mathematical model, not a claim about the Python comparison or sorting program.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory

/-- The retained prefix contains exactly n complete records. -/
def pairRecordPrefix {X : Type*} (n : ℕ) (ω : ℕ → X) : Fin n → X :=
  fun j => ω j.val

theorem pairRecordPrefix_eq {X : Type*} {n : ℕ} {ω ω' : ℕ → X}
    (h : ∀ j < n, ω j = ω' j) : pairRecordPrefix n ω = pairRecordPrefix n ω' :=
  funext fun j => h j.val j.isLt

/-- An ordered candidate family cannot inspect records beyond its current look. -/
abbrev PairPrefixFits (X ι : Type*) (m : ℕ) :=
  (t : Option (Fin 15)) → (Fin (pairLookSampleSize t) → X) → Fin m → Fin 3 → ι → ℝ

def pairPrefixFit {X ι : Type*} {m : ℕ} (f : PairPrefixFits X ι m) (k : Fin 3)
    (ω : ℕ → X) (t : Option (Fin 15)) (j : Fin m) : ι → ℝ :=
  f t (pairRecordPrefix (pairLookSampleSize t) ω) j k

theorem pairPrefixFit_congr {X ι : Type*} {m : ℕ} (f : PairPrefixFits X ι m)
    (k : Fin 3) (t : Option (Fin 15)) (j : Fin m) {ω ω' : ℕ → X}
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairPrefixFit f k ω t j = pairPrefixFit f k ω' t j := by
  simp only [pairPrefixFit, pairRecordPrefix_eq h]

/-- Existing sixteen-look indexing: zero maps to none, positive indices to some. -/
def pairPolicyCellEquiv (m : ℕ) : Fin (16*m) ≃ Option (Fin 15) × Fin m :=
  finProdFinEquiv.symm.trans ((finSuccEquiv 15).prodCongr (Equiv.refl _))

theorem pairPolicyCellEquiv_zero (m : ℕ) (j : Fin m) :
    pairPolicyCellEquiv m (finProdFinEquiv ((0 : Fin 16), j)) = (none, j) := by
  simp [pairPolicyCellEquiv]

theorem pairPolicyCellEquiv_succ (m : ℕ) (t : Fin 15) (j : Fin m) :
    pairPolicyCellEquiv m (finProdFinEquiv (t.succ, j)) = (some t, j) := by
  simp [pairPolicyCellEquiv]

theorem pairPolicyLookSize_mono :
    Monotone (fun t : Fin 16 => pairLookSampleSize (finSuccEquiv 15 t)) := by
  intro i j hij
  cases i using Fin.cases with
  | zero => simp [pairLookSampleSize]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      simp only [finSuccEquiv_succ, pairLookSampleSize, pairPositiveSampleSize]
      exact Nat.pow_le_pow_right (by decide) (by simpa using hij)

theorem pairPolicyCellSize_mono (m : ℕ) :
    Monotone (fun i : Fin (16*m) => pairLookSampleSize (pairPolicyCellEquiv m i).1) := by
  intro i j hij
  apply pairPolicyLookSize_mono
  change i.val / m ≤ j.val / m
  exact Nat.div_le_div_right (show i.val ≤ j.val from hij)

/-- A finite ordered search; none means every public position fails its check. -/
noncomputable def pairFirstHit {n : ℕ} (p : Fin n → Prop) : Option (Fin n) :=
  Fin.find? (fun i => decide (p i))

theorem pairFirstHit_eq_some {n : ℕ} (p : Fin n → Prop) (i : Fin n) :
    pairFirstHit p = some i ↔ p i ∧ ∀ j < i, ¬p j := by
  simp [pairFirstHit]

theorem pairFirstHit_eq_none {n : ℕ} (p : Fin n → Prop) :
    pairFirstHit p = none ↔ ∀ i, ¬p i := by
  simp [pairFirstHit]

theorem pairFirstHit_eq_some_congr {n : ℕ} (p q : Fin n → Prop) (i : Fin n)
    (h : ∀ j ≤ i, p j ↔ q j) :
    pairFirstHit p = some i ↔ pairFirstHit q = some i := by
  rw [pairFirstHit_eq_some, pairFirstHit_eq_some]
  constructor
  · rintro ⟨hi, hj⟩
    exact ⟨(h i le_rfl).mp hi, fun j hji hq => hj j hji ((h j hji.le).mpr hq)⟩
  · rintro ⟨hi, hj⟩
    exact ⟨(h i le_rfl).mpr hi, fun j hji hp => hj j hji ((h j hji.le).mp hp)⟩

noncomputable def pairPrefixCombinedScore {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ)
    (f : PairPrefixFits X ι m) (ω : ℕ → X) (t : Option (Fin 15)) (j : Fin m) : ℝ :=
  pairCombinedBound
    (pairScheduledLower (pairRecordObservations e (fun z ω => ω z) 0) r ω t)
    (pairScheduledUpper (pairRecordObservations e (fun z ω => ω z) 0) r ω t)
    (pairScheduledLower (pairRecordObservations e (fun z ω => ω z) 1) r ω t)
    (pairScheduledUpper (pairRecordObservations e (fun z ω => ω z) 1) r ω t)
    (pairScheduledLower (pairRecordObservations e (fun z ω => ω z) 2) r ω t)
    (pairScheduledUpper (pairRecordObservations e (fun z ω => ω z) 2) r ω t)
    (pairPrefixFit f 0 ω t j) (pairPrefixFit f 1 ω t j) (pairPrefixFit f 2 ω t j)

theorem pairPrefixCombinedScore_congr {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (t : Option (Fin 15)) (j : Fin m) {ω ω' : ℕ → X}
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairPrefixCombinedScore e r f ω t j = pairPrefixCombinedScore e r f ω' t j := by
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
  have hl (k : Fin 3) :
      pairScheduledLower (pairRecordObservations e (fun z ω => ω z) k) r ω t =
      pairScheduledLower (pairRecordObservations e (fun z ω => ω z) k) r ω' t := by
    funext i
    cases t with
    | none => rfl
    | some t => exact congrArg (fun a => pairSampleLowerGrid a (r t)) (hm k i)
  have hu (k : Fin 3) :
      pairScheduledUpper (pairRecordObservations e (fun z ω => ω z) k) r ω t =
      pairScheduledUpper (pairRecordObservations e (fun z ω => ω z) k) r ω' t := by
    funext i
    cases t with
    | none => rfl
    | some t => exact congrArg (fun a => pairSampleUpperGrid a (r t)) (hm k i)
  unfold pairPrefixCombinedScore
  rw [hl 0, hu 0, hl 1, hu 1, hl 2, hu 2,
    pairPrefixFit_congr f 0 t j h, pairPrefixFit_congr f 1 t j h,
    pairPrefixFit_congr f 2 t j h]

noncomputable def pairFinitePickIndex {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (ω : ℕ → X) : Option (Fin (16*m)) :=
  pairFirstHit (fun i => pairPrefixCombinedScore e r f ω
    (pairPolicyCellEquiv m i).1 (pairPolicyCellEquiv m i).2 ≤ η^2)

noncomputable def pairFinitePick {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (ω : ℕ → X) : Option (Option (Fin 15) × Fin m) :=
  (pairFinitePickIndex e r f η ω).map (pairPolicyCellEquiv m)


theorem pairFinitePick_eq_some {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (ω : ℕ → X) (t : Option (Fin 15)) (k : Fin m) :
    pairFinitePick e r f η ω = some (t,k) ↔
      pairFinitePickIndex e r f η ω = some ((pairPolicyCellEquiv m).symm (t,k)) := by
  unfold pairFinitePick
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, hi, he⟩
    have he' : i = (pairPolicyCellEquiv m).symm (t,k) :=
      (pairPolicyCellEquiv m).apply_eq_iff_eq_symm_apply.mp he
    simpa only [he'] using hi
  · intro hi
    exact ⟨_, hi, (pairPolicyCellEquiv m).apply_symm_apply (t,k)⟩

/-- The policy itself supplies the acceptance premise, using the actual bound. -/
theorem pairFinitePick_accepts {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (ω : ℕ → X) (t : Option (Fin 15)) (k : Fin m)
    (h : pairFinitePick e r f η ω = some (t,k)) :
    pairPrefixCombinedScore e r f ω t k ≤ η^2 := by
  have hi := (pairFinitePick_eq_some e r f η ω t k).mp h
  have ha := ((pairFirstHit_eq_some _ _).mp hi).1
  simpa only [Equiv.apply_symm_apply] using ha

theorem pairFinitePick_first {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (ω : ℕ → X) (t : Option (Fin 15)) (k : Fin m)
    (h : pairFinitePick e r f η ω = some (t,k)) (i : Fin (16*m))
    (hi : i < (pairPolicyCellEquiv m).symm (t,k)) :
    η^2 < pairPrefixCombinedScore e r f ω
      (pairPolicyCellEquiv m i).1 (pairPolicyCellEquiv m i).2 :=
  lt_of_not_ge (((pairFirstHit_eq_some _ _).mp
    ((pairFinitePick_eq_some e r f η ω t k).mp h)).2 i hi)

theorem pairFinitePick_eq_none {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (ω : ℕ → X) :
    pairFinitePick e r f η ω = none ↔
      ∀ t k, η^2 < pairPrefixCombinedScore e r f ω t k := by
  simp only [pairFinitePick, Option.map_eq_none_iff, pairFinitePickIndex,
    pairFirstHit_eq_none, not_le]
  constructor
  · intro h t k
    simpa only [Equiv.apply_symm_apply] using h ((pairPolicyCellEquiv m).symm (t,k))
  · intro h i
    exact h _ _

/-- An exact returned position is determined at its own look, not at the cap. -/
theorem pairFinitePickIndex_prefix {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (i : Fin (16*m)) {ω ω' : ℕ → X}
    (h : ∀ z < pairLookSampleSize (pairPolicyCellEquiv m i).1, ω z = ω' z) :
    pairFinitePickIndex e r f η ω = some i ↔ pairFinitePickIndex e r f η ω' = some i := by
  apply pairFirstHit_eq_some_congr
  intro j hji
  rw [pairPrefixCombinedScore_congr e r f _ _
    (fun z hz => h z (hz.trans_le (pairPolicyCellSize_mono m hji)))]

theorem pairFinitePick_prefix {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (t : Option (Fin 15)) (k : Fin m) {ω ω' : ℕ → X}
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    pairFinitePick e r f η ω = some (t,k) ↔ pairFinitePick e r f η ω' = some (t,k) := by
  rw [pairFinitePick_eq_some, pairFinitePick_eq_some]
  apply pairFinitePickIndex_prefix
  simpa only [Equiv.apply_symm_apply] using h

theorem pairFinitePick_look_prefix {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) (t : Option (Fin 15)) {ω ω' : ℕ → X}
    (h : ∀ z < pairLookSampleSize t, ω z = ω' z) :
    (∃ k, pairFinitePick e r f η ω = some (t,k)) ↔
      ∃ k, pairFinitePick e r f η ω' = some (t,k) :=
  exists_congr fun k => pairFinitePick_prefix e r f η t k h

theorem pairLookSampleSize_le_cap (t : Option (Fin 15)) :
    pairLookSampleSize t ≤ 2^19 := by
  cases t with
  | none => simp [pairLookSampleSize]
  | some t =>
    apply Nat.pow_le_pow_right (by decide)
    have ht := t.isLt
    omega

theorem pairFinitePick_congr_cap {X Y ι : Type*} [Fintype ι] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m)
    (η : ℝ) {ω ω' : ℕ → X} (h : ∀ z < 2^19, ω z = ω' z) :
    pairFinitePick e r f η ω = pairFinitePick e r f η ω' := by
  apply Option.ext
  rintro ⟨t,k⟩
  exact pairFinitePick_prefix e r f η t k
    (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))

private noncomputable def prefixExtension {X : Type*} [Nonempty X] (n : ℕ)
    (v : Fin n → X) (j : ℕ) : X :=
  if h : j < n then v ⟨j,h⟩ else Classical.choice inferInstance

theorem measurable_pairRecordPrefix {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (pairRecordPrefix (X := X) n) :=
  Measurable.of_eval fun j => measurable_pi_apply j.val

/-- Any function of a finite complete-record prefix is measurable. -/
theorem measurable_of_pairPrefix {X A : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace A]
    (n : ℕ) (g : (ℕ → X) → A)
    (h : ∀ ω ω', (∀ z < n, ω z = ω' z) → g ω = g ω') : Measurable g := by
  have he : g = fun ω => g (prefixExtension n (pairRecordPrefix n ω)) := by
    funext ω
    apply h
    intro z hz
    simp only [prefixExtension, hz, dite_true, pairRecordPrefix]
  rw [he]
  exact (measurable_of_finite (fun v => g (prefixExtension n v))).comp
    (measurable_pairRecordPrefix n)

theorem measurableSet_of_pairPrefix {X : Type*} [Fintype X] [Nonempty X]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (n : ℕ) (s : Set (ℕ → X))
    (h : ∀ ω ω', (∀ z < n, ω z = ω' z) → (ω ∈ s ↔ ω' ∈ s)) :
    MeasurableSet s := by
  have he : s = (pairRecordPrefix n) ⁻¹' {v | prefixExtension n v ∈ s} := by
    ext ω
    apply h
    intro z hz
    simp only [prefixExtension, hz, dite_true, pairRecordPrefix]
  rw [he]
  exact (Set.to_countable _).measurableSet.preimage (measurable_pairRecordPrefix n)

theorem measurableSet_pairFinitePick_eq_some {X Y ι : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] {m : ℕ} (e : X ≃ (ι → Bool × Bool) × Y)
    (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m) (η : ℝ)
    (t : Option (Fin 15)) (k : Fin m) :
    MeasurableSet {ω | pairFinitePick e r f η ω = some (t,k)} :=
  measurableSet_of_pairPrefix (pairLookSampleSize t) _
    (fun _ _ h => pairFinitePick_prefix e r f η t k h)

theorem measurable_pairFinitePick {X Y ι : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] {m : ℕ} [MeasurableSpace (Option (Option (Fin 15) × Fin m))]
    (e : X ≃ (ι → Bool × Bool) × Y)
    (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m) (η : ℝ) :
    Measurable (pairFinitePick e r f η) :=
  measurable_of_pairPrefix (2^19) _ (fun _ _ h => pairFinitePick_congr_cap e r f η h)

/-- Full original-record error of this returned prefix fit is also a measurable event. -/
theorem measurableSet_pairFiniteBadReturn {X Y ι : Type*}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] [Fintype Y] {m : ℕ} (e : X ≃ (ι → Bool × Bool) × Y)
    (a b c : ι → ℝ) (r : Fin 15 → ℝ) (f : PairPrefixFits X ι m) (η : ℝ) :
    MeasurableSet (pairAdaptiveBadReturn e a b c
      (pairPrefixFit f 0) (pairPrefixFit f 1) (pairPrefixFit f 2)
      (pairFinitePick e r f η) η) := by
  apply measurableSet_of_pairPrefix (2^19)
  intro ω ω' h
  have hp := pairFinitePick_congr_cap e r f η h
  have hf (k : Fin 3) (t : Option (Fin 15)) (j : Fin m) :
      pairPrefixFit f k ω t j = pairPrefixFit f k ω' t j :=
    pairPrefixFit_congr f k t j
      (fun z hz => h z (hz.trans_le (pairLookSampleSize_le_cap t)))
  simp only [pairAdaptiveBadReturn, Set.mem_setOf_eq, hp, hf]

/-- Constructed iid law and the actual first-certified policy: no acceptance premise. -/
theorem measure_pairFiniteBadReturn_le {X Y ι : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] [Fintype Y] [Nonempty Y] {m : ℕ}
    (e : X ≃ (ι → Bool × Bool) × Y) (θ : Fin 3 → ι → ℝ)
    (hp : ∀ i, pairSpinAdmissible (θ 0 i) (θ 1 i) (θ 2 i))
    (hθ : ∀ k i, θ k i ∈ Set.Icc (-(1/2:ℝ)) (1/2))
    (r : Fin 15 → ℝ)
    (hr : ∀ t, Real.sqrt (2 * Real.log (pairSamplingLogArgument ι) /
      pairPositiveSampleSize t) ≤ r t)
    (f : PairPrefixFits X ι m) (η : ℝ) (hη : 0 ≤ η) :
    (pairRecordIID e θ hp) (pairAdaptiveBadReturn e (θ 0) (θ 1) (θ 2)
      (pairPrefixFit f 0) (pairPrefixFit f 1) (pairPrefixFit f 2)
      (pairFinitePick e r f η) η) ≤ (1/40:ℝ≥0∞) :=
  measure_pairRecordIIDBadReturn_le_combined e θ hp hθ r hr
    (pairPrefixFit f 0) (pairPrefixFit f 1) (pairPrefixFit f 2)
    (pairFinitePick e r f η) η hη
    (fun ω t k h => pairFinitePick_accepts e r f η ω t k h)

end Qatlib.QuantumParameterGeneration
