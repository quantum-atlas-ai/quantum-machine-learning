module

public import QuantumMachineLearning.QuantumParameterGeneration.PairIntegerPayloadPolicy
public import QuantumMachineLearning.QuantumParameterGeneration.PairCheckedPipeline
public import Mathlib.Data.Rat.Floor

/-!
# Executable rational intervals for complete integer-record prefixes

The integer histogram supplies the three signed counts. Clipping, the raw
inversion check, and outward floor/ceiling are computed over rationals and
integers; casts identify the same real boxes used by the sampling theorem.
Raw inversion is checked before rounding. Physical feasibility is a separate
condition, and no claim about Python exceptions or finite-machine costs is made.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

/-- The signs in the production cell order (++,+-,-+,--). -/
def pairCellMomentSign (k : Fin 3) (j : Fin 4) : ℤ :=
  if k = 0 then (if j.val < 2 then 1 else -1)
  else if k = 1 then (if j.val % 2 = 0 then 1 else -1)
  else if j.val = 0 ∨ j.val = 3 then 1 else -1

/-- The same four-cell dot product as `moment_counts`, with integer arithmetic. -/
def pairCellMomentCount (C : Fin 4 → ℕ) (k : Fin 3) : ℤ :=
  ∑ j, (C j : ℤ) * pairCellMomentSign k j

def pairIntegerPrefixMomentCount {b n : ℕ} (v : Fin n → PairIntegerRecord b)
    (k : Fin 3) (i : Fin b) : ℤ :=
  pairCellMomentCount (pairIntegerPrefixCounts v i) k

theorem pairCellMomentSign_cast (k : Fin 3) (s : Bool × Bool) :
    (pairCellMomentSign k (pairSpinCellIndex s) : ℝ) = pairSpinMoment k s := by
  rcases s with ⟨s,t⟩
  fin_cases k <;> cases s <;> cases t <;>
    norm_num [pairCellMomentSign,pairSpinCellIndex,pairSpinMoment,kernelSpin]

theorem pairIntegerPrefixMomentCount_eq_sum {b n : ℕ}
    (v : Fin n → PairIntegerRecord b) (k : Fin 3) (i : Fin b) :
    pairIntegerPrefixMomentCount v k i =
      ∑ j, pairCellMomentSign k (pairIntegerCellIndex (v j) i) := by
  unfold pairIntegerPrefixMomentCount pairCellMomentCount pairIntegerPrefixCounts
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem pairIntegerPrefixMomentCount_cast {b n : ℕ}
    (v : Fin n → PairIntegerRecord b) (k : Fin 3) (i : Fin b) :
    (pairIntegerPrefixMomentCount v k i : ℝ) =
      ∑ j, pairRecordMoment (pairIntegerDecodeEquiv b) k i (v j) := by
  rw [pairIntegerPrefixMomentCount_eq_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact pairCellMomentSign_cast k ((pairIntegerDecodeEquiv b (v j)).1 i)

/-- Exact rational empirical means, before any fitted-law rounding. -/
def pairIntegerPrefixMean {b n : ℕ} (v : Fin n → PairIntegerRecord b)
    (k : Fin 3) (i : Fin b) : ℚ :=
  (pairIntegerPrefixMomentCount v k i : ℚ) / n

theorem pairIntegerPrefixMean_cast {b : ℕ} (ω : ℕ → PairIntegerRecord b)
    (n : ℕ) (k : Fin 3) (i : Fin b) :
    (pairIntegerPrefixMean (pairRecordPrefix n ω) k i : ℝ) =
      pairSampleMean (pairRecordObservations (pairIntegerDecodeEquiv b)
        (fun z ω => ω z) k i) n ω := by
  simp only [pairIntegerPrefixMean, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, pairIntegerPrefixMomentCount_cast]
  unfold pairSampleMean pairRecordObservations pairRecordPrefix
  exact congrArg (fun x : ℝ => x / (n:ℝ))
    (Fin.sum_univ_eq_sum_range
      (fun j => pairRecordMoment (pairIntegerDecodeEquiv b) k i (ω j)) n)

/-- Rational clipping uses the same source half-domain as the real certificate. -/
def pairRationalRawLower (m r : ℚ) : ℚ := max (-(1/2:ℚ)) (m-r)
def pairRationalRawUpper (m r : ℚ) : ℚ := min (1/2:ℚ) (m+r)

def pairIntegerLowerEndpoint (m r : ℚ) : ℤ := ⌊65536 * pairRationalRawLower m r⌋
def pairIntegerUpperEndpoint (m r : ℚ) : ℤ := ⌈65536 * pairRationalRawUpper m r⌉

theorem pairRationalRawLower_cast (m r : ℚ) :
    (pairRationalRawLower m r : ℝ) = pairUnroundedLower (m:ℝ) (r:ℝ) := by
  simp [pairRationalRawLower,pairUnroundedLower]

theorem pairRationalRawUpper_cast (m r : ℚ) :
    (pairRationalRawUpper m r : ℝ) = pairUnroundedUpper (m:ℝ) (r:ℝ) := by
  simp [pairRationalRawUpper,pairUnroundedUpper]

/-- The computational floor is signed Euclidean division, including negative inputs. -/
theorem pairIntegerLowerEndpoint_ediv (m r : ℚ) :
    pairIntegerLowerEndpoint m r =
      (65536 * pairRationalRawLower m r).num /
        ((65536 * pairRationalRawLower m r).den : ℤ) := Rat.floor_def'

theorem pairIntegerUpperEndpoint_ediv (m r : ℚ) :
    pairIntegerUpperEndpoint m r =
      -(-(65536 * pairRationalRawUpper m r).num /
        ((65536 * pairRationalRawUpper m r).den : ℤ)) := Rat.ceil_def' _

theorem pairIntegerLowerEndpoint_cast (m r : ℚ) :
    (pairIntegerLowerEndpoint m r : ℝ) / 65536 =
      pairSampleLowerGrid (m:ℝ) (r:ℝ) := by
  unfold pairIntegerLowerEndpoint pairSampleLowerGrid pairRationalRawLower
  have he : ((65536 * max (-(1/2:ℚ)) (m-r) : ℚ) : ℝ) =
      65536 * max (-(1/2:ℝ)) ((m:ℝ)-(r:ℝ)) := by push_cast; rfl
  rw [← he, Rat.floor_cast]

theorem pairIntegerUpperEndpoint_cast (m r : ℚ) :
    (pairIntegerUpperEndpoint m r : ℝ) / 65536 =
      pairSampleUpperGrid (m:ℝ) (r:ℝ) := by
  unfold pairIntegerUpperEndpoint pairSampleUpperGrid pairRationalRawUpper
  have he : ((65536 * min (1/2:ℚ) (m+r) : ℚ) : ℝ) =
      65536 * min (1/2:ℝ) ((m:ℝ)+(r:ℝ)) := by push_cast; rfl
  rw [← he, Rat.ceil_cast]

structure PairIntegerInterval where
  lower : ℤ
  upper : ℤ
  deriving DecidableEq, Repr

def pairIntegerRoundedInterval (m r : ℚ) : PairIntegerInterval :=
  ⟨pairIntegerLowerEndpoint m r, pairIntegerUpperEndpoint m r⟩

/-- Reject a raw empty interval even if outward rounding would hide the inversion. -/
def pairCheckedIntegerInterval (m r : ℚ) : Option PairIntegerInterval :=
  if pairRationalRawLower m r ≤ pairRationalRawUpper m r then
    some (pairIntegerRoundedInterval m r) else none

theorem pairCheckedIntegerInterval_eq_some (m r : ℚ) (I : PairIntegerInterval) :
    pairCheckedIntegerInterval m r = some I ↔
      pairRationalRawLower m r ≤ pairRationalRawUpper m r ∧
      I = pairIntegerRoundedInterval m r := by
  by_cases h : pairRationalRawLower m r ≤ pairRationalRawUpper m r
  · simp [pairCheckedIntegerInterval,h,eq_comm]
  · simp [pairCheckedIntegerInterval,h]

theorem pairCheckedIntegerInterval_eq_none (m r : ℚ) :
    pairCheckedIntegerInterval m r = none ↔
      pairRationalRawUpper m r < pairRationalRawLower m r := by
  simp [pairCheckedIntegerInterval]

theorem pairIntegerEndpoints_bounds (m r : ℚ)
    (h : pairRationalRawLower m r ≤ pairRationalRawUpper m r) :
    -32768 ≤ pairIntegerLowerEndpoint m r ∧
      pairIntegerLowerEndpoint m r ≤ pairIntegerUpperEndpoint m r ∧
      pairIntegerUpperEndpoint m r ≤ 32768 := by
  have hl : (-32768:ℚ) ≤ 65536 * pairRationalRawLower m r := by
    have := le_max_left (-(1/2:ℚ)) (m-r)
    dsimp [pairRationalRawLower]
    nlinarith
  have hu : 65536 * pairRationalRawUpper m r ≤ (32768:ℚ) := by
    have := min_le_left (1/2:ℚ) (m+r)
    dsimp [pairRationalRawUpper]
    nlinarith
  refine ⟨?_,?_,?_⟩
  · have hf := Int.floor_mono hl
    norm_num at hf
    simpa [pairIntegerLowerEndpoint] using hf
  · have hcast : (pairIntegerLowerEndpoint m r : ℚ) ≤
        (pairIntegerUpperEndpoint m r : ℚ) := by
      have hf := Int.floor_le (65536 * pairRationalRawLower m r)
      have hc := Int.le_ceil (65536 * pairRationalRawUpper m r)
      dsimp [pairIntegerLowerEndpoint,pairIntegerUpperEndpoint]
      linarith
    exact_mod_cast hcast
  · simpa [pairIntegerUpperEndpoint] using Int.ceil_mono hu

theorem pairCheckedIntegerInterval_bounds (m r : ℚ) (I : PairIntegerInterval)
    (h : pairCheckedIntegerInterval m r = some I) :
    -32768 ≤ I.lower ∧ I.lower ≤ I.upper ∧ I.upper ≤ 32768 := by
  rcases (pairCheckedIntegerInterval_eq_some m r I).mp h with ⟨hv,rfl⟩
  exact pairIntegerEndpoints_bounds m r hv

abbrev PairIntegerBox (b : ℕ) := Fin 3 → Fin b → PairIntegerInterval

def pairIntegerZeroBox (b : ℕ) : PairIntegerBox b := fun _ _ => ⟨-32768,32768⟩

def pairIntegerRawBoxValid {b : ℕ} (A : Fin 3 → Fin b → ℤ) (n : ℕ) (r : ℚ) : Prop :=
  ∀ k i, pairRationalRawLower ((A k i:ℚ)/n) r ≤
    pairRationalRawUpper ((A k i:ℚ)/n) r

instance pairIntegerRawBoxValidDecidable {b : ℕ}
    (A : Fin 3 → Fin b → ℤ) (n : ℕ) (r : ℚ) : Decidable (pairIntegerRawBoxValid A n r) := by
  unfold pairIntegerRawBoxValid
  infer_instance

def pairIntegerRoundedBox {b : ℕ} (A : Fin 3 → Fin b → ℤ)
    (n : ℕ) (r : ℚ) : PairIntegerBox b :=
  fun k i => pairIntegerRoundedInterval ((A k i:ℚ)/n) r

/-- The N=0 branch is deterministic and does not evaluate the radius. -/
def pairIntegerMomentBox {b : ℕ} (A : Fin 3 → Fin b → ℤ)
    (n : ℕ) (r : ℚ) : Option (PairIntegerBox b) :=
  if n = 0 then some (pairIntegerZeroBox b)
  else if pairIntegerRawBoxValid A n r then some (pairIntegerRoundedBox A n r)
  else none

def pairIntegerPrefixBox {b : ℕ} (r : Fin 15 → ℚ)
    (ω : ℕ → PairIntegerRecord b) : Option (Fin 15) → Option (PairIntegerBox b)
  | none => some (pairIntegerZeroBox b)
  | some t => pairIntegerMomentBox
      (pairIntegerPrefixMomentCount (pairRecordPrefix (pairPositiveSampleSize t) ω))
      (pairPositiveSampleSize t) (r t)

noncomputable def pairIntegerBoxLower {b : ℕ} (B : PairIntegerBox b) :
    Fin 3 → Fin b → ℝ := fun k i => ((B k i).lower : ℝ) / 65536

noncomputable def pairIntegerBoxUpper {b : ℕ} (B : PairIntegerBox b) :
    Fin 3 → Fin b → ℝ := fun k i => ((B k i).upper : ℝ) / 65536



theorem pairCellMomentCount_valid (C : Fin 4 → ℕ) (n : ℕ)
    (hC : ∑ j, C j = n) (k : Fin 3) :
    -(n:ℤ) ≤ pairCellMomentCount C k ∧ pairCellMomentCount C k ≤ n ∧
      (pairCellMomentCount C k - n) % 2 = 0 := by
  have hs : (C 0 : ℤ) + C 1 + C 2 + C 3 = n := by
    have h : C 0 + C 1 + C 2 + C 3 = n := by
      simpa [Fin.sum_univ_succ, add_assoc] using hC
    exact_mod_cast h
  have h0 := Int.natCast_nonneg (C 0)
  have h1 := Int.natCast_nonneg (C 1)
  have h2 := Int.natCast_nonneg (C 2)
  have h3 := Int.natCast_nonneg (C 3)
  fin_cases k <;>
    norm_num [pairCellMomentCount, pairCellMomentSign, Fin.sum_univ_succ,
      show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) from rfl] <;> omega

theorem pairIntegerPrefixMomentCount_valid {b n : ℕ}
    (v : Fin n → PairIntegerRecord b) (k : Fin 3) (i : Fin b) :
    -(n:ℤ) ≤ pairIntegerPrefixMomentCount v k i ∧
      pairIntegerPrefixMomentCount v k i ≤ n ∧
      (pairIntegerPrefixMomentCount v k i - n) % 2 = 0 :=
  pairCellMomentCount_valid _ _ (pairIntegerPrefixCounts_sum v i) k

@[simp] theorem pairIntegerMomentBox_zero {b : ℕ}
    (A : Fin 3 → Fin b → ℤ) (r : ℚ) :
    pairIntegerMomentBox A 0 r = some (pairIntegerZeroBox b) := by
  simp [pairIntegerMomentBox]

theorem pairIntegerMomentBox_eq_some_of_pos {b : ℕ}
    (A : Fin 3 → Fin b → ℤ) (n : ℕ) (r : ℚ) (hn : 0 < n)
    (B : PairIntegerBox b) :
    pairIntegerMomentBox A n r = some B ↔
      pairIntegerRawBoxValid A n r ∧ B = pairIntegerRoundedBox A n r := by
  by_cases h : pairIntegerRawBoxValid A n r
  · simp [pairIntegerMomentBox,ne_of_gt hn,h,eq_comm]
  · simp [pairIntegerMomentBox,ne_of_gt hn,h]

theorem pairIntegerMomentBox_eq_none {b : ℕ}
    (A : Fin 3 → Fin b → ℤ) (n : ℕ) (r : ℚ) :
    pairIntegerMomentBox A n r = none ↔ n ≠ 0 ∧ ¬pairIntegerRawBoxValid A n r := by
  by_cases hn : n = 0 <;> by_cases hv : pairIntegerRawBoxValid A n r <;>
    simp [pairIntegerMomentBox,hn,hv]

theorem pairIntegerMomentBox_bounds {b : ℕ}
    (A : Fin 3 → Fin b → ℤ) (n : ℕ) (r : ℚ) (B : PairIntegerBox b)
    (h : pairIntegerMomentBox A n r = some B) :
    pairEligibleBoxBounds (pairIntegerBoxLower B) (pairIntegerBoxUpper B) := by
  by_cases hn : n = 0
  · subst n
    simp only [pairIntegerMomentBox_zero, Option.some.injEq] at h
    subst B
    intro k i
    norm_num [pairIntegerBoxLower,pairIntegerBoxUpper,pairIntegerZeroBox]
  · rcases (pairIntegerMomentBox_eq_some_of_pos A n r (Nat.pos_of_ne_zero hn) B).mp h
      with ⟨hv,rfl⟩
    intro k i
    have hb := pairIntegerEndpoints_bounds ((A k i:ℚ)/n) r (hv k i)
    have hl : (-32768:ℝ) ≤ pairIntegerLowerEndpoint ((A k i:ℚ)/n) r := by
      exact_mod_cast hb.1
    have hm : (pairIntegerLowerEndpoint ((A k i:ℚ)/n) r : ℝ) ≤
        pairIntegerUpperEndpoint ((A k i:ℚ)/n) r := by exact_mod_cast hb.2.1
    have hu : (pairIntegerUpperEndpoint ((A k i:ℚ)/n) r : ℝ) ≤ 32768 := by
      exact_mod_cast hb.2.2
    dsimp [pairIntegerBoxLower,pairIntegerBoxUpper,pairIntegerRoundedBox,
      pairIntegerRoundedInterval]
    constructor
    · linarith
    constructor <;> linarith

theorem pairRationalRawValid_cast (m r : ℚ) :
    pairRationalRawLower m r ≤ pairRationalRawUpper m r ↔
      pairUnroundedLower (m:ℝ) (r:ℝ) ≤ pairUnroundedUpper (m:ℝ) (r:ℝ) := by
  rw [← pairRationalRawLower_cast, ← pairRationalRawUpper_cast]
  norm_cast

theorem pairIntegerRawBoxValid_prefix_iff {b : ℕ} (r : Fin 15 → ℚ)
    (ω : ℕ → PairIntegerRecord b) (t : Fin 15) :
    pairIntegerRawBoxValid
      (pairIntegerPrefixMomentCount (pairRecordPrefix (pairPositiveSampleSize t) ω))
      (pairPositiveSampleSize t) (r t) ↔
    pairEligibleRawValid (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω (some t) := by
  constructor
  · intro h k i
    have hc := (pairRationalRawValid_cast
      (pairIntegerPrefixMean (pairRecordPrefix (pairPositiveSampleSize t) ω) k i) (r t)).mp
      (h k i)
    rw [pairIntegerPrefixMean_cast] at hc
    exact hc
  · intro h k i
    apply (pairRationalRawValid_cast
      (pairIntegerPrefixMean (pairRecordPrefix (pairPositiveSampleSize t) ω) k i) (r t)).mpr
    rw [pairIntegerPrefixMean_cast]
    exact h k i

theorem pairIntegerPrefixBox_eq_none_iff {b : ℕ} (r : Fin 15 → ℚ)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) :
    pairIntegerPrefixBox r ω t = none ↔
      ¬pairEligibleRawValid (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t := by
  cases t with
  | none =>
    simp [pairIntegerPrefixBox,pairEligibleRawValid,pairEligibleRawLower,pairEligibleRawUpper]
  | some t =>
    change pairIntegerMomentBox _ _ _ = none ↔ _
    rw [pairIntegerMomentBox_eq_none, pairIntegerRawBoxValid_prefix_iff]
    simp [ne_of_gt (pairPositiveSampleSize_pos t)]

/-- The returned integer box is exactly the old real statistical box, not a surrogate. -/
theorem pairIntegerPrefixBox_cast {b : ℕ} (r : Fin 15 → ℚ)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (B : PairIntegerBox b)
    (h : pairIntegerPrefixBox r ω t = some B) :
    pairEligibleRawValid (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t ∧
    pairIntegerBoxLower B =
      pairEligibleGridLower (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t ∧
    pairIntegerBoxUpper B =
      pairEligibleGridUpper (pairIntegerDecodeEquiv b) (fun t => (r t:ℝ)) ω t := by
  cases t with
  | none =>
    simp only [pairIntegerPrefixBox, Option.some.injEq] at h
    subst B
    refine ⟨?_,?_,?_⟩
    · intro k i
      norm_num [pairEligibleRawLower,pairEligibleRawUpper]
    · funext k i
      norm_num [pairIntegerBoxLower,pairIntegerZeroBox,pairEligibleGridLower,pairScheduledLower]
    · funext k i
      norm_num [pairIntegerBoxUpper,pairIntegerZeroBox,pairEligibleGridUpper,pairScheduledUpper]
  | some t =>
    rcases (pairIntegerMomentBox_eq_some_of_pos _ _ _
      (pairPositiveSampleSize_pos t) B).mp h with ⟨hv,rfl⟩
    refine ⟨(pairIntegerRawBoxValid_prefix_iff r ω t).mp hv,?_,?_⟩
    · funext k i
      change (pairIntegerLowerEndpoint
        (pairIntegerPrefixMean (pairRecordPrefix (pairPositiveSampleSize t) ω) k i) (r t):ℝ) /
        65536 = _
      rw [pairIntegerLowerEndpoint_cast,pairIntegerPrefixMean_cast]
      rfl
    · funext k i
      change (pairIntegerUpperEndpoint
        (pairIntegerPrefixMean (pairRecordPrefix (pairPositiveSampleSize t) ω) k i) (r t):ℝ) /
        65536 = _
      rw [pairIntegerUpperEndpoint_cast,pairIntegerPrefixMean_cast]
      rfl

theorem pairIntegerPrefixBox_bounds {b : ℕ} (r : Fin 15 → ℚ)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (B : PairIntegerBox b)
    (h : pairIntegerPrefixBox r ω t = some B) :
    pairEligibleBoxBounds (pairIntegerBoxLower B) (pairIntegerBoxUpper B) := by
  cases t with
  | none =>
    simp only [pairIntegerPrefixBox, Option.some.injEq] at h
    subst B
    intro k i
    norm_num [pairIntegerBoxLower,pairIntegerBoxUpper,pairIntegerZeroBox]
  | some t => exact pairIntegerMomentBox_bounds _ _ _ _ h

/-- Physical feasibility remains an additional check after successful interval construction. -/
theorem pairIntegerPrefixBox_physical_iff_witness {b : ℕ} (r : Fin 15 → ℚ)
    (ω : ℕ → PairIntegerRecord b) (t : Option (Fin 15)) (B : PairIntegerBox b)
    (h : pairIntegerPrefixBox r ω t = some B) :
    pairEligiblePhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) ↔
      pairWitnessPhysical (pairIntegerBoxLower B) (pairIntegerBoxUpper B) :=
  pairEligiblePhysical_iff_witness _ _ (pairIntegerPrefixBox_bounds r ω t B h)

end Qatlib.QuantumParameterGeneration
