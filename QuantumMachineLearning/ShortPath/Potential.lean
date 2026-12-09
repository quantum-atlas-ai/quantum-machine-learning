module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
-/

set_option autoImplicit false

namespace ShortPath

/-- The public threshold attached to the candidate score. -/
def threshold (shift rate score : ℝ) : ℝ := shift + (1 - rate) * (score - shift)

/-- The potential extends by zero to every basis vector outside the balanced slice. -/
noncomputable def potential (valid : Bool) (shift rate score cut : ℝ) : ℝ :=
  if valid then min 1 (max 0 ((cut - threshold shift rate score) / (rate * (score - shift))))
  else 0

/-- The two clamps bound every candidate potential on the entire register. -/
theorem potential_range (valid : Bool) (s η j c : ℝ) :
    0 ≤ potential valid s η j c ∧ potential valid s η j c ≤ 1 := by
  cases valid <;> simp [potential]

/-- At the correct candidate the upper clamp does not change the ideal ramp. -/
theorem correct_candidate (s η M c : ℝ) (hη : 0 < η) (hM : s < M) (hc : c ≤ M) :
    potential true s η M c = max 0 ((c - threshold s η M) / (η * (M - s))) := by
  simp only [potential, ite_true]
  apply min_eq_right
  apply max_le (by norm_num)
  apply (div_le_iff₀ (mul_pos hη (sub_pos.mpr hM))).2
  unfold threshold
  nlinarith

/-- At and below the public threshold, even a feasible basis state contributes zero. -/
theorem below_threshold (s η j c : ℝ) (hη : 0 < η) (hj : s < j)
    (hc : c ≤ threshold s η j) : potential true s η j c = 0 := by
  have h : (c - threshold s η j) / (η * (j - s)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (mul_pos hη (sub_pos.mpr hj)).le
  simp [potential, max_eq_left h]

/-- Any feasible score at or above a legal guess reaches the upper clamp. -/
theorem saturates (s η j c : ℝ) (hη : 0 < η) (hj : s < j) (hc : j ≤ c) :
    potential true s η j c = 1 := by
  simp only [potential, ite_true]
  apply min_eq_left
  apply le_max_of_le_right
  apply (le_div_iff₀ (mul_pos hη (sub_pos.mpr hj))).2
  unfold threshold
  nlinarith

/-- The integer numerator of the unclamped ramp with shift a/v and rate f/h₀. -/
def numerator (a v f h₀ j c : ℤ) : ℤ :=
  h₀ * (v * c - a) - (h₀ - f) * (v * j - a)

/-- The common positive integer denominator for a legal candidate. -/
def denominator (a v f j : ℤ) : ℤ := f * (v * j - a)

/-- A legal candidate gives a strictly positive denominator in the integer circuit. -/
theorem denominator_pos (a v f j : ℤ) (hf : 0 < f) (hj : a < v * j) :
    0 < denominator a v f j := mul_pos hf (sub_pos.mpr hj)

/-- Taking the ratio after integer clamping gives the real-valued potential. -/
theorem integer_potential (a v f h₀ j c : ℤ)
    (hv : 0 < v) (hh : 0 < h₀) (hf : 0 < f) (hj : a < v * j) :
    (↑(min (denominator a v f j) (max 0 (numerator a v f h₀ j c))) : ℝ) /
      (denominator a v f j : ℤ) =
      potential true ((a : ℝ) / v) ((f : ℝ) / h₀) j c := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  have hh' : 0 < (h₀ : ℝ) := by exact_mod_cast hh
  have hf' : 0 < (f : ℝ) := by exact_mod_cast hf
  have hj' : (a : ℝ) < (v : ℝ) * (j : ℝ) := by exact_mod_cast hj
  have hw : 0 < (denominator a v f j : ℝ) := by
    exact_mod_cast denominator_pos a v f j hf hj
  have harith :
      (numerator a v f h₀ j c : ℝ) / denominator a v f j =
        ((c : ℝ) - threshold ((a : ℝ) / v) ((f : ℝ) / h₀) j) /
          ((f : ℝ) / h₀ * ((j : ℝ) - (a : ℝ) / v)) := by
    push_cast [numerator, denominator]
    have hnz : (j : ℝ) - (a : ℝ) / v ≠ 0 := by
      apply ne_of_gt
      exact sub_pos.mpr ((div_lt_iff₀ hv').2 (by linarith))
    unfold threshold
    field_simp [ne_of_gt hv', ne_of_gt hh', ne_of_gt hf', ne_of_gt (sub_pos.mpr hj')]
    ring
  rw [Int.cast_min, Int.cast_max, Int.cast_zero, ← min_div_div_right hw.le,
    ← max_div_div_right hw.le, zero_div, div_self hw.ne', harith]
  rfl

/-- Fixed-point arithmetic using integer division, with an explicit off-slice value. -/
def fixedCode (valid : Bool) (h : ℕ) (U W : ℤ) : ℤ :=
  if valid then (2 ^ h * min W (max 0 U)) / W else 0

/-- Integer division computes the floor of the scaled, twice-clamped potential. -/
theorem fixedCode_floor (valid : Bool) (h : ℕ) (a v f h₀ j c : ℤ)
    (hv : 0 < v) (hh : 0 < h₀) (hf : 0 < f) (hj : a < v * j) :
    fixedCode valid h (numerator a v f h₀ j c) (denominator a v f j) =
      ⌊(2 : ℝ) ^ h * potential valid ((a : ℝ) / v) ((f : ℝ) / h₀) j c⌋ := by
  cases valid
  · simp [fixedCode, potential]
  · simp only [fixedCode, ite_true]
    rw [← integer_potential a v f h₀ j c hv hh hf hj, ← mul_div_assoc,
      Int.floor_div_cast_of_nonneg (denominator_pos a v f j hf hj).le]
    have hcast :
        (↑((2 : ℤ) ^ h * min (denominator a v f j) (max 0 (numerator a v f h₀ j c))) : ℝ) =
          (2 : ℝ) ^ h * (↑(min (denominator a v f j) (max 0 (numerator a v f h₀ j c))) : ℝ) := by
      norm_num only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [← hcast, Int.floor_intCast]

/-- The comparison leaves the flag unchanged precisely on the low register addresses. -/
def compareFlag {n : ℕ} (k : ℕ) (u : Fin n) (flag : Bool) : Bool :=
  if k ≤ u.val then !flag else flag

/-- The comparison is a reversible transformation of the flag on every address. -/
theorem compareFlag_involutive {n : ℕ} (k : ℕ) (u : Fin n) (flag : Bool) :
    compareFlag k u (compareFlag k u flag) = flag := by
  by_cases hu : k ≤ u.val <;> simp [compareFlag, hu]

/-- The clean flag block on the uniform register equals its count of preserved addresses
divided by the register size. -/
noncomputable def uniformBlock (h k : ℕ) : ℝ :=
  ((Finset.univ.filter fun u : Fin (2 ^ h) => compareFlag k u false = false).card : ℝ) / (2 ^ h : ℝ)

/-- The clean block has entry k/2ʰ, including the all-preserved saturation code. -/
theorem uniformBlock_eq (h k : ℕ) (hk : k ≤ 2 ^ h) :
    uniformBlock h k = (k : ℝ) / (2 ^ h : ℝ) := by
  unfold uniformBlock
  have heq : (Finset.univ.filter fun u : Fin (2 ^ h) => compareFlag k u false = false) =
      Finset.univ.filter fun u : Fin (2 ^ h) => u.val < k := by
    ext u
    by_cases hu : k ≤ u.val <;> simp [compareFlag, hu, not_le.mp] at *
  rw [heq, Fin.card_filter_val_lt, min_eq_right hk]

/-- A nonnegative bounded potential gives a legal code and a one-grid-step block error. -/
theorem rounding_block (h : ℕ) (x : ℝ) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    let q := ⌊(2 : ℝ) ^ h * x⌋
    0 ≤ q ∧ q ≤ (2 : ℤ) ^ h ∧
      0 ≤ x - uniformBlock h q.toNat ∧ x - uniformBlock h q.toNat < ((2 : ℝ) ^ h)⁻¹ := by
  dsimp only
  have hB : 0 < (2 : ℝ) ^ h := by positivity
  have hq₀ : 0 ≤ ⌊(2 : ℝ) ^ h * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hB.le hx₀)
  have hq₁ : ⌊(2 : ℝ) ^ h * x⌋ ≤ (2 : ℤ) ^ h := by
    calc
      ⌊(2 : ℝ) ^ h * x⌋ ≤ ⌊(↑((2 : ℤ) ^ h) : ℝ)⌋ := by
        apply Int.floor_mono
        push_cast
        nlinarith
      _ = (2 : ℤ) ^ h := Int.floor_intCast _
  have hn : (⌊(2 : ℝ) ^ h * x⌋).toNat ≤ 2 ^ h := by
    exact_mod_cast (show (↑(⌊(2 : ℝ) ^ h * x⌋).toNat : ℤ) ≤ ((2 ^ h : ℕ) : ℤ) by
      simpa [Int.toNat_of_nonneg hq₀] using hq₁)
  have hcast : ((⌊(2 : ℝ) ^ h * x⌋).toNat : ℝ) = (⌊(2 : ℝ) ^ h * x⌋ : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg hq₀
  rw [uniformBlock_eq _ _ hn, hcast]
  refine ⟨hq₀, hq₁, sub_nonneg.mpr ((div_le_iff₀ hB).2 ?_), ?_⟩
  · simpa [mul_comm] using Int.floor_le ((2 : ℝ) ^ h * x)
  · rw [← one_div, sub_lt_iff_lt_add, ← add_div]
    apply (lt_div_iff₀ hB).2
    simpa only [mul_comm x, add_comm (1 : ℝ)] using Int.lt_floor_add_one ((2 : ℝ) ^ h * x)

/-- The actual integer comparator block has the stated error for every legal candidate
and every input basis vector, including infeasible vectors and incorrect guesses. -/
theorem candidate_block (valid : Bool) (h : ℕ) (a v f h₀ j c : ℤ)
    (hv : 0 < v) (hh : 0 < h₀) (hf : 0 < f) (hj : a < v * j) :
    let q := fixedCode valid h (numerator a v f h₀ j c) (denominator a v f j)
    let x := potential valid ((a : ℝ) / v) ((f : ℝ) / h₀) j c
    0 ≤ q ∧ q ≤ (2 : ℤ) ^ h ∧
      0 ≤ x - uniformBlock h q.toNat ∧ x - uniformBlock h q.toNat < ((2 : ℝ) ^ h)⁻¹ := by
  rw [fixedCode_floor valid h a v f h₀ j c hv hh hf hj]
  exact rounding_block h _ (potential_range ..).1 (potential_range ..).2

open scoped BigOperators in
/-- A uniform entrywise bound controls the squared ℓ² norm of a diagonal error on
every complex state, including arbitrary coherent superpositions. -/
theorem diagonal_error {X : Type*} [Fintype X] (ideal block : X → ℝ) (ε : ℝ)
    (hε : ∀ x, 0 ≤ ideal x - block x ∧ ideal x - block x ≤ ε) (ψ : X → ℂ) :
    ∑ x, ‖((ideal x - block x : ℝ) : ℂ) * ψ x‖ ^ 2 ≤ ε ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hε x).1, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hε x).1 (hε x).2 _) (sq_nonneg _)

open scoped BigOperators in
/-- Compiling a legal guess gives the same diagonal error bound on the whole
register, with all basis states using the same fixed-point grid. -/
theorem compiled_diagonal {X : Type*} [Fintype X] (valid : X → Bool) (cut : X → ℤ)
    (ψ : X → ℂ) (h : ℕ) (a v f h₀ j : ℤ)
    (hv : 0 < v) (hh : 0 < h₀) (hf : 0 < f) (hj : a < v * j) :
    let ideal := fun x => potential (valid x) ((a : ℝ) / v) ((f : ℝ) / h₀) j (cut x)
    let block := fun x => uniformBlock h
      (fixedCode (valid x) h (numerator a v f h₀ j (cut x)) (denominator a v f j)).toNat
    ∑ x, ‖((ideal x - block x : ℝ) : ℂ) * ψ x‖ ^ 2 ≤
      (((2 : ℝ) ^ h)⁻¹) ^ 2 * ∑ x, ‖ψ x‖ ^ 2 := by
  intro ideal block
  apply diagonal_error
  intro x
  obtain ⟨_, _, hlo, hhi⟩ := candidate_block (valid x) h a v f h₀ j (cut x) hv hh hf hj
  exact ⟨hlo, hhi.le⟩

end ShortPath
