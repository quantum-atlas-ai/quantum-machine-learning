module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.PhysicalSignReadout
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Continuous address decoding for shared one-qubit experts

A scalar in the unit interval can specify a word of b signs at its 2^b
knots. The real angle decoder is continuous between knots. Pauli-Z
expectation after a one-qubit rotation realizes the selected sign
at every knot, with a uniform response bound on the full interval.

-/

open scoped Matrix

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity

/-- A real planar rotation matrix with entries embedded in the complex field. -/
@[expose] public def realAddressRotation (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑c, -↑s; ↑s, ↑c]

/-- A local Y-axis rotation with arbitrary real angle. -/
@[expose] public noncomputable def addressRotation (angle : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  realAddressRotation (Real.cos (angle / 2)) (Real.sin (angle / 2))

/-- Unit Euclidean norm of the real pair gives unitarity of the planar rotation. -/
private theorem realAddressRotation_unitary (c s : ℝ) (hs : s ^ 2 + c ^ 2 = 1) :
    realAddressRotation c s ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realAddressRotation, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff]
  all_goals nlinarith

/-- Every continuous parameter setting uses a unitary gate. -/
public theorem addressRotation_mem_unitary (angle : ℝ) :
    addressRotation angle ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  realAddressRotation_unitary _ _ (Real.sin_sq_add_cos_sq _)

/-- The expectation of the computational outcome sign on the rotated first basis state. -/
@[expose] public noncomputable def addressRotationZ (angle : ℝ) : ℝ :=
  let ψ := (addressRotation angle) *ᵥ ![1, 0]
  Complex.normSq (ψ 0) - Complex.normSq (ψ 1)

/-- The Born expectation of a real rotation matrix is the difference of the squared entries. -/
private theorem realAddressRotation_expectation (c s : ℝ) :
    let ψ := realAddressRotation c s *ᵥ ![1, 0]
    Complex.normSq (ψ 0) - Complex.normSq (ψ 1) = c ^ 2 - s ^ 2 := by
  simp [realAddressRotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_ofReal, pow_two]

/-- The physical expectation is the cosine of the continuous angle. -/
public theorem addressRotationZ_eq_cos (angle : ℝ) : addressRotationZ angle = Real.cos angle := by
  calc
    _ = Real.cos (angle / 2) ^ 2 - Real.sin (angle / 2) ^ 2 :=
      realAddressRotation_expectation _ _
    _ = Real.cos (2 * (angle / 2)) := (Real.cos_two_mul' _).symm
    _ = Real.cos angle := by ring_nf

/-- Number of intervals between the grid knots for a word of b signs. -/
@[expose] public noncomputable def wordGridScale (b : ℕ) : ℝ :=
  (Fintype.card (Fin b → Bool) : ℝ) - 1

/-- Every Boolean word has its own knot in the scalar unit interval. -/
@[expose] public noncomputable def wordKnot {b : ℕ} (word : Fin b → Bool) : ℝ :=
  ((Fintype.equivFin (Fin b → Bool) word).val : ℝ) / wordGridScale b

/-- The word count equals two raised to the bit length. -/
public theorem wordGridScale_eq (b : ℕ) : wordGridScale b = (2 : ℝ) ^ b - 1 := by
  simp [wordGridScale]

/-- There is at least one full interval when at least one sign is addressed. -/
private theorem wordGridScale_pos {b : ℕ} (hb : 0 < b) : 0 < wordGridScale b := by
  rw [wordGridScale_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
  rw [pow_succ]
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith

/-- The fixed knots fit into the scalar parameter interval. -/
public theorem wordKnot_mem_unitInterval {b : ℕ} (hb : 0 < b) (word : Fin b → Bool) :
    wordKnot word ∈ Set.Icc (0 : ℝ) 1 := by
  have hp := wordGridScale_pos hb
  refine ⟨div_nonneg (by positivity) hp.le, (div_le_iff₀ hp).2 ?_⟩
  rw [one_mul, wordGridScale]
  have h := (Fintype.equivFin (Fin b → Bool) word).isLt
  have h' : ((Fintype.equivFin (Fin b → Bool) word).val : ℝ) + 1 ≤
      (Fintype.card (Fin b → Bool) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  linarith

/-- Normalizing by the knot spacing separates distinct words by at least one. -/
private theorem separated_wordKnots {b : ℕ} (hb : 0 < b) {u v : Fin b → Bool} (huv : u ≠ v) :
    1 ≤ wordGridScale b * |wordKnot u - wordKnot v| := by
  let i := (Fintype.equivFin (Fin b → Bool) u).val
  let j := (Fintype.equivFin (Fin b → Bool) v).val
  have hne : i ≠ j := fun h => huv ((Fintype.equivFin (Fin b → Bool)).injective (Fin.ext h))
  have hp := wordGridScale_pos hb
  change 1 ≤ wordGridScale b * |(i : ℝ) / wordGridScale b - (j : ℝ) / wordGridScale b|
  rw [← sub_div, abs_div, abs_of_pos hp, ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h' : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Each negative bit supplies one triangular angle bump, zero at the other knots. -/
@[expose] public noncomputable def angleBump {b : ℕ} (bit : Fin b) (word : Fin b → Bool)
    (u : ℝ) : ℝ :=
  if word bit then 0 else max 0 (Real.pi * (1 - wordGridScale b * |u - wordKnot word|))

/-- The angle chosen for a subaddress is the upper envelope of the fixed bumps. -/
@[expose] public noncomputable def continuousBitAngle {b : ℕ} (bit : Fin b) (u : ℝ) : ℝ :=
  sSup (Set.range fun word => angleBump bit word u)

/-- All the bumps lie in the same physical rotation interval. -/
private theorem angleBump_bounds {b : ℕ} (hb : 0 < b) (bit : Fin b)
    (word : Fin b → Bool) (x : ℝ) :
    0 ≤ angleBump bit word x ∧ angleBump bit word x ≤ Real.pi := by
  have hp := Real.pi_pos
  have hs : 0 ≤ wordGridScale b * |x - wordKnot word| :=
    mul_nonneg (wordGridScale_pos hb).le (abs_nonneg _)
  by_cases h : word bit = true
  · simp [angleBump, h, hp.le]
  · simp [angleBump, h, hp.le]
    nlinarith [mul_nonneg hp.le hs]

/-- The envelope is bounded above for every real parameter. -/
private theorem angleEnvelope_bddAbove {b : ℕ} (hb : 0 < b) (bit : Fin b) (u : ℝ) :
    BddAbove (Set.range fun word => angleBump bit word u) := by
  refine ⟨Real.pi, ?_⟩
  rintro _ ⟨word, rfl⟩
  exact (angleBump_bounds hb bit word u).2

/-- At each knot the decoder gives exactly zero for +1 and pi for -1. -/
public theorem continuousBitAngle_at_knot {b : ℕ} (hb : 0 < b) (bit : Fin b)
    (word : Fin b → Bool) :
    continuousBitAngle bit (wordKnot word) = if word bit then 0 else Real.pi := by
  rw [continuousBitAngle]
  by_cases h : word bit = true
  · simp only [h, ite_true]
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨v, rfl⟩
      by_cases hv : v bit = true
      · simp [angleBump, hv]
      · have hne : word ≠ v := fun heq => hv (heq ▸ h)
        have hsep := separated_wordKnots hb hne
        simp [angleBump, hv]
        exact mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (sub_nonpos.mpr hsep)
    · exact (angleBump_bounds hb bit word _).1.trans
        (le_csSup (angleEnvelope_bddAbove hb bit _) (Set.mem_range_self word))
  · simp only [h, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨v, rfl⟩
      exact (angleBump_bounds hb bit v _).2
    · have hh := le_csSup (angleEnvelope_bddAbove hb bit (wordKnot word))
        (Set.mem_range_self (f := fun v => angleBump bit v (wordKnot word)) word)
      simpa [angleBump, h, Real.pi_pos.le] using hh

/-- The continuous angle changes at most pi times the number of grid intervals per unit. -/
public theorem continuousBitAngle_abs_sub_le {b : ℕ} (hb : 0 < b) (bit : Fin b)
    (u v : ℝ) :
    |continuousBitAngle bit u - continuousBitAngle bit v| ≤
      Real.pi * wordGridScale b * |u - v| := by
  let L := Real.pi * wordGridScale b
  have hL : 0 ≤ L := mul_nonneg Real.pi_pos.le (wordGridScale_pos hb).le
  have hdir (x y : ℝ) : continuousBitAngle bit x ≤ continuousBitAngle bit y + L * |x - y| := by
    rw [continuousBitAngle]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨word, rfl⟩
    have hsup : angleBump bit word y ≤ continuousBitAngle bit y :=
      le_csSup (angleEnvelope_bddAbove hb bit y) (Set.mem_range_self word)
    have hnonneg := ((angleBump_bounds hb bit word y).1.trans hsup)
    have hallow : 0 ≤ L * |x - y| := mul_nonneg hL (abs_nonneg _)
    by_cases h : word bit = true
    · simp [angleBump, h, add_nonneg hnonneg hallow]
    · have habs := abs_sub_le y x (wordKnot word)
      rw [abs_sub_comm y x] at habs
      have hmul := mul_le_mul_of_nonneg_left habs hL
      have hraw : Real.pi * (1 - wordGridScale b * |x - wordKnot word|) ≤
          Real.pi * (1 - wordGridScale b * |y - wordKnot word|) + L * |x - y| := by
        dsimp [L] at *
        nlinarith only [hmul]
      simp only [angleBump, h] at hsup ⊢
      exact max_le (add_nonneg hnonneg hallow) (hraw.trans (add_le_add
        ((le_max_right _ _).trans hsup) (le_refl _)))
  change |continuousBitAngle bit u - continuousBitAngle bit v| ≤ L * |u - v|
  have hv := hdir v u
  rw [abs_sub_comm v u] at hv
  exact abs_le.mpr ⟨by linarith, by linarith [hdir u v]⟩

/-- The parameter-dependent Born expectation realizes the word's sign at the same shared knot. -/
public theorem continuousBitReadout_at_knot {b : ℕ} (hb : 0 < b) (bit : Fin b)
    (word : Fin b → Bool) :
    addressRotationZ (continuousBitAngle bit (wordKnot word)) = signValue (word bit) := by
  rw [addressRotationZ_eq_cos, continuousBitAngle_at_knot hb, signValue]
  cases word bit <;> simp

/-- The readout satisfies the same Lipschitz bound at all scalar parameters. -/
public theorem continuousBitReadout_abs_sub_le {b : ℕ} (hb : 0 < b) (bit : Fin b)
    (u v : ℝ) :
    |addressRotationZ (continuousBitAngle bit u) - addressRotationZ (continuousBitAngle bit v)| ≤
      Real.pi * wordGridScale b * |u - v| := by
  simp only [addressRotationZ_eq_cos]
  exact (Real.abs_cos_sub_cos_le _ _).trans (continuousBitAngle_abs_sub_le hb bit u v)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity
