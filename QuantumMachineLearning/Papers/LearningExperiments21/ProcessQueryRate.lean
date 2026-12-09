module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessBudget
public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessConfidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The accuracy and confidence dependence of the physical process learner

The measured copy budget is inverse fourth power in prediction error
up to logarithmic factors, and logarithmic in inverse failure tolerance.
The coefficient is polynomial in the wire count and gate count.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

noncomputable section
@[expose] public section

private theorem ceilPlusOne_le {x : ℝ} (hx : 0 ≤ x) : ((⌈x⌉₊ + 1 : ℕ) : ℝ) ≤ x + 2 := by
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.ceil_lt_add_one hx]

set_option maxHeartbeats 1200000 in
/-- The explicit query budget has the accuracy and confidence dependence
in Theorem 11. The polynomial coefficient uses the total wire count w
and the number p of two-qubit gates. -/
theorem processLogConfidence_query_rate {w p : ℕ} (hw : 0 < w)
    {ε δ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    let γ : ℝ := min (1 / 4) 1
    let t := processInputSide w p (ε / 3 / 4) γ
    let L := processNetLogBudget w p t
    let D := ⌈2 * L⌉₊
    let n := processCompatibilityCopies L
    let q := processSubsetCopies D L (γ / 2)
    let R := processSelectionRepetitions δ
    let C := 1152 * (processNetLogGrowth w p + 17) + 2
    let B := 1 + (p : ℝ) * (2 * w + 256 * (1024 + 2 * C + ((p : ℝ) + 1))) + 1024 * p
    ((R * (D * q * n * t ^ 2) : ℕ) : ℝ) ≤
      6000000000 * C ^ 2 * B ^ 5 * (1 + Real.log (1 / ε)) ^ 5 * (1 + Real.log (1 / δ)) / ε ^ 4 := by
  dsimp only
  rw [min_eq_left (show (1 / 4 : ℝ) ≤ 1 by norm_num)]
  let g := processNetLogGrowth w p
  let t := processInputSide w p (ε / 3 / 4) (1 / 4)
  let L := processNetLogBudget w p t
  let D := ⌈2 * L⌉₊
  let n := processCompatibilityCopies L
  let q := processSubsetCopies D L ((1 / 4) / 2)
  let R := processSelectionRepetitions δ
  let C := 1152 * (g + 17) + 2
  let B₀ := 1 + (p : ℝ) * (2 * w + 256 * (1024 + 2 * C + ((p : ℝ) + 1)))
  let B := B₀ + 1024 * (p : ℝ)
  let E := Real.log (1 / ε)
  let F := Real.log (1 / δ)
  have hg : 0 ≤ g := by dsimp [g, processNetLogGrowth]; positivity
  have ht : 0 < t := Nat.succ_pos _
  have ht₁ : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hw₁ : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwR : (0 : ℝ) < w := by linarith
  have hL : 0 ≤ L := by
    unfold L processNetLogBudget
    have h1 := Real.log_nonneg hw₁
    have h2 := Real.log_nonneg ht₁
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 1024 by norm_num)
    have h4 := Real.log_nonneg (show (1 : ℝ) ≤ (p : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) p])
    positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hE : 0 ≤ E := Real.log_nonneg ((le_div_iff₀ hε).mpr (by linarith))
  have hF : 0 ≤ F := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hεSq : (0 : ℝ) < ε ^ 2 := by positivity
  have htBound : (t : ℝ) ≤ C / ε ^ 2 := by
    let x := 8 * (g + 4 / (1 / 4 : ℝ) + 1) / (ε / 3 / 4) ^ 2
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hxEq : x = 1152 * (g + 17) / ε ^ 2 := by
      dsimp [x]
      field_simp
      ring
    calc
      _ ≤ x + 2 := ceilPlusOne_le hx
      _ ≤ _ := by
        rw [hxEq, show C = 1152 * (g + 17) + 2 from rfl, add_div]
        have hInv : (2 : ℝ) ≤ 2 / ε ^ 2 := by
          apply (le_div_iff₀ hεSq).mpr
          nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
        linarith
  have hlogT : Real.log (t : ℝ) ≤ C + 2 * E := by
    have h := Real.log_le_log (show (0 : ℝ) < t by linarith) htBound
    rw [show C / ε ^ 2 = C * (1 / ε) ^ 2 by field_simp, Real.log_mul hC.ne' (by positivity),
      Real.log_pow] at h
    linarith [Real.log_le_sub_one_of_pos hC]
  have hB : 1 + L ≤ B * (1 + E) := by
    have h := Real.log_le_sub_one_of_pos hwR
    have hp := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (p : ℝ) + 1 by positivity)
    have hconst := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1024 by norm_num)
    have hL' : L ≤ (p : ℝ) * (2 * w + 256 * (1024 + 2 * (C + 2 * E) + ((p : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    dsimp [B, B₀]
    have hprod : 0 ≤ (1 + (p : ℝ) * (2 * w + 256 * (1024 + 2 * C + ((p : ℝ) + 1)))) * E :=
      mul_nonneg hB₀ hE
    nlinarith only [hL', hprod, Nat.cast_nonneg (α := ℝ) p]
  have hD : (D : ℝ) ≤ 2 * L + 1 := (Nat.ceil_lt_add_one (show 0 ≤ 2 * L by positivity)).le
  have hn : (n : ℝ) ≤ 2600 * (1 + L) := by
    have h : (n : ℝ) ≤ 128 * (20 + L) + 2 := ceilPlusOne_le (by positivity)
    linarith
  have hq : (q : ℝ) ≤ 33000 * (1 + L) ^ 3 := by
    have h : (q : ℝ) ≤ 200 * ((D : ℝ) + 1) ^ 2 *
        (8 + L + 2 * (((D : ℝ) + 1) / ((1 / 4 : ℝ) / 2))) + 2 :=
      ceilPlusOne_le (by positivity)
    refine h.trans ?_
    calc
      _ ≤ 200 * (2 * (1 + L)) ^ 2 * (8 + L + 16 * (2 * (1 + L))) + 2 := by
        have hfact : (D : ℝ) + 1 ≤ 2 * (1 + L) := by linarith
        rw [show ∀ x : ℝ, 2 * (x / ((1 / 4 : ℝ) / 2)) = 16 * x from fun x => by ring]
        gcongr
      _ ≤ 200 * (2 * (1 + L)) ^ 2 * (40 * (1 + L)) + 2 := by
        gcongr
        linarith
      _ ≤ _ := by
        have hc : (1 : ℝ) ≤ (1 + L) ^ 3 :=
          (by norm_num : (1 : ℝ) ^ 3 = 1).symm.le.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
        nlinarith only [hc]
  have hR : (R : ℝ) ≤ 34 * (1 + F) := by
    have harg : (1 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    have hlog := Real.log_nonneg harg
    have h : (R : ℝ) ≤ 32 * Real.log (2 / δ) + 2 := ceilPlusOne_le (by positivity)
    rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  change ((R * (D * q * n * t ^ 2) : ℕ) : ℝ) ≤
    6000000000 * C ^ 2 * B ^ 5 * (1 + E) ^ 5 * (1 + F) / ε ^ 4
  push_cast
  calc
    _ ≤ (34 * (1 + F)) * ((2 * (1 + L)) * (33000 * (1 + L) ^ 3) *
        (2600 * (1 + L)) * (C / ε ^ 2) ^ 2) := by
      have hD' : (D : ℝ) ≤ 2 * (1 + L) := by linarith
      gcongr
    _ = 5834400000 * (1 + F) * (1 + L) ^ 5 * (C / ε ^ 2) ^ 2 := by ring
    _ ≤ 6000000000 * (1 + F) * (B * (1 + E)) ^ 5 * (C / ε ^ 2) ^ 2 := by gcongr; norm_num
    _ = _ := by ring

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
