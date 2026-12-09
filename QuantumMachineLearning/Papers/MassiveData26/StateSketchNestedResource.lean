module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Nested phase-query sample budget on readable streams

The chronological phase-sketch bound on readable streams is linear in RN/M
per query. With the outer fixed-point count and the inner logarithmic count
of D.25, this gives an explicit finite bound of the form (380).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

set_option maxHeartbeats 600000 in
/-- The expanded phase count of two nested words under the logarithmic inner
bound and the square-root/logarithmic outer bound. -/
theorem stateSketch_nested_phase_count_le {g q : ℕ} {C ell ε : ℝ}
    (hC : 1 ≤ C) (hell : 1 ≤ ell) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hg : 0 < g) (hgUpper : (g : ℝ) ≤ C * Real.sqrt ell * (1 + Real.log (1 / ε)))
    (hqUpper : (q : ℝ) ≤ C * (1 + Real.log ((g : ℝ) / ε))) :
    (2 * g * q : ℝ) ≤ 2 * C ^ 2 * (Real.log C + 3) * ell *
      (1 + Real.log (1 / ε)) ^ 2 := by
  let L := 1 + Real.log (1 / ε)
  let s := Real.sqrt ell
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hs : 1 ≤ s := by simpa only [s, Real.sqrt_one] using Real.sqrt_le_sqrt hell
  have hL : 1 ≤ L := by
    have harg : 1 ≤ 1 / ε := (le_div_iff₀ hε).2 (by simpa only [one_mul] using hεone)
    dsimp only [L]
    linarith [Real.log_nonneg harg]
  have hLpos := zero_lt_one.trans_le hL
  have hspos := zero_lt_one.trans_le hs
  have hSL : 1 ≤ s * L := one_le_mul_of_one_le_of_one_le hs hL
  have hsSL : s ≤ s * L := by
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hL hspos.le)
  have hLSL : L ≤ s * L := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hs hLpos.le)
  have hlogC := Real.log_nonneg hC
  have hgpos : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hlogg : Real.log (g : ℝ) ≤ Real.log C + Real.log s + Real.log L := by
    have hg' : (g : ℝ) ≤ C * s * L := hgUpper
    have hm := Real.log_le_log hgpos hg'
    rwa [Real.log_mul (mul_pos hCpos hspos).ne' hLpos.ne',
      Real.log_mul hCpos.ne' hspos.ne'] at hm
  have hlog : 1 + Real.log ((g : ℝ) / ε) ≤ (Real.log C + 3) * (s * L) := by
    have hlogInv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    rw [Real.log_div hgpos.ne' hε.ne', sub_eq_add_neg, ← hlogInv]
    have hlinv : Real.log (1 / ε) = L - 1 := by dsimp only [L]; ring
    rw [hlinv]
    have hc : Real.log C ≤ Real.log C * (s * L) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hSL hlogC
    rw [add_mul]
    linarith [Real.log_le_sub_one_of_pos hspos, Real.log_le_sub_one_of_pos hLpos]
  have hq : (q : ℝ) ≤ C * ((Real.log C + 3) * (s * L)) :=
    hqUpper.trans (mul_le_mul_of_nonneg_left hlog hCpos.le)
  calc
    (2 * g * q : ℝ) = 2 * ((g : ℝ) * q) := by ring
    _ ≤ 2 * (C * s * L * (C * ((Real.log C + 3) * (s * L)))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hgUpper hq (Nat.cast_nonneg q) (by positivity)) (by norm_num)
    _ = 2 * C ^ 2 * (Real.log C + 3) * ell * L ^ 2 := by
      have hsq : s ^ 2 = ell := Real.sq_sqrt (by linarith)
      rw [← hsq]
      ring

set_option maxHeartbeats 750000 in
/-- Sample accounting for the expanded word using disjoint windows and
the readable-label per-window bound. The factor a reserves part of the
total error for the other operations of the circuit. -/
theorem stateSketch_nested_sample_budget_le {g q : ℕ} {C a R N ell ε : ℝ}
    (hC : 1 ≤ C) (ha : 1 ≤ a) (hR : 1 ≤ R) (hN : 1 ≤ N)
    (hell : 1 ≤ ell) (hε : 0 < ε) (hεone : ε ≤ 1)
    (hg : 0 < g) (hgUpper : (g : ℝ) ≤ C * Real.sqrt ell * (1 + Real.log (1 / ε)))
    (hqUpper : (q : ℝ) ≤ C * (1 + Real.log ((g : ℝ) / ε))) :
    let L := 1 + Real.log (1 / ε)
    let K := 2 * C ^ 2 * (Real.log C + 3)
    let calls := 2 * g * q
    let perCall := ⌈6 * a * R * N * calls / ε⌉₊
    ((calls * perCall : ℕ) : ℝ) ≤ (6 * a + 1) * K ^ 2 * R * N * ell ^ 2 * L ^ 4 / ε := by
  let L := 1 + Real.log (1 / ε)
  let K := 2 * C ^ 2 * (Real.log C + 3)
  let m := 2 * g * q
  let b := R * N / ε
  let z := 6 * a * b * (m : ℝ)
  let A := K * ell * L ^ 2
  have hlogC := Real.log_nonneg hC
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hC))
      (by linarith)
  have hL : 1 ≤ L := by
    have hx : 1 ≤ 1 / ε := (le_div_iff₀ hε).2 (by simpa only [one_mul] using hεone)
    dsimp only [L]
    linarith [Real.log_nonneg hx]
  have hA : 1 ≤ A := by
    dsimp only [A]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hell)
      (one_le_pow₀ hL)
  have hb : 1 ≤ b := by
    dsimp only [b]
    exact (le_div_iff₀ hε).2
      (by simpa only [one_mul] using hεone.trans (one_le_mul_of_one_le_of_one_le hR hN))
  have hm : (m : ℝ) ≤ A := by
    simpa only [m, A, K, L, Nat.cast_mul, Nat.cast_ofNat] using
      stateSketch_nested_phase_count_le hC hell hε hεone hg hgUpper hqUpper
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  have hceil : (⌈z⌉₊ : ℝ) ≤ z + 1 := (Nat.ceil_lt_add_one hz).le
  have hqsq : (m : ℝ) ^ 2 ≤ A ^ 2 :=
    (sq_le_sq₀ (Nat.cast_nonneg _) (zero_le_one.trans hA)).2 hm
  have hlin : (m : ℝ) ≤ b * A ^ 2 := by
    apply hm.trans
    calc A ≤ A ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right (by linarith) hA
    _ ≤ b * A ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (sq_nonneg A)
  have hper : 6 * a * R * N * (m : ℝ) / ε = z := by dsimp only [z, b]; ring
  change ((m * ⌈6 * a * R * N * (m : ℝ) / ε⌉₊ : ℕ) : ℝ) ≤ _
  rw [hper, Nat.cast_mul]
  calc
    (m : ℝ) * (⌈z⌉₊ : ℝ) ≤ m * (z + 1) :=
      mul_le_mul_of_nonneg_left hceil (Nat.cast_nonneg _)
    _ = 6 * a * b * (m : ℝ) ^ 2 + m := by dsimp only [z]; ring
    _ ≤ 6 * a * b * A ^ 2 + b * A ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hqsq (by positivity)) hlin
    _ = _ := by dsimp only [A, b]; ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
