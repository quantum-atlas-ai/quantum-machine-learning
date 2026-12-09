module

public import QuantumMachineLearning.Papers.InformationBounds21.SignedPauliEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!

# Explicit copy counts for the two-stage Pauli estimator

This file records a transparent arithmetic bound for the explicit ceilings used
by `SignedPauliEstimate`.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

noncomputable section
@[expose] public section

/-- Bell pairs requested by the explicit two-stage schedule. -/
def pauliCopyPairs (k : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈162 * Real.log ((4 * (k : ℝ)) / δ) / ε ^ 4⌉₊

/-- Retained sign-readout copies requested by the same schedule. -/
def pauliCopyRetained (k : ℕ) (ε δ : ℝ) : ℕ :=
  ⌈18 * Real.log ((16 * (k : ℝ)) / δ) / ε ^ 2⌉₊

/-- The ceilings are the copy counts of the actual two-stage estimator. -/
theorem pauliCopyCounts_eq_schedule (k : ℕ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    pauliCopyPairs k ε δ = ⌈2 * Real.log ((2 * (k : ℝ)) / (δ / 2)) / (ε / 3) ^ 4⌉₊ ∧
    pauliCopyRetained k ε δ = ⌈2 * Real.log ((8 * (k : ℝ)) / (δ / 2)) / (ε / 3) ^ 2⌉₊ := by
  have hp : (2 * (k : ℝ)) / (δ / 2) = (4 * (k : ℝ)) / δ := by
    field_simp [hδ.ne']
    ring
  have hr : (8 * (k : ℝ)) / (δ / 2) = (16 * (k : ℝ)) / δ := by
    field_simp [hδ.ne']
    ring
  constructor
  · rw [pauliCopyPairs, hp]
    congr 1
    field_simp [hε.ne']
    ring
  · rw [pauliCopyRetained, hr]
    congr 1
    field_simp [hε.ne']
    ring

/-- The two-stage schedule uses at most `350 log(16k/δ)/ε^4` copies. -/
theorem pauliCopyCount_le {k : ℕ} (hk : 1 ≤ k) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 * (pauliCopyPairs k ε δ : ℝ) + pauliCopyRetained k ε δ ≤
      350 * Real.log ((16 * (k : ℝ)) / δ) / ε ^ 4 := by
  let L := Real.log ((16 * (k : ℝ)) / δ)
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have harg4 : (1 : ℝ) < (4 * (k : ℝ)) / δ :=
    (one_lt_div hδ).mpr (by linarith)
  have harg16 : (2 : ℝ) ≤ (16 * (k : ℝ)) / δ :=
    (le_div_iff₀ hδ).mpr (by linarith)
  have hL : (1 / 2 : ℝ) ≤ L := by
    calc
      _ = 1 - (2 : ℝ)⁻¹ := by norm_num
      _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
      _ ≤ L := Real.log_le_log (by norm_num) harg16
  have hlog4 : Real.log ((4 * (k : ℝ)) / δ) ≤ L :=
    Real.log_le_log (lt_trans zero_lt_one harg4)
      (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hpairs : (pauliCopyPairs k ε δ : ℝ) ≤
      162 * Real.log ((4 * (k : ℝ)) / δ) / ε ^ 4 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg
      (mul_nonneg (by norm_num) (Real.log_pos harg4).le) (pow_nonneg hε.le 4))).le
  have hretained : (pauliCopyRetained k ε δ : ℝ) ≤ 18 * L / ε ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg
      (mul_nonneg (by norm_num) (by linarith : 0 ≤ L)) (pow_nonneg hε.le 2))).le
  have hp : (pauliCopyPairs k ε δ : ℝ) * ε ^ 4 ≤
      162 * Real.log ((4 * (k : ℝ)) / δ) + ε ^ 4 := by
    calc
      _ ≤ (162 * Real.log ((4 * (k : ℝ)) / δ) / ε ^ 4 + 1) * ε ^ 4 :=
        mul_le_mul_of_nonneg_right hpairs (pow_nonneg hε.le 4)
      _ = _ := by rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 4 hε.ne'), one_mul]
  have hr : (pauliCopyRetained k ε δ : ℝ) * ε ^ 4 ≤ 18 * L * ε ^ 2 + ε ^ 4 := by
    calc
      _ ≤ (18 * L / ε ^ 2 + 1) * ε ^ 4 := mul_le_mul_of_nonneg_right hretained (pow_nonneg hε.le 4)
      _ = _ := by field_simp [hε.ne']
  have hε2 : ε ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hε.le hε1 2
  have hε4 : ε ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ hε.le hε1 4
  have hretainedL : 18 * L * ε ^ 2 ≤ 18 * L :=
    mul_le_of_le_one_right (mul_nonneg (by norm_num) (by linarith : 0 ≤ L)) hε2
  apply (le_div_iff₀ (pow_pos hε 4)).mpr
  change _ ≤ 350 * L
  nlinarith [hp, hr, hlog4, hε4, hretainedL, hL]

/-- For failure probabilities at most one half, the simpler fraction loses
only an absolute constant. -/
theorem pauliCopyCount_le_fraction {k : ℕ} (hk : 1 ≤ k) {ε δ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2) :
    2 * (pauliCopyPairs k ε δ : ℝ) + pauliCopyRetained k ε δ ≤
      2000 * Real.log ((k : ℝ) / δ) / ε ^ 4 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h := pauliCopyCount_le hk hε hε1 hδ (hδhalf.trans (by norm_num))
  have hlog : Real.log ((16 * (k : ℝ)) / δ) =
      Real.log ((k : ℝ) / δ) + 4 * Real.log 2 := by
    have harg : (16 * (k : ℝ)) / δ = 16 * ((k : ℝ) / δ) := by
      ring
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [harg, Real.log_mul (by norm_num) (by positivity), h16, Real.log_pow]
    ring
  have hkδ : (2 : ℝ) ≤ (k : ℝ) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have hlog2le : Real.log 2 ≤ Real.log ((k : ℝ) / δ) :=
    Real.log_le_log (by norm_num) hkδ
  have hlogRpos : 0 < Real.log ((k : ℝ) / δ) :=
    Real.log_pos ((by norm_num : (1 : ℝ) < 2).trans_le hkδ)
  rw [hlog] at h
  rw [le_div_iff₀ (pow_pos hε 4)] at h ⊢
  nlinarith [h, hlog2le, hlogRpos]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
