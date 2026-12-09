module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Explicit allocation for the D.25 output accuracy

The two ceiling allocations are positive even when `a = 0`. They budget
for the sampled windows, deterministic preparation, and two preprocessing
failure events.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

noncomputable section
@[expose] public section

private theorem positiveCeil_le_add_one {r : ℝ} (hr : 0 ≤ r) :
    ((max 1 ⌈r⌉₊ : ℕ) : ℝ) ≤ r + 1 := by
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (le_add_of_nonneg_left hr) (Nat.ceil_lt_add_one hr).le

/-- The explicit D.25 accuracy allocation has positive counts, consumes at
most the total error, and has the required explicit count bound. -/
theorem stateSketchExplicitAccuracyAllocation {Q : ℕ} {a ε : ℝ}
    (hQ : 0 < Q) (ha : 0 ≤ a) (hε : 0 < ε) :
    let M₀ := max 1 ⌈32 * a / ε⌉₊
    let M := max 1 ⌈24 * a * (Q : ℝ) / ε⌉₊
    let εwin := ε / (4 * (Q : ℝ))
    0 < M₀ ∧ 0 < M ∧ 0 < εwin ∧
      6 * a / εwin ≤ (M : ℝ) ∧
      ((Q : ℝ) * εwin + 2 * (ε / 8) + 2 * (ε / 8) + 8 * a / (M₀ : ℝ)) ≤ ε ∧
      ((M₀ + Q * M : ℕ) : ℝ) ≤ 1 + (Q : ℝ) + 32 * a / ε + 24 * a * (Q : ℝ) ^ 2 / ε := by
  let M₀ := max 1 ⌈32 * a / ε⌉₊
  let M := max 1 ⌈24 * a * (Q : ℝ) / ε⌉₊
  let εwin := ε / (4 * (Q : ℝ))
  have hQpos : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hM₀ : 1 ≤ M₀ := le_max_left _ _
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀real : 32 * a / ε ≤ (M₀ : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast le_max_right _ _)
  have hMreal : 24 * a * (Q : ℝ) / ε ≤ (M : ℝ) := (Nat.le_ceil _).trans (by
    exact_mod_cast le_max_right _ _)
  have hεwinpos : 0 < εwin := by dsimp only [εwin]; positivity
  have hwindow : 6 * a / εwin ≤ (M : ℝ) := by
    have hexpr : 6 * a / εwin = 24 * a * (Q : ℝ) / ε := by
      dsimp only [εwin]
      field_simp [hQpos.ne', hε.ne']
      ring
    rw [hexpr]
    exact hMreal
  have hM₀pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (show 0 < M₀ from hM₀)
  have hleft : 8 * a / (M₀ : ℝ) ≤ ε / 4 := by
    rw [div_le_iff₀ hM₀pos]
    calc
      8 * a = (ε / 4) * (32 * a / ε) := by
        field_simp [hε.ne']
        ring
      _ ≤ (ε / 4) * (M₀ : ℝ) := mul_le_mul_of_nonneg_left hM₀real (by positivity)
  have hbudget : ((Q : ℝ) * εwin + 2 * (ε / 8) + 2 * (ε / 8) + 8 * a / (M₀ : ℝ)) ≤ ε := by
    calc
      (Q : ℝ) * εwin + 2 * (ε / 8) + 2 * (ε / 8) + 8 * a / (M₀ : ℝ)
          ≤ (Q : ℝ) * εwin + 2 * (ε / 8) + 2 * (ε / 8) + ε / 4 := by
        exact add_le_add (le_refl _) hleft
      _ = ε := by
        dsimp only [εwin]
        field_simp [hQpos.ne']
        ring
  have hcount : ((M₀ + Q * M : ℕ) : ℝ) ≤
      1 + (Q : ℝ) + 32 * a / ε + 24 * a * (Q : ℝ) ^ 2 / ε := by
    have hM₀cast : (M₀ : ℝ) ≤ 32 * a / ε + 1 := positiveCeil_le_add_one (by positivity)
    have hMcast : (M : ℝ) ≤ 24 * a * (Q : ℝ) / ε + 1 :=
      positiveCeil_le_add_one (by positivity)
    have hQM : (Q : ℝ) * (M : ℝ) ≤ 24 * a * (Q : ℝ) ^ 2 / ε + (Q : ℝ) := by
      calc
        (Q : ℝ) * (M : ℝ) ≤ (Q : ℝ) * (24 * a * (Q : ℝ) / ε + 1) :=
          mul_le_mul_of_nonneg_left hMcast hQpos.le
        _ = 24 * a * (Q : ℝ) ^ 2 / ε + (Q : ℝ) := by ring
    push_cast
    calc
      (M₀ : ℝ) + (Q : ℝ) * (M : ℝ) ≤
          (32 * a / ε + 1) + (24 * a * (Q : ℝ) ^ 2 / ε + (Q : ℝ)) :=
        add_le_add hM₀cast hQM
      _ = 1 + (Q : ℝ) + 32 * a / ε + 24 * a * (Q : ℝ) ^ 2 / ε := by ring
  exact ⟨hM₀, hM, hεwinpos, hwindow, hbudget, hcount⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
