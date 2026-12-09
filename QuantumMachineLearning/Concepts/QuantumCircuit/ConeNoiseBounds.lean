module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Tactic

/-!
A square-box upper bound for a finite lattice L1 ball and scalar depolarizing-factor monotonicity. Causal-cone inclusion, the exact lattice-ball count and a physical noise-channel bridge are not established here.

Preserved from qpg-23 `74eefc930c2f06d59e22d2620990ccdcc4c2856f`, `OPEN-QUESTIONS/quantum-parameter-generation/experiments/qk-lean/L5_ConeNoise.lean`.
Historical finite checks and scalar identities retain their original mathematical scope.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumMachineLearning.Concepts.QuantumCircuit.ConeNoiseBounds

open Finset

/-- The finite lattice L1 ball, explicitly restricted to its bounding square. -/
noncomputable def ball2 (d : ℕ) : Finset (ℤ × ℤ) :=
  Finset.filter (fun p => p.1.natAbs + p.2.natAbs ≤ d)
    (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ))

/-- The lattice ball has at most the cardinality of its bounding square. -/
theorem ball2_card_le (d : ℕ) : (ball2 d).card ≤ (2 * d + 1) ^ 2 := by
  have hsub : ball2 d ⊆ (Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ)) :=
    Finset.filter_subset _ _
  refine le_trans (Finset.card_le_card hsub) ?_
  rw [Finset.card_product]
  have key : ((d : ℤ) + 1 - -(d : ℤ)).toNat = 2 * d + 1 := by
    have hnn : 0 ≤ (d : ℤ) + 1 - -(d : ℤ) := by omega
    have := Int.toNat_of_nonneg hnn
    push_cast at this
    omega
  simp only [Int.card_Icc]
  rw [key]
  exact le_of_eq (by ring)

/-- A scalar factor in the unit interval has nonincreasing consecutive powers. -/
theorem pow_one_sub_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    (1 - q) ^ (k + 1) ≤ (1 - q) ^ k := by
  have h1q : 0 ≤ 1 - q := by linarith
  have : (1 - q) ^ (k + 1) = (1 - q) ^ k * (1 - q) := by ring
  rw [this]
  calc (1 - q) ^ k * (1 - q) ≤ (1 - q) ^ k * 1 := by
        apply mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg h1q k)
    _ = (1 - q) ^ k := by ring

/-- Increasing the exponent of a scalar factor in the unit interval cannot increase its value. -/
theorem pow_one_sub_anti_mono {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m N : ℕ}
    (h : m ≤ N) : (1 - q) ^ N ≤ (1 - q) ^ m := by
  induction N with
  | zero =>
      have hm : m = 0 := by omega
      rw [hm]
  | succ n ih =>
    have step : (1 - q) ^ (n + 1) ≤ (1 - q) ^ n := pow_one_sub_le hq0 hq1 n
    rcases Nat.lt_or_ge m (n + 1) with hlt | hge
    · have hmn : m ≤ n := by omega
      exact le_trans step (ih hmn)
    · have hm : m = n + 1 := by omega
      rw [hm]

-- R141-C1：公理闭包自证（编译即输出）
#print axioms ball2_card_le
#print axioms pow_one_sub_le
#print axioms pow_one_sub_anti_mono

end QuantumMachineLearning.Concepts.QuantumCircuit.ConeNoiseBounds
