module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryFlag
public import QuantumMachineLearning.Papers.MassiveData26.ForrelationBinaryScan
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform quantum resources for the E.39 Forrelation promise

The compiled output-bit circuit uses the consecutive binary scan.
Its gate bound holds for all positive address widths and block counts,
while retaining logarithmic block workspace and the exact query budget.
-/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 4096

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Foundations.PureStateMath

noncomputable section
@[expose] public section

/-- The binary address width fits within the number of nonzero block labels. -/
theorem forrelation_binary_block_width_le (k : ℕ) : Nat.size k ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-- With a consecutive block scan, the full circuit cost is linear in
the address width times the source query budget, with a uniform constant. -/
theorem forrelation_scan_output_gate_budget (n k m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    forrelationTerminalGateCost n k +
      forrelationCompiledBudgetOf n k m (2 + (k + 1) * n + 2 * k + Nat.size k + n) + 1 ≤
      13000 * (m * (k + 1) * n) := by
  let K := k + 1
  let N := K * n
  have hK : K ≤ N := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left K (show 1 ≤ n from hn)
  have hnN : n ≤ N := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right n (show 1 ≤ K by dsimp [K]; omega)
  have hN : 0 < N := lt_of_lt_of_le hn hnN
  have hkN : k ≤ N := (Nat.le_succ k).trans hK
  have hw : Nat.size k ≤ N := (forrelation_binary_block_width_le k).trans hkN
  have hbody : 2 + (k + 1) * n + 2 * k + Nat.size k + n ≤ 7 * N := by
    change 2 + N + 2 * k + Nat.size k + n ≤ 7 * N
    omega
  have hphase : forrelationQsvtPhaseCost n k ≤ 2887 * N := by
    unfold forrelationQsvtPhaseCost
    omega
  have hterm : forrelationTerminalGateCost n k + 1 ≤ 3608 * N := by
    unfold forrelationTerminalGateCost
    omega
  have hm3 : 2 * m + 1 ≤ 3 * m := by omega
  have hmult : N ≤ m * N := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right N (show 1 ≤ m from hm)
  unfold forrelationCompiledBudgetOf
  calc
    _ = (forrelationTerminalGateCost n k + 1) +
        (forrelationQsvtPhaseCost n k * (2 * m + 1) +
          (2 * m) * (2 + (k + 1) * n + 2 * k + Nat.size k + n)) := by ring
    _ ≤ 3608 * N + ((2887 * N) * (3 * m) + (2 * m) * (7 * N)) :=
      Nat.add_le_add hterm (Nat.add_le_add (Nat.mul_le_mul hphase hm3) (Nat.mul_le_mul_left _ hbody))
    _ ≤ 3608 * (m * N) + ((2887 * N) * (3 * m) + (2 * m) * (7 * N)) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hmult) _
    _ = 12283 * (m * N) := by ring
    _ ≤ _ := by
      change 12283 * (m * (K * n)) ≤ 13000 * (m * K * n)
      rw [Nat.mul_assoc m]
      exact Nat.mul_le_mul_right _ (by decide)

/-- The natural rounding in the source schedule is absorbed by a fixed
constant in the error dependence, uniformly in the block count. -/
theorem forrelation_source_gap_schedule_upper (k : ℕ) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    (⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊ : ℝ) ≤
      98 * ((2 : ℝ) ^ (10 * (k + 1)) * Real.log (1 / η)) := by
  let Y : ℝ := (2 : ℝ) ^ (10 * (k + 1))
  let L := Real.log (1 / η)
  have htwo : (2 : ℝ) ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    linarith
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) htwo
  have hhalf : (1 : ℝ) / 2 ≤ L := by
    dsimp only [L]
    linarith [Real.log_two_gt_d9]
  have hY : 1 ≤ Y := one_le_pow₀ (by norm_num)
  have hYL : L ≤ Y * L := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hY (by linarith : 0 ≤ L)
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hgap : Real.log (4 / η) ≤ 3 * L := by
    rw [show 4 / η = 4 * (1 / η) by ring, Real.log_mul (by norm_num) (by positivity), hfour]
    dsimp only [L] at *
    linarith
  have h0 : 0 ≤ 32 * Real.log (4 / η) * Y := by
    have h4 : 1 ≤ 4 / η := by rw [le_div_iff₀ hη]; linarith
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg h4)) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 32)) (by linarith : 0 ≤ Y)
  have hrnd := (Nat.ceil_lt_add_one h0).le
  change (⌈32 * Real.log (4 / η) * Y⌉₊ : ℝ) ≤ 98 * (Y * L)
  nlinarith

/-- A fixed elementary-gate circuit decides the source promise on one
output bit with the stated exact query count, a uniform gate bound,
and logarithmic block-address workspace. -/
theorem forrelation_binary_uniform_output_word (n k : ℕ) (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
    Fintype.card (ForrelationOutputWorkspace n k) = 2 ^ (Nat.size k + n + 4) ∧
    ∃ word : List (AdjointStep (ForrelationOutputWorkspace n k)),
      WellFormedAdjointCircuit word ∧ adjointQueryCount word = 2 * m * (k + 1) ∧
      adjointGateCount word ≤ 13000 * (m * (k + 1) * n) ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := parallelOracle (forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o)))
        let probability := MeasureProb
          (ApplyGate (evaluate oracle word) (TensorState (Ket false) (forrelationCompiledZero n k)))
          (forrelationOutputTrue n k)
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  let B := 2 + (k + 1) * n + 2 * k + Nat.size k + n
  have hword : ForrelationBinaryQueryBody n k B :=
    ⟨forrelationBinaryScanWord n k, forrelation_binary_scan_word n k⟩
  obtain ⟨word, hw, hq, hg, hr⟩ := forrelation_binary_local_output_word_of_body n k B hη hη₁ hword
  have hm := (forrelation_source_gap_budget k hη hη₁).2.1
  exact ⟨forrelation_binary_local_output_workspace n k, word, hw, hq,
    hg.trans (forrelation_scan_output_gate_budget n k _ hn hm), hr⟩

/-- The quantum upper bound of E.39 with explicit constants in the
claimed dependence on the block count, address width and target error. -/
theorem forrelation_binary_quantum_upper (n k : ℕ) (hn : 0 < n)
    {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1 / 3) :
    let δ := ((2 : ℝ) ^ (5 * (k + 1)))⁻¹
    let scale := (2 : ℝ) ^ (10 * (k + 1)) * Real.log (1 / η)
    Fintype.card (ForrelationOutputWorkspace n k) ≤ 2 ^ (n + (k + 1) + 4) ∧
    ∃ word : List (AdjointStep (ForrelationOutputWorkspace n k)),
      WellFormedAdjointCircuit word ∧
      (adjointQueryCount word : ℝ) ≤ 196 * ((k + 1 : ℕ) : ℝ) * scale ∧
      (adjointGateCount word : ℝ) ≤ 1274000 * ((k + 1 : ℕ) : ℝ) * n * scale ∧
      ∀ o : Fin ((k + 1) * 2 ^ n) → Bool, o ∈ forrelationOraclePromise n (k + 1) δ →
        let oracle := parallelOracle (forrelationWorkLift (parallelOracle (forrelationBinaryOracle n k o)))
        let probability := MeasureProb
          (ApplyGate (evaluate oracle word) (TensorState (Ket false) (forrelationCompiledZero n k)))
          (forrelationOutputTrue n k)
        (forrelationOracleLabel n (k + 1) δ o = false → probability ≤ η) ∧
        (forrelationOracleLabel n (k + 1) δ o = true → 1 - η ≤ probability) := by
  let m := ⌈32 * Real.log (4 / η) * (2 : ℝ) ^ (10 * (k + 1))⌉₊
  let scale := (2 : ℝ) ^ (10 * (k + 1)) * Real.log (1 / η)
  obtain ⟨hspace, word, hw, hq, hg, hr⟩ := forrelation_binary_uniform_output_word n k hn hη hη₁
  have hm : (m : ℝ) ≤ 98 * scale := forrelation_source_gap_schedule_upper k hη hη₁
  change adjointQueryCount word = 2 * m * (k + 1) at hq
  change adjointGateCount word ≤ 13000 * (m * (k + 1) * n) at hg
  refine ⟨?_, word, hw, ?_, ?_, hr⟩
  · rw [hspace]
    exact Nat.pow_le_pow_right (by decide) (by have h := forrelation_binary_block_width_le k; omega)
  · have he : (adjointQueryCount word : ℝ) = 2 * m * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hq
    calc
      _ = _ := he
      _ ≤ 2 * (98 * scale) * ((k + 1 : ℕ) : ℝ) := by gcongr
      _ = _ := by ring
  · have he : (adjointGateCount word : ℝ) ≤ 13000 * (m * ((k + 1 : ℕ) : ℝ) * n) := by exact_mod_cast hg
    calc
      _ ≤ _ := he
      _ ≤ 13000 * ((98 * scale) * ((k + 1 : ℕ) : ℝ) * n) := by gcongr
      _ = _ := by ring

end
end
end QuantumMachineLearning.Papers.MassiveData26
