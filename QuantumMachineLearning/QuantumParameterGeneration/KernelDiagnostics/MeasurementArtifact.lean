module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
Two rational four-cell probability tables with equal one-bit marginals and different parity expectations. No Hilbert-space state or physical measurement bridge is claimed.

Preserved from qpg-23 `74eefc930c2f06d59e22d2620990ccdcc4c2856f`, `OPEN-QUESTIONS/quantum-parameter-generation/experiments/qk-lean/L2p_MeasurementArtifact.lean`.
Historical finite checks and scalar identities retain their original mathematical scope.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifact

/-- The fixed rational bias of the two probability tables. -/
def eps : ℚ := 1/2

/-- The four signs of the two-bit parity statistic. -/
def s : Fin 4 → ℚ := ![1, -1, -1, 1]

/-- The rational four-cell table indexed by a binary label. -/
def ρ (y : Fin 2) (i : Fin 4) : ℚ :=
  (1 + (if y = 0 then 1 else -1) * eps * s i) / 4

/-- The table for label zero. -/
def r0 : Fin 4 → ℚ := fun i => ρ 0 i
/-- The table for label one. -/
def r1 : Fin 4 → ℚ := fun i => ρ 1 i

-- 具体值验证
example : r0 0 = 3/8 := by simp [r0, ρ, s, eps]; norm_num
example : r0 1 = 1/8 := by simp [r0, ρ, s, eps]; norm_num
example : r0 2 = 1/8 := by simp [r0, ρ, s, eps]; norm_num
example : r0 3 = 3/8 := by simp [r0, ρ, s, eps]; norm_num
example : r1 0 = 1/8 := by simp [r1, ρ, s, eps]; norm_num
example : r1 1 = 3/8 := by simp [r1, ρ, s, eps]; norm_num
example : r1 2 = 3/8 := by simp [r1, ρ, s, eps]; norm_num
example : r1 3 = 1/8 := by simp [r1, ρ, s, eps]; norm_num

-- (a) 单比特边际相同
example : r0 0 + r0 1 = 1/2 := by simp [r0, ρ, s, eps]; norm_num
example : r1 0 + r1 1 = 1/2 := by simp [r1, ρ, s, eps]; norm_num
example : r0 2 + r0 3 = 1/2 := by simp [r0, ρ, s, eps]; norm_num
example : r1 2 + r1 3 = 1/2 := by simp [r1, ρ, s, eps]; norm_num
example : r0 0 + r0 2 = 1/2 := by simp [r0, ρ, s, eps]; norm_num
example : r1 0 + r1 2 = 1/2 := by simp [r1, ρ, s, eps]; norm_num
example : r0 1 + r0 3 = 1/2 := by simp [r0, ρ, s, eps]; norm_num
example : r1 1 + r1 3 = 1/2 := by simp [r1, ρ, s, eps]; norm_num

/-- The two row marginals agree for the two tables. -/
theorem qubit0_marginals_equal :
    r0 0 + r0 1 = r1 0 + r1 1 ∧ r0 2 + r0 3 = r1 2 + r1 3 := by
  simp [r0, r1, ρ, s, eps]; norm_num

/-- The two column marginals agree for the two tables. -/
theorem qubit1_marginals_equal :
    r0 0 + r0 2 = r1 0 + r1 2 ∧ r0 1 + r0 3 = r1 1 + r1 3 := by
  simp [r0, r1, ρ, s, eps]; norm_num

-- ρ₀ ≠ ρ₁（逐分量不同）
example : r0 0 ≠ r1 0 := by simp [r0, r1, ρ, s, eps]; norm_num

-- (c) XZ 乘积基期望可区分
/-- The alternating-sign expectation of a rational four-cell table. -/
def xzE (r : Fin 4 → ℚ) : ℚ := r 0 - r 1 - r 2 + r 3

example : xzE r0 = 1/2 := by simp [xzE, r0, ρ, s, eps]; norm_num
example : xzE r1 = -1/2 := by simp [xzE, r1, ρ, s, eps]; norm_num

/-- The parity expectations of the two tables differ. -/
theorem xz_distinguishes : xzE r0 ≠ xzE r1 := by
  simp [xzE, r0, r1, ρ, s, eps]; norm_num

/-- The two indicated marginals agree while the parity expectations differ. -/
theorem measurement_artifact :
    (r0 0 + r0 1 = r1 0 + r1 1)   -- q0 边际相同
    ∧ (r0 0 + r0 2 = r1 0 + r1 2) -- q1 边际相同
    ∧ (xzE r0 ≠ xzE r1)           -- XZ 可辨
    := by
  refine ⟨?_, ?_, ?_⟩
  · simp [r0, r1, ρ, s, eps]; norm_num
  · simp [r0, r1, ρ, s, eps]; norm_num
  · simp [xzE, r0, r1, ρ, s, eps]; norm_num

-- 半正定
example : ∀ i, (0:ℚ) ≤ r0 i := by
  intro i; fin_cases i <;> simp [r0, ρ, s, eps] <;> norm_num
example : ∀ i, (0:ℚ) ≤ r1 i := by
  intro i; fin_cases i <;> simp [r1, ρ, s, eps] <;> norm_num

-- 归一化
example : r0 0 + r0 1 + r0 2 + r0 3 = 1 := by
  simp [r0, ρ, s, eps]; norm_num
example : r1 0 + r1 1 + r1 2 + r1 3 = 1 := by
  simp [r1, ρ, s, eps]; norm_num

end QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifact
