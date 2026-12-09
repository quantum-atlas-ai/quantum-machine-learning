module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
The rational two-by-two presentation of the measurement-artifact example. The historical library import was unused: these declarations do not assert a density-operator or partial-trace theorem.

Preserved from qpg-23 `74eefc930c2f06d59e22d2620990ccdcc4c2856f`, `OPEN-QUESTIONS/quantum-parameter-generation/experiments/qk-lean/L2p_lib.lean`.
Historical finite checks and scalar identities retain their original mathematical scope.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifactLibrary

noncomputable section
open Matrix

/-- The rational cell weights in the two-by-two presentation. -/
def rd : Fin 2 → Fin 2 → Fin 2 → ℚ :=
  fun y b c =>
    (2 + (if y.val == 0 then 1 else -1) *
          (if (b.val + c.val) % 2 == 0 then 1 else -1)) / 8

-- 与库的 PartialTrace 对应的偏迹（对角阵→行和）
/-- The row sum of the rational cell weights. -/
def ptRow (y b : Fin 2) : ℚ := rd y b 0 + rd y b 1

-- XZ 期望
/-- The alternating-sign sum of the four cells for a binary label. -/
def xzE (y : Fin 2) : ℚ :=
  rd y 0 0 - rd y 0 1 - rd y 1 0 + rd y 1 1

-- 具体值验证
example : ptRow 0 0 = 1/2 := by decide +kernel
example : ptRow 0 1 = 1/2 := by decide +kernel
example : ptRow 1 0 = 1/2 := by decide +kernel
example : ptRow 1 1 = 1/2 := by decide +kernel

-- 偏迹相等（对应库的 PartialTrace ρ₀ = PartialTrace ρ₁）
/-- Every row sum is independent of the binary label. -/
theorem ptRow_equal : ∀ b, ptRow 0 b = ptRow 1 b := by
  intro b; fin_cases b <;> decide +kernel

-- XZ 期望不同
example : xzE 0 = 1/2 := by decide +kernel
example : xzE 1 = -1/2 := by decide +kernel
/-- The alternating-sign cell sums differ between the two labels. -/
theorem xzE_diff : xzE 0 ≠ xzE 1 := by decide +kernel

-- 半正定 + 归一化（对应库的 IsDensityOperator）
example : ∀ b c, (0:ℚ) ≤ rd 0 b c := by
  intro b c; fin_cases b <;> fin_cases c <;> decide +kernel
example : ∀ b c, (0:ℚ) ≤ rd 1 b c := by
  intro b c; fin_cases b <;> fin_cases c <;> decide +kernel
example : rd 0 0 0 + rd 0 0 1 + rd 0 1 0 + rd 0 1 1 = 1 := by
  decide +kernel
example : rd 1 0 0 + rd 1 0 1 + rd 1 1 0 + rd 1 1 1 = 1 := by
  decide +kernel

/-- Equal rational row sums coexist with unequal parity expectations. -/
theorem measurement_artifact_lib :
    (∀ b, ptRow 0 b = ptRow 1 b)   -- PartialTrace ρ₀ = PartialTrace ρ₁
    ∧ (xzE 0 ≠ xzE 1)              -- Tr(X₀Z₁ ρ₀) ≠ Tr(X₀Z₁ ρ₁)
    := by
  exact ⟨ptRow_equal, xzE_diff⟩

end

end QuantumMachineLearning.QuantumParameterGeneration.KernelDiagnostics.MeasurementArtifactLibrary
