module

/-
Copyright (c) 2026. All rights reserved.
-/
public import QuantumMachineLearning.QuantumParameterGeneration.Moments
/-!
# Δ_A 边界的 XOR 分离（round 26，命题 1c 的有限计算件）

§L round 26 命题 1(c) 的 Lean 落点：**成对匹配不控制 Δ_A**。

记录空间 `Om3 = Bool × Bool × Bool`（z_j = +1 ↔ 第 j 位 false），
算术取 ℚ。两条律：

* `massUni`：均匀律（8 原子各 1/8）；
* `massXor`：XOR 律（z₃ = z₁·z₂ ⟺ b₃ = b₁ ^^ b₂，4 原子各 1/4）。

主定理 `xor_separation`：两律的**全部单点与两点矩相等**（全零），
而观测前两坐标、目标 z₃ 时 `deltaA massUni = 0` 与
`deltaA massXor = 1 / 2`（本设定最大分离）。`deltaA` 按 Bayes 表
定义（配对精度 − re-pair 边际精度，空单元按 0 贡献），非为结论
裁剪。一般恒等式与噪声单调性（命题 1a）的解析形式留在 TeX。
-/

@[expose] public section

namespace Qatlib.QuantumParameterGeneration

section DeltaABoundary

/-- 有限世界：3 个 ±1 坐标（false ↔ +1）。 -/
abbrev Om3 := Bool × Bool × Bool

/-- 位到 ±1。 -/
def zOf : Bool → ℚ := fun b => if b then -1 else 1

def z0 (ω : Om3) : ℚ := zOf ω.1
def z1 (ω : Om3) : ℚ := zOf ω.2.1
def z2 (ω : Om3) : ℚ := zOf ω.2.2

/-- 均匀律。 -/
def massUni : Om3 → ℚ := fun _ => 1 / 8

/-- XOR 律：z₃ = z₁·z₂（即 b₃ = b₁ ^^ b₂），4 原子各 1/4。 -/
def massXor : Om3 → ℚ := fun ω =>
  if ω.2.2 = (ω.1 ^^ ω.2.1) then 1 / 4 else 0

/-- 观测：前两坐标。 -/
def obsV (ω : Om3) : Bool × Bool := (ω.1, ω.2.1)

/-- 单元概率 P(obs = x)。 -/
def pCell (q : Om3 → ℚ) (x : Bool × Bool) : ℚ :=
  ∑ ω : Om3, q ω * (if obsV ω = x then 1 else 0)

/-- 单元内目标条件质量（无噪；τ 取 ±1）。 -/
def pCellT (q : Om3 → ℚ) (x : Bool × Bool) (τ : ℚ) : ℚ :=
  ∑ ω : Om3, q ω * (if obsV ω = x ∧ z2 ω = τ then 1 else 0)

/-- 配对 Bayes 精度（空单元按 0 贡献）。 -/
def accPaired (q : Om3 → ℚ) : ℚ :=
  ∑ x : Bool × Bool,
    if pCell q x = 0 then 0
    else pCell q x * max (pCellT q x 1) (pCellT q x (-1)) / pCell q x

/-- re-pair：边际最优精度。 -/
def accRepair (q : Om3 → ℚ) : ℚ :=
  max (∑ ω : Om3, q ω * (if z2 ω = 1 then 1 else 0))
      (∑ ω : Om3, q ω * (if z2 ω = -1 then 1 else 0))

/-- Δ_A（Bayes 表配对 − re-pair）。 -/
def deltaA (q : Om3 → ℚ) : ℚ := accPaired q - accRepair q

theorem massUni_sum : ∑ ω : Om3, massUni ω = 1 := by
  simp [massUni]

theorem massXor_sum : ∑ ω : Om3, massXor ω = 1 := by
  simp [massXor, Fintype.sum_prod_type]; norm_num

theorem pCell_uni (x : Bool × Bool) : pCell massUni x = 1 / 4 := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;>
    simp [pCell, obsV, massUni, Fintype.sum_prod_type] <;>
    norm_num

theorem pCell_xor (x : Bool × Bool) : pCell massXor x = 1 / 4 := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;>
    simp [pCell, obsV, massXor, Fintype.sum_prod_type]

theorem moments_uni :
    (∑ ω : Om3, massUni ω * z0 ω = 0) ∧
    (∑ ω : Om3, massUni ω * z1 ω = 0) ∧
    (∑ ω : Om3, massUni ω * z2 ω = 0) ∧
    (∑ ω : Om3, massUni ω * (z0 ω * z1 ω) = 0) ∧
    (∑ ω : Om3, massUni ω * (z0 ω * z2 ω) = 0) ∧
    (∑ ω : Om3, massUni ω * (z1 ω * z2 ω) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [massUni, z0, z1, z2, zOf, Fintype.sum_prod_type]
  all_goals norm_num

theorem moments_xor :
    (∑ ω : Om3, massXor ω * z0 ω = 0) ∧
    (∑ ω : Om3, massXor ω * z1 ω = 0) ∧
    (∑ ω : Om3, massXor ω * z2 ω = 0) ∧
    (∑ ω : Om3, massXor ω * (z0 ω * z1 ω) = 0) ∧
    (∑ ω : Om3, massXor ω * (z0 ω * z2 ω) = 0) ∧
    (∑ ω : Om3, massXor ω * (z1 ω * z2 ω) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [massXor, z0, z1, z2, zOf, Fintype.sum_prod_type]

theorem deltaA_massUni : deltaA massUni = 0 := by
  simp only [deltaA, accPaired, accRepair, pCell_uni, pCellT, obsV,
    massUni, z2, zOf, Fintype.sum_prod_type]
  norm_num

theorem deltaA_massXor : deltaA massXor = 1 / 2 := by
  simp only [deltaA, accPaired, accRepair, pCell_xor, pCellT, obsV,
    massXor, z2, zOf, Fintype.sum_prod_type]
  norm_num

/-- 主定理：同 1–2 阶矩轮廓（全零）下 Δ_A 最大分离（0 vs 1/2）。 -/
theorem xor_separation :
    (∑ ω : Om3, massUni ω * z0 ω = ∑ ω : Om3, massXor ω * z0 ω) ∧
    (∑ ω : Om3, massUni ω * z1 ω = ∑ ω : Om3, massXor ω * z1 ω) ∧
    (∑ ω : Om3, massUni ω * z2 ω = ∑ ω : Om3, massXor ω * z2 ω) ∧
    (∑ ω : Om3, massUni ω * (z0 ω * z1 ω) =
      ∑ ω : Om3, massXor ω * (z0 ω * z1 ω)) ∧
    (∑ ω : Om3, massUni ω * (z0 ω * z2 ω) =
      ∑ ω : Om3, massXor ω * (z0 ω * z2 ω)) ∧
    (∑ ω : Om3, massUni ω * (z1 ω * z2 ω) =
      ∑ ω : Om3, massXor ω * (z1 ω * z2 ω)) ∧
    deltaA massUni = 0 ∧ deltaA massXor = 1 / 2 :=
  ⟨by rw [moments_uni.1, moments_xor.1],
    by rw [moments_uni.2.1, moments_xor.2.1],
    by rw [moments_uni.2.2.1, moments_xor.2.2.1],
    by rw [moments_uni.2.2.2.1, moments_xor.2.2.2.1],
    by rw [moments_uni.2.2.2.2.1, moments_xor.2.2.2.2.1],
    by rw [moments_uni.2.2.2.2.2, moments_xor.2.2.2.2.2],
    deltaA_massUni, deltaA_massXor⟩

end DeltaABoundary

end Qatlib.QuantumParameterGeneration
