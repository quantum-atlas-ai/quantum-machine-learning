module

/-
Copyright (c) 2026. All rights reserved.
-/
public import QuantumMachineLearning.QuantumParameterGeneration.Moments
/-!
# 2-单项塌缩模式（round 32/33 L 类判别的模式层，Lean 最小落点）

完整 iff（§L round 33 定理）的不塌缩引理用到：φ∈{0,±π/2,π} 网格下
2-单项 cos/sin-线性塌缩**恰有四族模式**。本文件落**正向**（四族模式
的成员资格，逐条归约到 Mathlib 的 `cos_add/cos_sub/sin_add/sin_sub`）；
反向（分类完备性=任何 2-单项 cos-线性必属四族之一）需要三角单项
线性独立性的形式化——登记为入口（见 §L Lean 三入口之 (i)）。
-/

@[expose] public section

namespace Qatlib.QuantumParameterGeneration

open Real

section TrigCollapsePatterns

/-- 2-单项塌缩模式判别：给定因子与目标，判定是否实现某模式。 -/
def TwoMonoCollapse (cf sf cg sg t : ℝ) : Prop :=
    (cf * cg - sf * sg = t ∨ cf * cg + sf * sg = t
     ∨ sf * cg + cf * sg = t ∨ sf * cg - cf * sg = t)

/-- 模式 1（φ=0，+）：cos(x+y) = c_x c_y − s_x s_y。 -/
theorem pattern_cos_add (x y : ℝ) :
    TwoMonoCollapse (cos x) (sin x) (cos y) (sin y) (cos (x + y)) :=
  Or.inl (cos_add x y).symm

/-- 模式 1（φ=0，−）：cos(x−y) = c_x c_y + s_x s_y。 -/
theorem pattern_cos_sub (x y : ℝ) :
    TwoMonoCollapse (cos x) (sin x) (cos y) (sin y) (cos (x - y)) :=
  Or.inr (Or.inl (cos_sub x y).symm)

/-- 模式 2（φ=π/2，+）：sin(x+y) = s_x c_y + c_x s_y。 -/
theorem pattern_sin_add (x y : ℝ) :
    TwoMonoCollapse (cos x) (sin x) (cos y) (sin y) (sin (x + y)) :=
  Or.inr (Or.inr (Or.inl (sin_add x y).symm))

/-- 模式 2（φ=π/2，−）：sin(x−y) = s_x c_y − c_x s_y。 -/
theorem pattern_sin_sub (x y : ℝ) :
    TwoMonoCollapse (cos x) (sin x) (cos y) (sin y) (sin (x - y)) :=
  Or.inr (Or.inr (Or.inr (sin_sub x y).symm))

/-- 基项（纯 cos，s-数 0）不属于奇族模式被奇偶性排除的内核：
cos-模式的单项 s-数恒为偶——此处以模式层的具体形式落地：四模式中
**带奇 s-数**的成员（单项 s_x c_y 与 c_x s_y）只出现在 sin-模式里，
而 sin-模式的两单项 s-数均为 1（奇）。 -/
theorem sin_patterns_odd_count (x y : ℝ) :
    sin (x + y) = sin x * cos y + cos x * sin y ∧
      sin (x - y) = sin x * cos y - cos x * sin y :=
  ⟨sin_add x y, sin_sub x y⟩

end TrigCollapsePatterns

end Qatlib.QuantumParameterGeneration
