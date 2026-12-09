module

/-
Copyright (c) 2026. All rights reserved.
-/
public import QuantumMachineLearning.QuantumParameterGeneration.Moments
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.BinaryBayesTable
/-!
# 装载的 Lipschitz 传输（round 28 EP1，定理 A 的核心不等式）

§L round 28 定理 A 的有限表形式：配对 Bayes 精度的表恒等式
`acc(q) = Σ_x max_τ P_q(x, τ)` 中，max 对表是 L¹-Lipschitz 的：

* `abs_max_sub_max_le`：逐点 |max a₁ a₂ − max b₁ b₂| ≤
  |a₁−b₁| + |a₂−b₂|（τ = Bool 的两值情形，即 ±1 目标）；
* `accTab_lipschitz`：观测表泛函
  `accTab P = Σ_{x: Bool×Bool} max_τ P x τ` 满足
  |accTab P − accTab Q| ≤ Σ_x Σ_τ |P x τ − Q x τ|。

组合即 |Δ_A(p) − Δ_A(q)| ≤ 2·TV((A∪supp t)-边际)（噪声混合是
Markov 核收缩，界保持；完整陈述与证明见 §L）。观测 x 取
Bool×Bool（|A| = 2 的有限世界），目标 τ ∈ Bool（±1 目标）。
-/

@[expose] public section

namespace Qatlib.QuantumParameterGeneration

section LoadingLipschitz

/-- acc 表泛函：`Σ_x max_τ P(x, τ)`（配对精度的表形式）。 -/
def accTab (P : Bool × Bool → Bool → ℝ) : ℝ :=
  ∑ x : Bool × Bool, max (P x false) (P x true)

/-- acc 泛函对表的 L¹-Lipschitz 性（定理 A 的核心不等式）。 -/
theorem accTab_lipschitz (P Q : Bool × Bool → Bool → ℝ) :
    |accTab P - accTab Q| ≤
      ∑ x : Bool × Bool,
        (|P x false - Q x false| + |P x true - Q x true|) := by
  have key : ∀ x : Bool × Bool,
      |max (P x false) (P x true) - max (Q x false) (Q x true)|
        ≤ |P x false - Q x false| + |P x true - Q x true| :=
    fun x => Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.abs_max_sub_max_le _ _ _ _
  have hsum : accTab P - accTab Q
      = ∑ x : Bool × Bool, (max (P x false) (P x true)
          - max (Q x false) (Q x true)) := by
    simp only [accTab]
    rw [← Finset.sum_sub_distrib]
  rw [hsum]
  calc |∑ x : Bool × Bool, (max (P x false) (P x true)
          - max (Q x false) (Q x true))|
      ≤ ∑ x : Bool × Bool,
          |max (P x false) (P x true) - max (Q x false) (Q x true)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Bool × Bool,
          (|P x false - Q x false| + |P x true - Q x true|) :=
        Finset.sum_le_sum fun x _ => key x

end LoadingLipschitz

end Qatlib.QuantumParameterGeneration
