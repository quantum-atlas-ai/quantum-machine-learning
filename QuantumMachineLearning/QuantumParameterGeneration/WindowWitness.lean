module

/-
Copyright (c) 2026. All rights reserved.
-/
public import QuantumMachineLearning.QuantumParameterGeneration.Moments
/-!
# 窗口装载见证的有限模型（-17 轮，round 20）

§L 4a（任务装载见证）的 Lean 最小件：

* `bodyMarginal`：记录空间 `(Fin B → Fin S)`（B 体、S 态）上分布的
  逐体边际。
* `ablate`：**结构消融**——边际的独立耦合 `q(f) = ∏_b p_b(f b)`
  （re-pairing 的有限模型形式：保边际、毁跨体相关，后者为定义性）。
* `bodyMarginal_sum`：边际归一（交换 + 单点提取）。
* `ablate_sum`：消融律归一（`Fintype.prod_sum` 交换 + `prod_eq_one`）。

`ablate_marginal`（边际保持 `∑_{f : f b = s} ablate p f = p_b(s)`，
round 21 EP3 经 `set`-透明 + `Fintype.prod_sum` 换侧 + 改边际技巧
`m̃_b(s') = [s'=s]·p_b(s')` 落地）；装载量 Δ 的统计检验形态留在
TeX（§L 命题）。
-/

@[expose] public section

namespace Qatlib.QuantumParameterGeneration

section WindowWitness

variable {B S : ℕ}

/-- 体 b 的边际。 -/
def bodyMarginal (p : (Fin B → Fin S) → ℝ) (b : Fin B) (s : Fin S) : ℝ :=
  ∑ g : (Fin B → Fin S), if g b = s then p g else 0

/-- 结构消融：边际的独立耦合（re-pairing 的有限模型形式）。 -/
def ablate (p : (Fin B → Fin S) → ℝ) : (Fin B → Fin S) → ℝ :=
  fun f => ∏ b, bodyMarginal p b (f b)

/-- 边际归一。 -/
theorem bodyMarginal_sum (p : (Fin B → Fin S) → ℝ) (b : Fin B)
    (hsum : ∑ g : (Fin B → Fin S), p g = 1) :
    ∑ s, bodyMarginal p b s = 1 := by
  unfold bodyMarginal
  rw [Finset.sum_comm]
  have hper : ∀ g : (Fin B → Fin S),
      ∑ s : Fin S, (if g b = s then p g else 0) = p g := by
    intro g
    have hsplit := Finset.sum_add_sum_compl
      ({g b} : Finset (Fin S))
      (fun s : Fin S => if g b = s then p g else 0)
    rw [← hsplit]
    have hc : ∀ s ∈ ({g b} : Finset (Fin S))ᶜ,
        (if g b = s then p g else 0) = 0 := by
      intro s hs
      have hne : s ≠ g b := by simpa using hs
      rw [ite_eq_right (fun h => hne h.symm)]
    rw [Finset.sum_eq_zero hc, add_zero, Finset.sum_singleton]
    simp
  rw [Finset.sum_congr rfl (fun g _ => hper g)]
  exact hsum

/-- 消融律归一。 -/
theorem ablate_sum (p : (Fin B → Fin S) → ℝ)
    (hsum : ∑ g : (Fin B → Fin S), p g = 1) :
    ∑ f, ablate p f = 1 := by
  unfold ablate
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun b _ => bodyMarginal_sum p b hsum

/-- **边际保持**：消融律在体 b 上的边际恰为原边际（round 21 EP3 收尾）。 -/
theorem ablate_marginal (p : (Fin B → Fin S) → ℝ)
    (hsum : ∑ g : (Fin B → Fin S), p g = 1)
    (b : Fin B) (s : Fin S) :
    ∑ f : (Fin B → Fin S),
      (if f b = s then ablate p f else 0) = bodyMarginal p b s := by
  classical
  set mtilde : Fin B → Fin S → ℝ :=
    fun b' s' => if b' = b then (if s' = s then bodyMarginal p b s' else 0)
      else bodyMarginal p b' s' with hmt
  -- 步骤 1：和式重写
  have hrew : ∑ f : (Fin B → Fin S),
      (if f b = s then ablate p f else 0)
      = ∑ f : (Fin B → Fin S), ∏ b' : Fin B, mtilde b' (f b') := by
    apply Finset.sum_congr rfl
    intro f _
    by_cases hc : f b = s
    · rw [ite_eq_left hc]
      unfold ablate
      refine Finset.prod_congr rfl fun b' _ => ?_
      by_cases hb : b' = b
      · have hfb : f b' = s := by rw [hb]; exact hc
        show bodyMarginal p b' (f b') = mtilde b' (f b')
        simp only [hmt]
        rw [ite_eq_left hb, ite_eq_left hfb, hb]
      · show bodyMarginal p b' (f b') = mtilde b' (f b')
        simp only [hmt]
        rw [ite_eq_right hb]
    · rw [ite_eq_right hc]
      refine Eq.symm (Finset.prod_eq_zero (Finset.mem_univ b) ?_)
      show mtilde b (f b) = 0
      simp only [hmt, ite_true]
      rw [ite_eq_right hc]
  -- 步骤 2：prod_sum 换侧
  rw [hrew, ← Fintype.prod_sum]
  -- 步骤 3：拆 b 因子
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin B))
    (fun b' => ∑ s' : Fin S, mtilde b' s') (Finset.mem_univ b)
  rw [← hsplit]
  have herase : ∏ b' ∈ (Finset.univ : Finset (Fin B)).erase b,
      (∑ s' : Fin S, mtilde b' s') = 1 := by
    refine Finset.prod_eq_one fun b' hb' => ?_
    have hne : b' ≠ b := by simpa using hb'
    have hterm : (∑ s' : Fin S, mtilde b' s') = ∑ s' : Fin S, bodyMarginal p b' s' := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      show mtilde b' s' = bodyMarginal p b' s'
      rw [hmt]
      simp only
      rw [ite_eq_right hne]
    rw [hterm, bodyMarginal_sum p b' hsum]
  rw [herase, mul_one]
  -- 步骤 4：b 因子 = m_b(s)
  have hfac : (∑ s' : Fin S, mtilde b s') = bodyMarginal p b s := by
    have hsp := Finset.sum_add_sum_compl ({s} : Finset (Fin S))
      (fun s' : Fin S => if s' = s then bodyMarginal p b s' else 0)
    have hterm : (∑ s' : Fin S, mtilde b s')
        = ∑ s' : Fin S, (if s' = s then bodyMarginal p b s' else 0) := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      show mtilde b s' = if s' = s then bodyMarginal p b s' else 0
      simp only [hmt, ite_true]
    rw [hterm, ← hsp]
    have hc : ∀ s' ∈ ({s} : Finset (Fin S))ᶜ,
        (if s' = s then bodyMarginal p b s' else 0) = 0 := by
      intro s' hs'
      have hne : s' ≠ s := by simpa using hs'
      rw [ite_eq_right hne]
    rw [Finset.sum_eq_zero hc, add_zero, Finset.sum_singleton]
    simp
  rw [hfac]


end WindowWitness

end Qatlib.QuantumParameterGeneration
