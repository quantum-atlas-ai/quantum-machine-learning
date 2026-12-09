module

/-
Copyright (c) 2026. All rights reserved.
-/
public import QuantumMachineLearning.QuantumParameterGeneration.AnsatzLipschitz
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
/-!
# 枚举/二进制角点覆盖构造（-16 轮 G10，round 18 Lean 化）

TeX §D‴（rounds 12–15）枚举构造的 Lean 化第一层：

* `exists_binary_labeling`：k-子集数 ≤ 2^p ⟹ 二进制标记 κ（值域 {0,1}、
  两两 ∃j 差恰 1）；经 `equivFinOfCardEq`/`finFunctionFinEquiv` 计数嵌入。
* `bumpAt`/`bumpDecoder`：bump 解码器 `G(φ)_i = Σ_T cornerOf T i ·
  max 0 (1 − 2‖φ − κT‖∞)`（‖·‖∞ = `Finset.sup'`）。
* `bumpDecoder_exact`：角点上**逐坐标精确**（ε = 0、δ = 1）——
  自身 bump = 1、他项 = 0（两两分离 ≥ 1）。
* `enum_cover_exact`：主陈述包装（∃ κ R 精确表示全部 weight-k 角）。
* `ksubsets_card_le`：p := M 实例（k-子集数 ≤ 2^M，指示子注入）。

登记剩余（round 18 止损，见 round18-research-inputs.md）：
`bumpDecoder_lipschitz`（L = 2k，统一不等式 Σ ≤ (λ+μ)k ≤ 2kd 已预演）、
资源不等式 J = ⌈log₂(p+1)⌉ ≤ N（需 C(M,k) ≤ 2^{M−1}：2k ≠ M 时
choose_symm+sum_range_choose；中心 2k = M 登记）、以及数值恒等式
card = C(M,k) 与 p = ⌈log₂C⌉（本 Mathlib pin 缺 powersetLen/Nat.log2
暴露 API——Lib 候选）。
-/

@[expose] public section

open Qatlib.QuantumParameterGeneration

namespace Qatlib.QuantumParameterGeneration

section EnumCover

variable {M k p : ℕ}

/-- **二进制标记存在性（-16 轮，round 18）**：k-子集数 ≤ 2^p ⟹
∃ κ : k-子集型 → (Fin p → ℝ)，值域 {0,1} 且两两 ∃ j 差恰 1。
路线：subtype ≃ Fin n ↪ Fin (2^p) ≃ (Fin p → Fin 2) → 指示入 ℝ。 -/
theorem exists_binary_labeling
    (hp : Fintype.card {S : Finset (Fin M) // S.card = k} ≤ 2 ^ p) :
    ∃ κ : {S : Finset (Fin M) // S.card = k} → (Fin p → ℝ),
      (∀ S j, κ S j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ S S', S ≠ S' → ∃ j, |κ S j - κ S' j| = 1) := by
  classical
  have e1 : {S : Finset (Fin M) // S.card = k} ≃
      Fin (Fintype.card {S : Finset (Fin M) // S.card = k}) :=
    Fintype.equivFinOfCardEq rfl
  have e3 : (Fin p → Fin 2) ≃ Fin (2 ^ p) := finFunctionFinEquiv
  have hcomp : Function.Injective
      (fun S : {S : Finset (Fin M) // S.card = k} =>
        e3.symm (Fin.castLE hp (e1 S))) := by
    intro S S' h
    have h2 : Fin.castLE hp (e1 S) = Fin.castLE hp (e1 S') :=
      e3.symm.injective h
    exact e1.injective (Fin.castLE_injective hp h2)
  refine ⟨fun S j => ((e3.symm (Fin.castLE hp (e1 S))) j : Fin 2), ?_, ?_⟩
  · intro S j
    constructor
    · exact Nat.cast_nonneg _
    · simp only
      exact_mod_cast Fin.is_le _
  · intro S S' hne
    by_contra hcon
    push_neg at hcon
    have hfun : (fun S : {S : Finset (Fin M) // S.card = k} =>
        e3.symm (Fin.castLE hp (e1 S))) S
        = (fun S : {S : Finset (Fin M) // S.card = k} =>
        e3.symm (Fin.castLE hp (e1 S))) S' := by
      funext j
      simp only
      have hj := hcon j
      have hv1 : (((e3.symm (Fin.castLE hp (e1 S))) j : Fin 2) : ℕ) ≤ 1 :=
        Fin.is_le _
      have hv2 : (((e3.symm (Fin.castLE hp (e1 S'))) j : Fin 2) : ℕ) ≤ 1 :=
        Fin.is_le _
      have e1' : (((e3.symm (Fin.castLE hp (e1 S))) j : Fin 2) : ℕ) = 0 ∨
          (((e3.symm (Fin.castLE hp (e1 S))) j : Fin 2) : ℕ) = 1 := by omega
      have e2' : (((e3.symm (Fin.castLE hp (e1 S'))) j : Fin 2) : ℕ) = 0 ∨
          (((e3.symm (Fin.castLE hp (e1 S'))) j : Fin 2) : ℕ) = 1 := by omega
      rcases e1' with h1 | h1
      · rcases e2' with h2 | h2
        · exact Fin.val_injective (by omega)
        · exfalso
          rw [h1, h2] at hj
          norm_num at hj
      · rcases e2' with h2 | h2
        · exfalso
          rw [h1, h2] at hj
          norm_num at hj
        · exact Fin.val_injective (by omega)
    exact hne (hcomp hfun)

end EnumCover


section EnumCover2

variable {M k p : ℕ} [NeZero p]

/-- bump 项：max 0 (1 − 2‖φ − κT‖∞)（‖·‖∞ = Finset.sup′）。 -/
def bumpAt (κ : {S : Finset (Fin M) // S.card = k} → (Fin p → ℝ))
    (T : {S : Finset (Fin M) // S.card = k}) (φ : Fin p → ℝ) : ℝ :=
  max 0 (1 - 2 * (Finset.sup' (Finset.univ : Finset (Fin p))
    Finset.univ_nonempty
    (fun j => |φ j - κ T j|)))

/-- **枚举 bump 解码器**：G(φ)_i = Σ_T cornerOf T i · bump_T(φ)。 -/
def bumpDecoder (κ : {S : Finset (Fin M) // S.card = k} → (Fin p → ℝ))
    (φ : Fin p → ℝ) : Fin M → ℝ :=
  fun i => ∑ T : {S : Finset (Fin M) // S.card = k},
    cornerOf T.1 i * bumpAt κ T φ

/-- **精确覆盖（-16 轮 G10 主件）**：角点上
bumpDecoder (κ U) = cornerOf U 逐坐标精确（ε = 0、δ = 1）。
自身 bump = 1（sup′ 自差 = 0），他项 = 0（两两分离 ≥ 1 ⟹
max(0, 1−2·≥1) = 0）。 -/
theorem bumpDecoder_exact (κ : {S : Finset (Fin M) // S.card = k} → (Fin p → ℝ))
    (_hκ1 : ∀ T j, κ T j ∈ Set.Icc (0 : ℝ) 1)
    (hκ2 : ∀ T T', T ≠ T' → ∃ j, |κ T j - κ T' j| = 1)
    (U : {S : Finset (Fin M) // S.card = k}) (i : Fin M) :
    bumpDecoder κ (κ U) i = cornerOf U.1 i := by
  have hsup_own : (Finset.sup' (Finset.univ : Finset (Fin p))
      Finset.univ_nonempty
      (fun j => |κ U j - κ U j|)) = 0 := by
    have hle : Finset.sup' (Finset.univ : Finset (Fin p))
        Finset.univ_nonempty (fun j => |κ U j - κ U j|) ≤ 0 := by
      rw [Finset.sup'_le_iff]
      intro j _
      exact (abs_eq_zero.mpr (sub_self (κ U j))).le
    have hge : (0 : ℝ) ≤ Finset.sup' (Finset.univ : Finset (Fin p))
        Finset.univ_nonempty (fun j => |κ U j - κ U j|) := by
      have hf : (fun j => |κ U j - κ U j|) = fun _ => 0 := by
        funext j; exact abs_eq_zero.mpr (sub_self _)
      have h0 := Finset.le_sup' (Finset.mem_univ (0 : Fin p))
        (f := fun _ => (0 : ℝ))
      rw [hf]
      exact h0
    linarith
  have hown : bumpAt κ U (κ U) = 1 := by
    unfold bumpAt
    rw [hsup_own]
    norm_num
  have hother : ∀ T : {S : Finset (Fin M) // S.card = k}, T ≠ U →
      bumpAt κ T (κ U) = 0 := by
    intro T hT
    obtain ⟨j₀, hj₀⟩ := hκ2 T U hT
    rw [abs_sub_comm] at hj₀
    have hle : |κ U j₀ - κ T j₀|
        ≤ Finset.sup' (Finset.univ : Finset (Fin p)) Finset.univ_nonempty
          (fun j => |κ U j - κ T j|) :=
      Finset.le_sup' (Finset.mem_univ j₀) (f := fun j => |κ U j - κ T j|)
    rw [hj₀] at hle
    unfold bumpAt
    rw [max_eq_left (by linarith)]

  unfold bumpDecoder
  have hsplit := Finset.sum_add_sum_compl
    ({U} : Finset {S : Finset (Fin M) // S.card = k})
    (fun T => cornerOf T.1 i * bumpAt κ T (κ U))
  rw [← hsplit]
  rw [Finset.sum_eq_zero
    (fun T (hT : T ∈ ({U} : Finset {S : Finset (Fin M) // S.card = k})ᶜ) => by
      rw [hother T (by simpa using hT), mul_zero])]
  rw [add_zero, Finset.sum_singleton, hown, mul_one]

end EnumCover2

section EnumCover3

/-- **枚举覆盖定理（主陈述）**：card ≤ 2^p ⟹ ∃ 二进制标记 κ 与
解码器 R，使每个 weight-k 角被 R 在参数点 κS 上逐坐标精确表示。 -/
theorem enum_cover_exact {M k p : ℕ} [NeZero p]
    (hp : Fintype.card {S : Finset (Fin M) // S.card = k} ≤ 2 ^ p) :
    ∃ (κ : {S : Finset (Fin M) // S.card = k} → (Fin p → ℝ))
      (R : (Fin p → ℝ) → Fin M → ℝ),
      (∀ T j, κ T j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ S : Finset (Fin M), ∀ hS : S.card = k, ∀ i,
        R (κ ⟨S, hS⟩) i = cornerOf S i) := by
  obtain ⟨κ, hκ1, hκ2⟩ := exists_binary_labeling hp
  exact ⟨κ, bumpDecoder κ, hκ1,
    fun S hS i => bumpDecoder_exact κ hκ1 hκ2 ⟨S, hS⟩ i⟩

/-- **p := M 实例**：k-子集数 ≤ 2^M（指示子注入经
finFunctionFinEquiv；card (Fin M → Fin 2) = 2^M）。 -/
theorem ksubsets_card_le (k M : ℕ) :
    Fintype.card {S : Finset (Fin M) // S.card = k} ≤ 2 ^ M := by
  classical
  refine le_trans (Fintype.card_le_of_injective
    (f := fun S : {S : Finset (Fin M) // S.card = k} =>
      finFunctionFinEquiv (fun i : Fin M =>
        (if i ∈ S.1 then 1 else 0 : Fin 2)))
    ?_) ?_
  intro S S' h
  have hev : (fun i : Fin M => (if i ∈ S.1 then 1 else 0 : Fin 2))
      = fun i : Fin M => (if i ∈ S'.1 then 1 else 0 : Fin 2) :=
    finFunctionFinEquiv.injective h
  have hf : ∀ j : Fin M,
      (if j ∈ S.1 then 1 else 0 : Fin 2)
        = if j ∈ S'.1 then 1 else 0 := fun j => congrFun hev j
  apply Subtype.ext
  rw [Finset.ext_iff]
  intro i
  constructor
  · intro hm
    by_contra hnot
    have h9 := hf i
    rw [if_pos hm, if_neg hnot] at h9
    exact absurd h9 (by simp)
  · intro hm
    by_contra hnot
    have h9 := hf i
    rw [if_neg hnot, if_pos hm] at h9
    exact absurd h9 (by simp)
  · rw [Fintype.card_fin]

end EnumCover3
end Qatlib.QuantumParameterGeneration
