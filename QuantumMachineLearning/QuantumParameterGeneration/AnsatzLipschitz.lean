module

public import QuantumMachineLearning.QuantumParameterGeneration.Readout
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import QuantumMachineLearning.QuantumParameterGeneration.Packing
/-! Round 3 continuation, N2: the L-ansatz bridge (G10 circuit side).

`Packing.lean` bounds Lipschitz trainable coordinates *given* the
regularity of the readout map; the draft lists "relating `L` to
concrete ansätze" as open. This module delivers the first slice:

* `readoutVec_lipschitz`: composition — an `Lp`-Lipschitz probability
  layer `(ℝ^p, ℓ∞) → (ℝ^M, ℓ₁)` (witness form) through `LG`-Lipschitz
  per-slot mappers is `(LG * Lp)`-Lipschitz.
* `readout_packing`: the bridge — `packing_separation` applies to the
  source's eq.-(2) readout shape `readoutVec` with the composite
  constant `LG * Lp`.
* `ryProbFam` / `ryProbFam_lipschitz`: the concrete one-parameter RY
  readout (source eq. (1) at `N = 1`) has `Lp = 1`: via the half-angle
  identities `cos²(t/2) = (1 + cos t)/2`, both outcome coordinates are
  `|t - t'|/2`-Lipschitz by the 1-Lipschitz property of `cos`.
* `ry_packing`: instantiating the bridge at `M = 2, p = 1` — a
  `LG`-Lipschitz mapper over the one-parameter RY family covering the
  two-outcome Boolean cube forces `2 ^ 2 ≤ 2 * ⌈2 * LG⌉`, i.e. a
  quantified mapper-sharpness floor.

Not claimed: multi-qubit product-state Lipschitz constants (the
telescoping product bound `Lp = p/2`), depth-dependent ansatz classes,
or any trainability statement. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section AnsatzLipschitz

variable {M p : ℕ}

/-- Composition: an `Lp`-Lipschitz probability layer through `LG`-
Lipschitz per-slot mappers is `(LG * Lp)`-Lipschitz, in the witness
form of `packing_separation`. -/
theorem readoutVec_lipschitz (P : (Fin p → ℝ) → Fin M → ℝ)
    (G : Fin M → ℝ → ℝ) {Lp LG : ℝ} (hLG : 0 ≤ LG)
    (hp : ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ o, |P θ o - P θ' o| ≤ Lp * d)
    (hG : ∀ o x y, |G o x - G o y| ≤ LG * |x - y|) :
    ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ i, |readoutVec P G θ i - readoutVec P G θ' i| ≤ (LG * Lp) * d := by
  intro θ θ' d hd
  have hstep : ∑ i, |G i (P θ i) - G i (P θ' i)|
      ≤ LG * ∑ i, |P θ i - P θ' i| := by
    calc ∑ i, |G i (P θ i) - G i (P θ' i)|
        ≤ ∑ i, LG * |P θ i - P θ' i| :=
          Finset.sum_le_sum fun i _ => hG i _ _
      _ = LG * ∑ i, |P θ i - P θ' i| := by rw [Finset.mul_sum]
  unfold readoutVec
  calc ∑ i, |G i (P θ i) - G i (P θ' i)|
      ≤ LG * ∑ i, |P θ i - P θ' i| := hstep
    _ ≤ LG * (Lp * d) := mul_le_mul_of_nonneg_left (hp hd) hLG
    _ = (LG * Lp) * d := by ring

/-- The L-ansatz bridge: the packing separation applies to the source's
eq.-(2) readout shape with the composite constant `LG * Lp`. -/
theorem readout_packing {Lp LG : ℝ} (hL : (1 : ℝ) ≤ LG * Lp)
    (P : (Fin p → ℝ) → Fin M → ℝ) (G : Fin M → ℝ → ℝ) (hLG : 0 ≤ LG)
    (hp : ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ o, |P θ o - P θ' o| ≤ Lp * d)
    (hG : ∀ o x y, |G o x - G o y| ≤ LG * |x - y|)
    (hcover : ∀ b : Fin M → Bool, ∃ θ : Fin p → ℝ,
      (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |readoutVec P G θ i - cornerVec M b i| ≤ 1 / 4) :
    2 ^ M ≤ (2 * Nat.ceil (2 * (LG * Lp))) ^ p :=
  packing_separation hL (readoutVec_lipschitz P G hLG hp hG) hcover

/-- **管道口径随机化分离-覆盖（-07 轮 G10 EP1）**：
`readoutVec` 复合读出（概率层 `P r` 经逐槽 mapper `G r`，随机源 `r` 选管道
实例）上的 δ-平均下界：若每个目标以边际概率 ≥ δ 被半径 ρ 覆盖，则
`δ·|S| ≤ (2⌈LG·Lp/(σ−2ρ)⌉)^p`。
这是 `readout_packing`（确定性 δ=1、全立方体）的随机化任意-δ 推广：
`readoutVec_lipschitz` 的复合常数 `LG·Lp` 直接喂
`separation_covering_randomized`。G10 管道提升的下界侧件。 -/
theorem separation_covering_pipeline {Lp LG ρ σ δ : ℝ}
    (hL : (1 : ℝ) ≤ LG * Lp) (hLG : 0 ≤ LG) (hρ : 0 < ρ)
    (hσρ : 2 * ρ < σ) (hδ : 0 ≤ δ)
    {S : Type*} [Fintype S] (T : S → (Fin M → ℝ))
    (hsep : ∀ a b : S, a ≠ b → σ ≤ l1dist (T a) (T b))
    {R : Type*} [Fintype R] [Nonempty R]
    (P : R → (Fin p → ℝ) → Fin M → ℝ)
    (G : R → Fin M → ℝ → ℝ)
    (hp : ∀ (r : R) ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ o, |P r θ o - P r θ' o| ≤ Lp * d)
    (hG : ∀ (r : R) (o : Fin M) x y, |G r o x - G r o y| ≤ LG * |x - y|)
    (Pc : R → S → Prop) [_decidableSample : ∀ a : S, DecidablePred (fun r => Pc r a)]
    [∀ r : R, DecidablePred (fun s => Pc r s)]
    (hPc : ∀ (r : R) (a : S), Pc r a → ∃ θ : Fin p → ℝ,
      (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |readoutVec (P r) (G r) θ i - T a i| ≤ ρ)
    (hcov : ∀ a : S, δ * (Fintype.card R : ℝ)
      ≤ ((Finset.univ.filter (fun r => Pc r a)).card : ℝ)) :
    δ * (Fintype.card S : ℝ)
      ≤ ((2 * Nat.ceil (LG * Lp / (σ - 2 * ρ))) ^ p : ℕ) :=
  separation_covering_randomized hL hρ hσρ hδ T hsep
    (fun r => readoutVec (P r) (G r))
    (fun r => readoutVec_lipschitz (P r) (G r) hLG (hp r) (hG r))
    Pc hPc hcov

/-- **锚定逐槽障碍（-08 轮 G10 EP1）**：
概率层 `P`（非负、和为 1）经逐槽 `L_G`-Lipschitz mapper `G` 且带零概率锚定
`|G i 0| ≤ 1/4` 时，任何把 weight-k 布尔角 1/4-覆盖的读出强制 **k ≤ 2·L_G**。
证明：热坐标 i 上 `G i (P θ i) ≥ 3/4`，与锚点差 ≥ 1/2，Lipschitz 给
`P θ i ≥ 1/(2L_G)`；单纯形约束 `∑ P θ i = 1` 收束。
**结构性必要条件**：与线路丰富度、角数、L_p 无关——补
`cor:ry-bottleneck`（packing 资源性障碍）未覆盖的 k 小区域：
k > 2L_G 在锚定逐槽类内任何线路都不可覆盖；锚定是真实假设
（反号 mapper 见研究稿备注），非空条件。 -/
theorem perslot_anchored_barrier {k : ℕ} {LG : ℝ} (hLG : 0 < LG)
    (P : (Fin p → ℝ) → Fin M → ℝ)
    (hnonneg : ∀ (θ : Fin p → ℝ) (i : Fin M), 0 ≤ P θ i)
    (hsimplex : ∀ θ : Fin p → ℝ, ∑ i, P θ i = 1)
    (G : Fin M → ℝ → ℝ)
    (hG : ∀ (i : Fin M) x y, |G i x - G i y| ≤ LG * |x - y|)
    (hanchor : ∀ i : Fin M, |G i 0| ≤ 1 / 4)
    (b : Fin M → Bool)
    (hbk : (Finset.univ.filter (fun i => b i = true)).card = k)
    (θ : Fin p → ℝ)
    (hcover : ∑ i, |readoutVec P G θ i - cornerVec M b i| ≤ 1 / 4) :
    (k : ℝ) ≤ 2 * LG := by
  classical
  set hot : Finset (Fin M) := Finset.univ.filter (fun i => b i = true) with hhot
  have hhotle : ∑ i ∈ hot, |readoutVec P G θ i - cornerVec M b i| ≤ 1 / 4 := by
    have hfull := Finset.sum_add_sum_compl hot
      (fun j => |readoutVec P G θ j - cornerVec M b j|)
    have hcnn : (0 : ℝ) ≤ ∑ j ∈ hotᶜ,
        |readoutVec P G θ j - cornerVec M b j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    linarith [hfull, hcnn, hcover]
  have hlow : ∀ i ∈ hot, (3 : ℝ) / 4 ≤ G i (P θ i) := by
    intro i hi
    have hsplit := Finset.add_sum_erase hot
      (fun j => |readoutVec P G θ j - cornerVec M b j|) hi
    have hrestnn : (0 : ℝ) ≤ ∑ j ∈ hot.erase i,
        |readoutVec P G θ j - cornerVec M b j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    have hc : cornerVec M b i = 1 := by
      unfold cornerVec
      rw [if_pos ((Finset.mem_filter.mp hi).2)]
    have h3 : |readoutVec P G θ i - cornerVec M b i| ≤ 1 / 4 := by
      linarith [hsplit, hhotle, hrestnn]
    rw [hc, readoutVec, abs_sub_comm, abs_le] at h3
    linarith
  have hmass : ∀ i ∈ hot, 1 / (2 * LG) ≤ P θ i := by
    intro i hi
    have hlip := hG i (P θ i) 0
    rw [sub_zero, abs_of_nonneg (hnonneg θ i)] at hlip
    rw [abs_le] at hlip
    have h4 := hlow i hi
    have h5 := hanchor i
    rw [abs_le] at h5
    have h6 : (1 : ℝ) / 2 ≤ LG * P θ i := by
      have hu := hlip.2
      have hl := h5.1
      have hr := h5.2
      linarith
    rw [div_le_iff₀ (show (0 : ℝ) < 2 * LG by linarith)]
    linarith
  have hsumhot : (k : ℝ) * (1 / (2 * LG)) ≤ ∑ i ∈ hot, P θ i := by
    calc (k : ℝ) * (1 / (2 * LG))
        = ∑ i ∈ hot, (1 / (2 * LG)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hbk]
      _ ≤ ∑ i ∈ hot, P θ i := Finset.sum_le_sum (fun i hi => hmass i hi)
  have hsumall : ∑ i ∈ hot, P θ i ≤ 1 := by
    have hfull := Finset.sum_add_sum_compl hot (fun j => P θ j)
    have hcnn : (0 : ℝ) ≤ ∑ j ∈ hotᶜ, P θ j :=
      Finset.sum_nonneg (fun j _ => hnonneg θ j)
    have hu := hsimplex θ
    linarith [hfull, hcnn, hu]
  have hboth : (k : ℝ) * (1 / (2 * LG)) ≤ 1 := le_trans hsumhot hsumall
  rw [← div_eq_mul_one_div, div_le_iff₀ (show (0 : ℝ) < 2 * LG by linarith),
    one_mul] at hboth
  exact hboth

/-- Half-angle identity for the RY readout. -/
theorem cos_sq_half_eq (t : ℝ) :
    (Real.cos (t / 2)) ^ 2 = (1 + Real.cos t) / 2 := by
  have h := Real.cos_two_mul (t / 2)
  rw [show (2 : ℝ) * (t / 2) = t from by ring] at h
  linarith

/-- The RY probability square is `1/2`-Lipschitz in the parameter. -/
theorem abs_cos_sq_half_sub_le (t t' : ℝ) :
    |(Real.cos (t / 2)) ^ 2 - (Real.cos (t' / 2)) ^ 2| ≤ |t - t'| / 2 := by
  have hcos : |Real.cos t - Real.cos t'| ≤ |t - t'| :=
    Real.abs_cos_sub_cos_le t t'
  rw [cos_sq_half_eq, cos_sq_half_eq,
    show (1 + Real.cos t) / 2 - (1 + Real.cos t') / 2
      = (Real.cos t - Real.cos t') / 2 from by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [div_le_div_iff₀ h2 h2]
  linarith

/-- Half-angle identity for the sine branch. -/
theorem sin_sq_half_eq (t : ℝ) :
    (Real.sin (t / 2)) ^ 2 = (1 - Real.cos t) / 2 := by
  have h := Real.cos_two_mul' (t / 2)
  rw [show (2 : ℝ) * (t / 2) = t from by ring] at h
  have h2 := cos_sq_half_eq t
  linarith

/-- The sine branch is likewise `1/2`-Lipschitz. -/
theorem abs_sin_sq_half_sub_le (t t' : ℝ) :
    |(Real.sin (t / 2)) ^ 2 - (Real.sin (t' / 2)) ^ 2| ≤ |t - t'| / 2 := by
  have hcos : |Real.cos t - Real.cos t'| ≤ |t - t'| :=
    Real.abs_cos_sub_cos_le t t'
  have e : |Real.cos t' - Real.cos t| = |Real.cos t - Real.cos t'| :=
    abs_sub_comm _ _
  rw [sin_sq_half_eq, sin_sq_half_eq,
    show (1 - Real.cos t) / 2 - (1 - Real.cos t') / 2
      = (Real.cos t' - Real.cos t) / 2 from by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), e,
    div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The continuous one-parameter RY probability family on two outcomes
(source eq. (1) at `N = 1`); agrees with `Readout.ryProb` at the three
review angles. -/
noncomputable def ryProbFam : (Fin 1 → ℝ) → Fin 2 → ℝ :=
  fun θ o => if o = 0 then (Real.cos (θ 0 / 2)) ^ 2
    else (Real.sin (θ 0 / 2)) ^ 2

theorem ryProbFam_eq_ryProb (t : Fin 3) :
    ryProbFam (fun _ => ryAngle t) = ryProb t := rfl

/-- The one-parameter RY readout is `1`-Lipschitz `(ℓ∞ → ℓ₁)` in the
witness form (both outcome coordinates are `|t - t'|/2`-Lipschitz). -/
theorem ryProbFam_lipschitz (G : Fin 2 → ℝ → ℝ) {LG : ℝ} (hLG : 0 ≤ LG)
    (hG : ∀ o x y, |G o x - G o y| ≤ LG * |x - y|) :
    ∀ ⦃θ θ' : Fin 1 → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ o, |readoutVec ryProbFam G θ o - readoutVec ryProbFam G θ' o|
        ≤ LG * d := by
  intro θ θ' d hd
  have h0 : |ryProbFam θ 0 - ryProbFam θ' 0| ≤ |θ 0 - θ' 0| / 2 := by
    unfold ryProbFam
    rw [if_pos rfl]
    exact abs_cos_sq_half_sub_le _ _
  have h1 : |ryProbFam θ 1 - ryProbFam θ' 1| ≤ |θ 0 - θ' 0| / 2 := by
    unfold ryProbFam
    rw [if_neg (by decide : ¬(1 : Fin 2) = 0)]
    exact abs_sin_sq_half_sub_le _ _

  unfold readoutVec
  rw [Fin.sum_univ_two]
  calc |G 0 (ryProbFam θ 0) - G 0 (ryProbFam θ' 0)|
        + |G 1 (ryProbFam θ 1) - G 1 (ryProbFam θ' 1)|
      ≤ LG * |ryProbFam θ 0 - ryProbFam θ' 0|
        + LG * |ryProbFam θ 1 - ryProbFam θ' 1| :=
        add_le_add (hG 0 _ _) (hG 1 _ _)
    _ ≤ LG * (|θ 0 - θ' 0| / 2) + LG * (|θ 0 - θ' 0| / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h0 hLG)
          (mul_le_mul_of_nonneg_left h1 hLG)
    _ = LG * |θ 0 - θ' 0| := by ring
    _ ≤ LG * d := mul_le_mul_of_nonneg_left (hd 0) hLG

/-- Concrete L-ansatz instance: an `LG`-Lipschitz per-slot mapper over
the one-parameter RY family covering the two-outcome Boolean cube
forces `2 ^ 2 ≤ 2 * ⌈2 * LG⌉` — a quantified mapper-sharpness floor
(the composite constant is `LG * 1`). -/
theorem ry_packing (G : Fin 2 → ℝ → ℝ) {LG : ℝ} (hL : (1 : ℝ) ≤ LG)
    (hLG : 0 ≤ LG)
    (hG : ∀ o x y, |G o x - G o y| ≤ LG * |x - y|)
    (hcover : ∀ b : Fin 2 → Bool, ∃ θ : Fin 1 → ℝ,
      (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |readoutVec ryProbFam G θ i - cornerVec 2 b i| ≤ 1 / 4) :
    (2 ^ 2 : ℕ) ≤ 2 * Nat.ceil (2 * LG) := by
  have h := packing_separation (M := 2) (p := 1) hL
    (ryProbFam_lipschitz G hLG hG) hcover
  rw [pow_one] at h
  simpa using h

/-- **bi-Lipschitz 解码接口（-14 轮 G10 余力件）**：
在解码区间 [π/6, 5π/6] 上 `cos` 满足 ½-双 Lipschitz 下界
`|b − a|/2 ≤ |cos b − cos a|`。证明：MVT（`exists_deriv_eq_slope`，
`deriv cos = −sin`）给出中间点 c ∈ (a,b)，`(cos b − cos a)/(b − a) = −sin c`；
c ∈ (0, π) ⟹ sin c ≥ 0，且 c ≤ π/2 或 π/2 ≤ c 两情形分别由
`sin_le_sin_of_le_of_le_pi_div_two`（配合 `sin_pi_sub` 对称）得
sin c ≥ sin(π/6) = 1/2。消费：解码链下界（`prodLayer_marginal` 的
读出侧）自此闭式，替代 round 13 登记的缺口。 -/
theorem cos_decode_bilipschitz {a b : ℝ}
    (ha : Real.pi / 6 ≤ a) (hb : b ≤ 5 * Real.pi / 6) (hab : a ≤ b) :
    (1 / 2) * |b - a| ≤ |Real.cos b - Real.cos a| := by
  by_cases hlt : a < b
  · obtain ⟨c, ⟨hc1, hc2⟩, hslope⟩ :=
      exists_deriv_eq_slope (a := a) (b := b) (f := Real.cos)
        hlt (Continuous.continuousOn Real.continuous_cos)
        Real.differentiable_cos.differentiableOn
    rw [Real.deriv_cos] at hslope
    have key : Real.cos b - Real.cos a = -(Real.sin c) * (b - a) := by
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      rw [eq_comm, hslope]
      field_simp
    rw [key, abs_mul, abs_neg]
    have hsin : |Real.sin c| = Real.sin c := abs_of_nonneg (by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · linarith [Real.pi_pos, ha, hc1]
      · linarith [Real.pi_pos, hb, hc2])
    rw [hsin]
    have hsc : 1 / 2 ≤ Real.sin c := by
      by_cases hc2' : c ≤ Real.pi / 2
      · have := Real.sin_le_sin_of_le_of_le_pi_div_two
          (x := Real.pi / 6) (y := c)
          (by linarith [Real.pi_pos]) hc2'
          (by linarith [Real.pi_pos, ha, hc1])
        rw [Real.sin_pi_div_six] at this
        exact this
      · push_neg at hc2'
        have hrw : Real.sin c = Real.sin (Real.pi - c) :=
          (Real.sin_pi_sub c).symm
        rw [hrw]
        have := Real.sin_le_sin_of_le_of_le_pi_div_two
          (x := Real.pi / 6) (y := Real.pi - c)
          (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos, hc2'])
        rw [Real.sin_pi_div_six] at this
        exact this
    exact mul_le_mul_of_nonneg_right hsc (abs_nonneg _)
  · have hab' : a = b := le_antisymm hab (by
      by_contra h
      push_neg at h
      exact hlt h)
    rw [hab']
    norm_num

/-- **weight-k 角的 Finset 形式**：`cornerOf S i = [i ∈ S]`。
与 Packing 的 `cornerVec`（Bool 形式）内容相同；取 Finset/Prop 形式是为
避开 Bool-角计数上的 decide 消解摩擦（-13 轮记录的工具级缺口）。 -/

def cornerOf {M : ℕ} (S : Finset (Fin M)) : Fin M → ℝ :=
  fun i => if i ∈ S then 1 else 0

/-- **L-强制引理（-14 轮 G10 主交付，TeX 级结论的 Lean 化）**：
对 2 ≤ 2k ≤ M，任何把全部 weight-k 角（Finset 形式，`S.card = k`）
1/4-覆盖的 ℓ∞→ℓ₁ Lipschitz 读出（`readoutVec` 同口径：witnesses 在
[0,1]^p，`(∀ j, |θ j − θ' j| ≤ d) → ∑ |R θ i − R θ' i| ≤ L·d`）满足
**L ≥ 2k − ½**。证明：取前 k 与第 k..2k 两个不相交角（castLE/addNatEmb
image，计数无 Bool）；角 ℓ₁ 距 = 2k（`sum_add_sum_compl` + 指示器求和）；
覆盖三角给输出 2k − ½ 分离；参数 ℓ∞ 直径 ≤ 1 收束。**推论：覆盖 F_k
迫使 L = Θ(k)**——枚举族的 L = 2k 在加性 ½ 内最优，「O(1)-Lipschitz
解码器」不存在。 -/
theorem covering_forces_lipschitz {M p k : ℕ} (R : (Fin p → ℝ) → Fin M → ℝ)
    {L : ℝ}
    (hlip : ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ i, |R θ i - R θ' i| ≤ L * d)
    (hcover : ∀ S : Finset (Fin M), S.card = k →
      ∃ θ : Fin p → ℝ, (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |R θ i - cornerOf S i| ≤ 1 / 4)
    (hk : 0 < k) (h2k : 2 * k ≤ M) :
    2 * (k : ℝ) - 1 / 2 ≤ L := by
  classical
  have hkM : k ≤ M := by omega
  set S1 : Finset (Fin M) :=
    (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb hkM) with hS1def
  set S2 : Finset (Fin M) :=
    (Finset.univ : Finset (Fin k)).map
      (Function.Embedding.trans (Fin.addNatEmb k)
        (Fin.castLEEmb (by omega : k + k ≤ M))) with hS2def
  -- 计数
  have hc1 : S1.card = k := by
    rw [hS1def, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hc2 : S2.card = k := by
    rw [hS2def, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  -- 成员刻画
  have hmem1 : ∀ i : Fin M, i ∈ S1 ↔ (i : ℕ) < k := by
    intro i
    rw [hS1def, Finset.mem_map]
    constructor
    · rintro ⟨n, -, hn⟩
      simp only [Fin.coe_castLEEmb] at hn
      have hv0 := congrArg Fin.val hn
      rw [Fin.val_castLE] at hv0
      have hnlt : (n : ℕ) < k := n.isLt
      omega
    · intro h
      refine ⟨⟨(i : ℕ), h⟩, Finset.mem_univ _, ?_⟩
      apply Fin.val_injective
      simp only [Fin.coe_castLEEmb, Fin.val_castLE]
  have hmem2 : ∀ i : Fin M, i ∈ S2 ↔ (k ≤ (i : ℕ) ∧ (i : ℕ) < 2 * k) := by
    intro i
    rw [hS2def, Finset.mem_map]
    constructor
    · rintro ⟨n, -, hn⟩
      have hnlt : (n : ℕ) < k := n.isLt
      simp only [Function.Embedding.trans_apply, Fin.coe_castLEEmb] at hn
      have hv0 := congrArg Fin.val hn
      simp only [Fin.val_castLE, Fin.addNatEmb_apply, Fin.val_addNat] at hv0
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨(i : ℕ) - k, by omega⟩, Finset.mem_univ _, ?_⟩
      apply Fin.val_injective
      simp only [Function.Embedding.trans_apply, Fin.coe_castLEEmb,
        Fin.val_castLE, Fin.val_addNat]
      simp
      omega
  -- 不相交
  have hdisj : S1 ∩ S2 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    simp only [Finset.mem_inter] at hi
    rcases hi with ⟨h1, h2⟩
    have e1 := (hmem1 i).mp h1
    have e2 := (hmem2 i).mp h2
    omega
  have hcard : (S1 ∪ S2).card = 2 * k := by
    rw [Finset.card_union, hdisj, hc1, hc2, Finset.card_empty]
    omega
  -- 角距 = 2k
  have hdist : ∑ i, |cornerOf S1 i - cornerOf S2 i| = 2 * (k : ℝ) := by
    have hpc : ∀ i : Fin M, |cornerOf S1 i - cornerOf S2 i|
        = if i ∈ S1 ∪ S2 then 1 else 0 := by
      intro i
      unfold cornerOf
      by_cases h1 : i ∈ S1
      · have h2n : i ∉ S2 := by
          intro h2
          exact absurd (Finset.mem_inter.mpr ⟨h1, h2⟩) (by
            rw [hdisj]; exact Finset.notMem_empty _)
        rw [if_pos h1, if_neg h2n]
        simp only [Finset.mem_union]
        rw [if_pos (Or.inl h1)]
        norm_num
      · by_cases h2 : i ∈ S2
        · rw [if_neg h1, if_pos h2]
          simp only [Finset.mem_union]
          rw [if_pos (Or.inr h2)]
          norm_num
        · rw [if_neg h1, if_neg h2]
          simp only [Finset.mem_union]
          rw [if_neg (by
            intro hc
            rcases hc with h | h
            · exact h1 h
            · exact h2 h)]
          norm_num
    rw [Finset.sum_congr rfl (fun i _ => hpc i)]
    have hsumu : ∑ i : Fin M, (if i ∈ S1 ∪ S2 then (1 : ℝ) else 0)
        = ((S1 ∪ S2).card : ℝ) := by
      calc ∑ i : Fin M, (if i ∈ S1 ∪ S2 then (1 : ℝ) else 0)
          = (∑ i ∈ S1 ∪ S2, (if i ∈ S1 ∪ S2 then (1 : ℝ) else 0))
            + ∑ i ∈ (S1 ∪ S2)ᶜ, (if i ∈ S1 ∪ S2 then (1 : ℝ) else 0) :=
            (Finset.sum_add_sum_compl (S1 ∪ S2) _).symm
        _ = ((S1 ∪ S2).card : ℝ) := by
            have h0 : ∀ i ∈ (S1 ∪ S2)ᶜ,
                (if i ∈ S1 ∪ S2 then (1 : ℝ) else 0) = 0 := by
              intro i hi
              simp only [Finset.mem_compl, Finset.mem_union, not_or] at hi
              rw [if_neg (by
                intro hc
                rcases (Finset.mem_union.mp hc) with h | h
                · exact hi.1 h
                · exact hi.2 h)]
            have h1 : ∀ i ∈ S1 ∪ S2,
                (if i ∈ S1 ∪ S2 then (1 : ℝ) else 0) = 1 :=
              fun i hi => if_pos hi
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul,
              mul_one, Finset.sum_congr rfl h0, Finset.sum_const,
              nsmul_eq_mul, mul_zero, add_zero]
    rw [hsumu, hcard]
    push_cast
    ring
  -- 装配（round 15 已验证骨架）
  obtain ⟨θ1, hcube1, hco1⟩ := hcover S1 hc1
  obtain ⟨θ2, hcube2, hco2⟩ := hcover S2 hc2
  have hd1 : ∀ j, |θ1 j - θ2 j| ≤ 1 := by
    intro j
    obtain ⟨a1, c1⟩ := hcube1 j
    obtain ⟨a2, c2⟩ := hcube2 j
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have hlip12 : ∑ i, |R θ1 i - R θ2 i| ≤ L * 1 := hlip hd1
  rw [mul_one] at hlip12
  have htri : ∑ i, |cornerOf S1 i - cornerOf S2 i|
      ≤ (∑ i, |cornerOf S1 i - R θ1 i|) + ∑ i, |R θ1 i - R θ2 i|
        + (∑ i, |R θ2 i - cornerOf S2 i|) := by
    have hpc : ∀ i : Fin M, |cornerOf S1 i - cornerOf S2 i|
        ≤ |cornerOf S1 i - R θ1 i| + |R θ1 i - R θ2 i|
          + |R θ2 i - cornerOf S2 i| := by
      intro i
      have e1 := abs_triangle (cornerOf S1 i) (R θ1 i) (cornerOf S2 i)
      have e2 := abs_triangle (R θ1 i) (R θ2 i) (cornerOf S2 i)
      linarith
    calc ∑ i, |cornerOf S1 i - cornerOf S2 i|
        ≤ ∑ i, (|cornerOf S1 i - R θ1 i| + |R θ1 i - R θ2 i|
            + |R θ2 i - cornerOf S2 i|) :=
          Finset.sum_le_sum (fun i _ => hpc i)
      _ = (∑ i, |cornerOf S1 i - R θ1 i|) + ∑ i, |R θ1 i - R θ2 i|
          + ∑ i, |R θ2 i - cornerOf S2 i| := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have ecom1 : ∑ i, |R θ1 i - cornerOf S1 i|
      = ∑ i, |cornerOf S1 i - R θ1 i| :=
    Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)
  have ecom2 : ∑ i, |R θ2 i - cornerOf S2 i|
      = ∑ i, |cornerOf S2 i - R θ2 i| :=
    Finset.sum_congr rfl (fun i _ => abs_sub_comm _ _)
  rw [ecom1] at hco1
  rw [ecom2] at hco2
  rw [hdist] at htri
  linarith

end AnsatzLipschitz


section ProdState

/-- Head–tail decomposition of the binary outcome space. -/
private def funSuccEquiv (n : ℕ) : (Fin 2 × (Fin n → Fin 2)) ≃ (Fin (n + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun o := (o 0, Fin.tail o)
  left_inv p := by
    ext <;> simp
  right_inv o := Fin.cons_self_tail o

/-- Summation collapse over the binary function space:
`∑_o ∏_j h_j (o j) = ∏_j (∑_c h_j c)`. -/
theorem sum_prod_eq_prod_sum {n : ℕ} (h : Fin n → Fin 2 → ℝ) :
    ∑ o : Fin n → Fin 2, ∏ j, h j (o j) = ∏ j, ∑ c, h j c := by
  have e1 := Finset.prod_univ_sum
    (t := fun _ => (Finset.univ : Finset (Fin 2))) (f := fun j c => h j c)
  rw [Fintype.piFinset_univ] at e1
  exact e1.symm

/-- **ℓ₁ subadditivity for two-branch product weights** (the ℓ₁ form of
total-variation submultiplicativity for product measures): if each slot's
two branch weights are nonnegative with branch-sums `1`, then the ℓ₁
distance of the product vectors is at most the sum of the per-slot ℓ₁
distances. Proof: induction on the slot count via the head–tail split,
triangle inequality, and separation of the double sums. -/
theorem l1_prod_le_sum_l1 : ∀ (n : ℕ) (a b : Fin n → Fin 2 → ℝ),
    (∀ j c, 0 ≤ a j c) → (∀ j, ∑ c, a j c = 1) →
    (∀ j c, 0 ≤ b j c) → (∀ j, ∑ c, b j c = 1) →
    ∑ o : Fin n → Fin 2, |∏ j, a j (o j) - ∏ j, b j (o j)|
      ≤ ∑ j, ∑ c, |a j c - b j c|
  | 0 => by
      intro a b _ _ _ _
      simp
  | n + 1 => by
      intro a b ha hha hb hhb
      have hBnn : ∀ t : Fin n → Fin 2, 0 ≤ ∏ j, a j.succ (t j) :=
        fun t => Finset.prod_nonneg fun j _ => ha j.succ (t j)
      have hB'nn : ∀ t : Fin n → Fin 2, 0 ≤ ∏ j, b j.succ (t j) :=
        fun t => Finset.prod_nonneg fun j _ => hb j.succ (t j)
      have hBsum : ∑ t : Fin n → Fin 2, ∏ j, a j.succ (t j) = 1 := by
        rw [sum_prod_eq_prod_sum,
          Finset.prod_congr rfl (fun j _ => hha j.succ), Finset.prod_const_one]
      rw [← Fintype.sum_equiv (funSuccEquiv n)
        (fun p => |a 0 p.1 * ∏ j, a j.succ (p.2 j)
          - b 0 p.1 * ∏ j, b j.succ (p.2 j)|)
        (fun o => |∏ j, a j (o j) - ∏ j, b j (o j)|)
        (fun p => by
          have he : ∀ q : Fin 2 × (Fin n → Fin 2),
              (funSuccEquiv n) q = Fin.cons q.1 q.2 := fun q => rfl
          simp only [he, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ])]
      rw [Fintype.sum_prod_type]
      have htri : ∀ x : Fin 2, ∀ t : Fin n → Fin 2,
          |a 0 x * ∏ j, a j.succ (t j) - b 0 x * ∏ j, b j.succ (t j)|
            ≤ |a 0 x - b 0 x| * ∏ j, a j.succ (t j)
              + b 0 x * |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)| := by
        intro x t
        have hid : a 0 x * ∏ j, a j.succ (t j) - b 0 x * ∏ j, b j.succ (t j)
            = (a 0 x - b 0 x) * ∏ j, a j.succ (t j)
              + b 0 x * (∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)) := by ring
        rw [hid]
        calc |(a 0 x - b 0 x) * ∏ j, a j.succ (t j)
                + b 0 x * (∏ j, a j.succ (t j) - ∏ j, b j.succ (t j))|
            ≤ |(a 0 x - b 0 x) * ∏ j, a j.succ (t j)|
              + |b 0 x * (∏ j, a j.succ (t j) - ∏ j, b j.succ (t j))| :=
              abs_add_le _ _
          _ = |a 0 x - b 0 x| * |∏ j, a j.succ (t j)|
              + |b 0 x| * |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)| := by
              rw [abs_mul, abs_mul]
          _ = |a 0 x - b 0 x| * ∏ j, a j.succ (t j)
              + b 0 x * |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)| := by
              rw [abs_of_nonneg (hBnn t), abs_of_nonneg (hb 0 x)]
      have hIH : ∑ t : Fin n → Fin 2,
          |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)|
          ≤ ∑ j : Fin n, ∑ c, |a j.succ c - b j.succ c| :=
        l1_prod_le_sum_l1 n (fun j => a j.succ) (fun j => b j.succ)
          (fun j c => ha j.succ c) (fun j => hha j.succ)
          (fun j c => hb j.succ c) (fun j => hhb j.succ)
      calc ∑ x : Fin 2, ∑ t : Fin n → Fin 2,
          |a 0 x * ∏ j, a j.succ (t j) - b 0 x * ∏ j, b j.succ (t j)|
          ≤ ∑ x : Fin 2, ∑ t : Fin n → Fin 2,
              (|a 0 x - b 0 x| * ∏ j, a j.succ (t j)
                + b 0 x * |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)|) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun t _ => htri x t
        _ = (∑ x : Fin 2, |a 0 x - b 0 x|)
              * (∑ t : Fin n → Fin 2, ∏ j, a j.succ (t j))
              + (∑ x : Fin 2, b 0 x)
              * (∑ t : Fin n → Fin 2, |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)|) := by
            have e1 : ∀ x : Fin 2, ∑ t : Fin n → Fin 2,
                (|a 0 x - b 0 x| * ∏ j, a j.succ (t j)
                  + b 0 x * |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)|)
                = |a 0 x - b 0 x| * (∑ t : Fin n → Fin 2, ∏ j, a j.succ (t j))
                  + b 0 x * (∑ t : Fin n → Fin 2,
                    |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)|) := by
              intro x
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            rw [Finset.sum_congr rfl (fun x _ => e1 x), Finset.sum_add_distrib,
              Finset.sum_mul, Finset.sum_mul]
        _ = (∑ x : Fin 2, |a 0 x - b 0 x|)
              + (∑ t : Fin n → Fin 2, |∏ j, a j.succ (t j) - ∏ j, b j.succ (t j)|) := by
            rw [hBsum, hhb 0]
            ring
        _ ≤ (∑ x : Fin 2, |a 0 x - b 0 x|)
              + ∑ j : Fin n, ∑ c, |a j.succ c - b j.succ c| :=
            add_le_add (le_refl _) hIH
        _ = ∑ j : Fin (n + 1), ∑ c, |a j c - b j c| := by
            rw [Fin.sum_univ_succ (f := fun j => ∑ c, |a j c - b j c|)]

/-- The per-qubit two-branch RY weight. -/
noncomputable def ryBranch (t : ℝ) (c : Fin 2) : ℝ :=
  if c = 0 then (Real.cos (t / 2)) ^ 2 else (Real.sin (t / 2)) ^ 2

theorem ryBranch_nonneg (t : ℝ) (c : Fin 2) : 0 ≤ ryBranch t c := by
  unfold ryBranch
  by_cases h : c = 0 <;> simp [h] <;> positivity

theorem ryBranch_sum_eq_one (t : ℝ) : ∑ c, ryBranch t c = 1 := by
  unfold ryBranch
  rw [Fin.sum_univ_two, if_pos rfl, if_neg (by decide : ¬(1 : Fin 2) = 0),
    cos_sq_half_eq, sin_sq_half_eq]
  field_simp
  ring

/-- The `n`-qubit product RY probability map (source eq. (1) at `N = n`):
each outcome's probability is the product of per-qubit branch weights. -/
noncomputable def ryProdProb (n : ℕ) (θ : Fin n → ℝ) : (Fin n → Fin 2) → ℝ :=
  fun o => ∏ j, ryBranch (θ j) (o j)

/-- Sanity: the product RY family is a probability vector. -/
theorem ryProdProb_sum_eq_one (n : ℕ) (θ : Fin n → ℝ) :
    ∑ o : Fin n → Fin 2, ryProdProb n θ o = 1 := by
  unfold ryProdProb
  rw [sum_prod_eq_prod_sum,
    Finset.prod_congr rfl (fun j _ => ryBranch_sum_eq_one (θ j)),
    Finset.prod_const_one]

/-- **Multi-qubit product RY Lipschitz (`L_p = n`)**: the ℓ∞→ℓ₁
witness-form Lipschitz constant of the `n`-qubit product RY probability
map is the qubit count (via ℓ₁ subadditivity; each slot's two-branch ℓ₁
is at most the angle difference by the half-angle identities). -/
theorem ryProdProb_lipschitz (n : ℕ) (θ θ' : Fin n → ℝ) (d : ℝ)
    (hd : ∀ j, |θ j - θ' j| ≤ d) :
    ∑ o : Fin n → Fin 2, |ryProdProb n θ o - ryProdProb n θ' o|
      ≤ (n : ℝ) * d := by
  have hslot : ∀ j, ∑ c, |ryBranch (θ j) c - ryBranch (θ' j) c|
      ≤ |θ j - θ' j| := by
    intro j
    have hc := abs_cos_sq_half_sub_le (θ j) (θ' j)
    have hs := abs_sin_sq_half_sub_le (θ j) (θ' j)
    unfold ryBranch
    rw [Fin.sum_univ_two, if_pos rfl, if_neg (by decide : ¬(1 : Fin 2) = 0),
      if_pos rfl, if_neg (by decide : ¬(1 : Fin 2) = 0)]
    linarith
  have hmain := l1_prod_le_sum_l1 n
    (fun j c => ryBranch (θ j) c) (fun j c => ryBranch (θ' j) c)
    (fun j c => ryBranch_nonneg (θ j) c) (fun j => ryBranch_sum_eq_one (θ j))
    (fun j c => ryBranch_nonneg (θ' j) c) (fun j => ryBranch_sum_eq_one (θ' j))
  unfold ryProdProb at hmain
  calc ∑ o : Fin n → Fin 2, |ryProdProb n θ o - ryProdProb n θ' o|
      ≤ ∑ j, ∑ c, |ryBranch (θ j) c - ryBranch (θ' j) c| := hmain
    _ ≤ ∑ j, |θ j - θ' j| := Finset.sum_le_sum fun j _ => hslot j
    _ ≤ (n : ℝ) * d := by
        calc ∑ j, |θ j - θ' j| ≤ ∑ j : Fin n, d :=
              Finset.sum_le_sum fun j _ => hd j
          _ = (n : ℝ) * d := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- Multi-qubit product RY readout composed with per-outcome mappers:
`(LG * n)`-Lipschitz in the witness form (function-space outcomes). -/
theorem ryProd_readout_lipschitz (n : ℕ) (G : (Fin n → Fin 2) → ℝ → ℝ)
    {LG : ℝ} (hLG : 0 ≤ LG)
    (hG : ∀ o x y, |G o x - G o y| ≤ LG * |x - y|) :
    ∀ ⦃θ θ' : Fin n → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ o, |G o (ryProdProb n θ o) - G o (ryProdProb n θ' o)|
        ≤ (LG * (n : ℝ)) * d := by
  intro θ θ' d hd
  have hstep : ∑ o, |G o (ryProdProb n θ o) - G o (ryProdProb n θ' o)|
      ≤ LG * ∑ o, |ryProdProb n θ o - ryProdProb n θ' o| := by
    calc ∑ o, |G o (ryProdProb n θ o) - G o (ryProdProb n θ' o)|
        ≤ ∑ o, LG * |ryProdProb n θ o - ryProdProb n θ' o| :=
          Finset.sum_le_sum fun o _ => hG o _ _
      _ = LG * ∑ o, |ryProdProb n θ o - ryProdProb n θ' o| := by rw [Finset.mul_sum]
  calc ∑ o, |G o (ryProdProb n θ o) - G o (ryProdProb n θ' o)|
      ≤ LG * ∑ o, |ryProdProb n θ o - ryProdProb n θ' o| := hstep
    _ ≤ LG * ((n : ℝ) * d) :=
        mul_le_mul_of_nonneg_left (ryProdProb_lipschitz n θ θ' d hd) hLG
    _ = (LG * (n : ℝ)) * d := by ring

end ProdState


section Circuit

variable {α : Type*} [Fintype α]

/-- The ℓ₂-norm as a finite sum. -/
noncomputable def nrm (x : α → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

theorem nrm_nonneg (x : α → ℝ) : 0 ≤ nrm x := Real.sqrt_nonneg _

/-- Cauchy–Schwarz in `nrm` form. -/
theorem nrm_inner_le (a b : α → ℝ) : ∑ i, a i * b i ≤ nrm a * nrm b := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hA : (0 : ℝ) ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : (0 : ℝ) ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq : (∑ i, a i * b i) ^ 2 ≤ (nrm a * nrm b) ^ 2 := by
    unfold nrm
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    exact h
  exact (abs_le.mp (abs_le_of_sq_le_sq hsq
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).2

/-- Minkowski for `nrm`. -/
theorem nrm_add_le (a b : α → ℝ) : nrm (a + b) ≤ nrm a + nrm b := by
  have hA : (0 : ℝ) ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : (0 : ℝ) ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hna : nrm a ^ 2 = ∑ i, a i ^ 2 := by
    unfold nrm; rw [Real.sq_sqrt hA]
  have hnb : nrm b ^ 2 = ∑ i, b i ^ 2 := by
    unfold nrm; rw [Real.sq_sqrt hB]
  have hinner := nrm_inner_le a b
  have hsumsq : ∑ i, (a i + b i) ^ 2
      = nrm a ^ 2 + 2 * ∑ i, a i * b i + nrm b ^ 2 := by
    rw [Finset.sum_congr rfl (fun i _ => (by ring : (a i + b i) ^ 2
        = a i ^ 2 + 2 * (a i * b i) + b i ^ 2)), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.mul_sum, ← hna, ← hnb]
  have hle : ∑ i, (a i + b i) ^ 2 ≤ (nrm a + nrm b) ^ 2 := by
    rw [hsumsq]
    nlinarith [hinner, sq_nonneg (nrm a - nrm b)]
  calc nrm (a + b) = Real.sqrt (∑ i, (a i + b i) ^ 2) := rfl
    _ ≤ Real.sqrt ((nrm a + nrm b) ^ 2) := Real.sqrt_le_sqrt hle
    _ = nrm a + nrm b := Real.sqrt_sq (add_nonneg (nrm_nonneg _) (nrm_nonneg _))

/-- ℓ₁ of squared amplitudes is at most twice the ℓ₂ distance of the
amplitudes, for unit vectors (Cauchy–Schwarz + Minkowski). -/
theorem l1_sq_le_two_nrm (a b : α → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) :
    ∑ i, |a i ^ 2 - b i ^ 2| ≤ 2 * nrm (a - b) := by
  have hA : (0 : ℝ) ≤ ∑ i, (a i - b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : (0 : ℝ) ≤ ∑ i, (a i + b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hX : (0 : ℝ) ≤ ∑ i, |a i ^ 2 - b i ^ 2| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hpt : ∀ i, |a i ^ 2 - b i ^ 2| = |a i - b i| * |a i + b i| := by
    intro i
    have he : (a i - b i) * (a i + b i) = a i ^ 2 - b i ^ 2 := by ring
    rw [← abs_mul, he]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |a i - b i|) (fun i => |a i + b i|)
  have hu : ∑ i, |a i - b i| ^ 2 = ∑ i, (a i - b i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs (a i - b i)
  have hv : ∑ i, |a i + b i| ^ 2 = ∑ i, (a i + b i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => sq_abs (a i + b i)
  rw [hu, hv] at hcs
  have hXsq : (∑ i, |a i ^ 2 - b i ^ 2|) ^ 2
      ≤ (∑ i, (a i - b i) ^ 2) * (∑ i, (a i + b i) ^ 2) := by
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    exact hcs
  have h2 : Real.sqrt (∑ i, (a i + b i) ^ 2) ≤ 2 := by
    have hMk := nrm_add_le a b
    have hna : nrm a = 1 := by unfold nrm; rw [ha]; norm_num
    have hnb : nrm b = 1 := by unfold nrm; rw [hb]; norm_num
    rw [hna, hnb] at hMk
    have hMk2 : Real.sqrt (∑ i, (a i + b i) ^ 2) ≤ 1 + 1 := hMk
    linarith
  calc ∑ i, |a i ^ 2 - b i ^ 2|
      = Real.sqrt ((∑ i, |a i ^ 2 - b i ^ 2|) ^ 2) := (Real.sqrt_sq hX).symm
    _ ≤ Real.sqrt ((∑ i, (a i - b i) ^ 2) * (∑ i, (a i + b i) ^ 2)) :=
        Real.sqrt_le_sqrt hXsq
    _ = Real.sqrt (∑ i, (a i - b i) ^ 2) * Real.sqrt (∑ i, (a i + b i) ^ 2) :=
        Real.sqrt_mul hA (∑ i, (a i + b i) ^ 2)
    _ ≤ Real.sqrt (∑ i, (a i - b i) ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = 2 * nrm (a - b) := by simp only [nrm, Pi.sub_apply]; ring

variable {p : ℕ}

/-- The circuit state: fold the gate family along `Fin p` (gate `0`
outermost). -/
def circuitState : (p : ℕ) → (R : Fin p → ℝ → (α → ℝ) → (α → ℝ)) →
    (α → ℝ) → (Fin p → ℝ) → (α → ℝ)
  | 0, _, x₀, _ => x₀
  | p + 1, R, x₀, θ => R ⟨0, by omega⟩ (θ ⟨0, by omega⟩)
      (circuitState p (fun j => R j.succ) x₀ (fun j => θ j.succ))

/-- Norm preservation along the circuit (from per-gate norm
preservation). -/
theorem circuitState_nrm_eq : ∀ (p : ℕ) (R : Fin p → ℝ → (α → ℝ) → (α → ℝ))
    (Hnorm : ∀ (j : Fin p) t x, ∑ i, (R j t x i) ^ 2 = ∑ i, x i ^ 2)
    (x₀ : α → ℝ) (θ : Fin p → ℝ),
    nrm (circuitState p R x₀ θ) = nrm x₀ := by
  intro p
  induction p with
  | zero => intro R Hnorm x₀ θ; simp [circuitState, nrm]
  | succ p ih =>
      intro R Hnorm x₀ θ
      simp only [circuitState]
      have hn := Hnorm ⟨0, by omega⟩ (θ ⟨0, by omega⟩)
        (circuitState p (fun j => R j.succ) x₀ (fun j => θ j.succ))
      calc nrm (R ⟨0, by omega⟩ (θ ⟨0, by omega⟩)
            (circuitState p (fun j => R j.succ) x₀ (fun j => θ j.succ)))
          = nrm (circuitState p (fun j => R j.succ) x₀ (fun j => θ j.succ)) := by
            unfold nrm; rw [hn]
        _ = nrm x₀ := ih (fun j => R j.succ) (fun j t x => Hnorm j.succ t x) x₀
            (fun j => θ j.succ)

/-- **The telescoping bound**: if every gate preserves norms, contracts
ℓ₂ distances, and is `c`-Lipschitz in its own angle, then the composite
state is `c`-per-coordinate ℓ₂-Lipschitz — regardless of depth or
entangling structure. -/
theorem circuitState_nrm_le (c : ℝ) : ∀ (p : ℕ)
    (R : Fin p → ℝ → (α → ℝ) → (α → ℝ))
    (Hnorm : ∀ (j : Fin p) t x, ∑ i, (R j t x i) ^ 2 = ∑ i, x i ^ 2)
    (Hdist : ∀ (j : Fin p) t x y, nrm (R j t x - R j t y) ≤ nrm (x - y))
    (Hlip : ∀ (j : Fin p) t t' x, nrm (R j t x - R j t' x) ≤ c * |t - t'| * nrm x)
    (x₀ : α → ℝ) (θ θ' : Fin p → ℝ),
      nrm (circuitState p R x₀ θ - circuitState p R x₀ θ')
        ≤ c * ∑ j, |θ j - θ' j| * nrm x₀ := by
  intro p
  induction p with
  | zero => intro R Hnorm Hdist Hlip x₀ θ θ'; simp [circuitState, nrm]
  | succ p ih =>
      intro R Hnorm Hdist Hlip x₀ θ θ'
      simp only [circuitState]
      set u := circuitState p (fun j => R j.succ) x₀ (fun j => θ j.succ) with hu
      set v := circuitState p (fun j => R j.succ) x₀ (fun j => θ' j.succ) with hv
      have hunit : nrm u = nrm x₀ := circuitState_nrm_eq p (fun j => R j.succ)
        (fun j t x => Hnorm j.succ t x) x₀ (fun j => θ j.succ)
      have hsplit : R ⟨0, by omega⟩ (θ ⟨0, by omega⟩) u
            - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) v
          = (R ⟨0, by omega⟩ (θ ⟨0, by omega⟩) u
            - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u)
            + (R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u
            - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) v) := by
        funext i
        simp [Pi.sub_apply, sub_add_sub_cancel]
      have h1 : nrm (R ⟨0, by omega⟩ (θ ⟨0, by omega⟩) u
            - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u)
          ≤ c * |θ ⟨0, by omega⟩ - θ' ⟨0, by omega⟩| * nrm x₀ := by
        have h := Hlip ⟨0, by omega⟩ (θ ⟨0, by omega⟩)
          (θ' ⟨0, by omega⟩) u
        rwa [hunit] at h
      have h2 : nrm (R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u
            - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) v)
          ≤ c * ∑ j : Fin p, |θ j.succ - θ' j.succ| * nrm x₀ := by
        have hd := Hdist ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u v
        have hih := ih (fun j => R j.succ)
          (fun j t x => Hnorm j.succ t x)
          (fun j t x y => Hdist j.succ t x y)
          (fun j t t' x => Hlip j.succ t t' x) x₀
          (fun j => θ j.succ) (fun j => θ' j.succ)
        exact hd.trans hih
      rw [hsplit]
      calc nrm ((R ⟨0, by omega⟩ (θ ⟨0, by omega⟩) u
              - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u)
            + (R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u
              - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) v))
          ≤ nrm (R ⟨0, by omega⟩ (θ ⟨0, by omega⟩) u
                - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u)
              + nrm (R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) u
                - R ⟨0, by omega⟩ (θ' ⟨0, by omega⟩) v) :=
              nrm_add_le _ _
        _ ≤ c * |θ ⟨0, by omega⟩ - θ' ⟨0, by omega⟩| * nrm x₀
              + c * ∑ j : Fin p, |θ j.succ - θ' j.succ| * nrm x₀ :=
              add_le_add h1 h2
        _ = c * ∑ j : Fin (p + 1), |θ j - θ' j| * nrm x₀ := by
              have hsum : ∑ j : Fin (p + 1), |θ j - θ' j| * nrm x₀
                  = |θ ⟨0, by omega⟩ - θ' ⟨0, by omega⟩| * nrm x₀
                    + ∑ j : Fin p, |θ j.succ - θ' j.succ| * nrm x₀ :=
                Fin.sum_univ_succ (f := fun j => |θ j - θ' j| * nrm x₀)
              rw [hsum]
              ring

/-- **Depth/entanglement-agnostic circuit Born Lipschitz (G10).** For a
gate family that preserves norms, contracts ℓ₂ distances and is
`c`-Lipschitz per angle, the Born map `θ ↦ (amplitudes)²` is
`2c`-per-coordinate ℓ₁-Lipschitz, so `(2c·p)`-Lipschitz in the witness
form — the constant depends only on the trainable-angle count `p`,
not on depth or entangling structure. RY gates satisfy the interface
with `c = 1/2`; constant unitaries (entanglers) have `c = 0` and fold
into adjacent gates preserving both properties. -/
theorem bornCircuit_lipschitz (c : ℝ) (hc : 0 ≤ c)
    (R : Fin p → ℝ → (α → ℝ) → (α → ℝ))
    (Hnorm : ∀ (j : Fin p) t x, ∑ i, (R j t x i) ^ 2 = ∑ i, x i ^ 2)
    (Hdist : ∀ (j : Fin p) t x y, nrm (R j t x - R j t y) ≤ nrm (x - y))
    (Hlip : ∀ (j : Fin p) t t' x, nrm (R j t x - R j t' x) ≤ c * |t - t'| * nrm x)
    (x₀ : α → ℝ) (hx₀ : ∑ i, x₀ i ^ 2 = 1) :
    ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ i, |(circuitState p R x₀ θ i) ^ 2 - (circuitState p R x₀ θ' i) ^ 2|
        ≤ (2 * c * (p : ℝ)) * d := by
  intro θ θ' d hd
  have hun : ∀ φ : Fin p → ℝ, ∑ i, (circuitState p R x₀ φ i) ^ 2 = 1 := by
    intro φ
    have h := circuitState_nrm_eq p R Hnorm x₀ φ
    have hnx : nrm x₀ = 1 := by
      unfold nrm; rw [hx₀]; norm_num
    have h2 : nrm (circuitState p R x₀ φ) = 1 := by rw [h, hnx]
    calc ∑ i, (circuitState p R x₀ φ i) ^ 2
        = (nrm (circuitState p R x₀ φ)) ^ 2 := by
          unfold nrm
          rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      _ = 1 := by
          rw [h2]
          norm_num
  have htelescope := circuitState_nrm_le c p R Hnorm Hdist Hlip x₀ θ θ'
  have hmain := l1_sq_le_two_nrm (circuitState p R x₀ θ)
    (circuitState p R x₀ θ') (hun θ) (hun θ')
  calc ∑ i, |(circuitState p R x₀ θ i) ^ 2 - (circuitState p R x₀ θ' i) ^ 2|
      ≤ 2 * nrm (circuitState p R x₀ θ - circuitState p R x₀ θ') := hmain
    _ ≤ 2 * (c * ∑ j, |θ j - θ' j| * nrm x₀) :=
        mul_le_mul_of_nonneg_left htelescope (by norm_num)
    _ = 2 * (c * ∑ j, |θ j - θ' j|) := by
        have hn : nrm x₀ = 1 := by
          unfold nrm; rw [hx₀]; norm_num
        rw [hn]
        simp
    _ ≤ 2 * (c * ((p : ℝ) * d)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
        refine mul_le_mul_of_nonneg_left ?_ hc
        calc ∑ j, |θ j - θ' j| ≤ ∑ j : Fin p, d := Finset.sum_le_sum fun j _ => hd j
          _ = (p : ℝ) * d := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ = (2 * c * (p : ℝ)) * d := by ring

variable {M : ℕ}

/-- **Packing bridge for general circuits (G10).** No gate family as in
`bornCircuit_lipschitz` with `p` trainable angles, composed with an
`L_G`-Lipschitz mapper, covers the `M`-outcome Boolean cube at
accuracy `1/4`: the packing separation applies with the composite
constant `L_G * 2c * p` — depth and entangling structure cannot beat
the parameter-count barrier. -/
theorem circuit_packing (c L_G : ℝ) (hc : 0 ≤ c)
    (hL : (1 : ℝ) ≤ L_G * (2 * c * (p : ℝ)))
    (R : Fin p → ℝ → (Fin M → ℝ) → (Fin M → ℝ))
    (Hnorm : ∀ (j : Fin p) t x, ∑ i, (R j t x i) ^ 2 = ∑ i, x i ^ 2)
    (Hdist : ∀ (j : Fin p) t x y, nrm (R j t x - R j t y) ≤ nrm (x - y))
    (Hlip : ∀ (j : Fin p) t t' x, nrm (R j t x - R j t' x) ≤ c * |t - t'| * nrm x)
    (x₀ : Fin M → ℝ) (hx₀ : ∑ i, x₀ i ^ 2 = 1)
    (G : Fin M → ℝ → ℝ) (hG : ∀ i x y, |G i x - G i y| ≤ L_G * |x - y|)
    (hLG : 0 ≤ L_G)
    (hcover : ∀ b : Fin M → Bool, ∃ θ : Fin p → ℝ,
      (∀ j, θ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |G i ((circuitState p R x₀ θ i) ^ 2) - cornerVec M b i| ≤ 1 / 4) :
    2 ^ M ≤ (2 * Nat.ceil (2 * (L_G * (2 * c * (p : ℝ))))) ^ p := by
  have hcomp : ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ i, |G i ((circuitState p R x₀ θ i) ^ 2)
        - G i ((circuitState p R x₀ θ' i) ^ 2)|
        ≤ (L_G * (2 * c * (p : ℝ))) * d := by
    intro θ θ' d hd
    have hb := bornCircuit_lipschitz c hc R Hnorm Hdist Hlip x₀ hx₀ hd
    have hstep : ∑ i, |G i ((circuitState p R x₀ θ i) ^ 2)
        - G i ((circuitState p R x₀ θ' i) ^ 2)|
        ≤ L_G * ∑ i, |(circuitState p R x₀ θ i) ^ 2
          - (circuitState p R x₀ θ' i) ^ 2| := by
      calc ∑ i, |G i ((circuitState p R x₀ θ i) ^ 2)
            - G i ((circuitState p R x₀ θ' i) ^ 2)|
          ≤ ∑ i, L_G * |(circuitState p R x₀ θ i) ^ 2
            - (circuitState p R x₀ θ' i) ^ 2| :=
            Finset.sum_le_sum fun i _ => hG i _ _
        _ = L_G * ∑ i, |(circuitState p R x₀ θ i) ^ 2
            - (circuitState p R x₀ θ' i) ^ 2| := by rw [Finset.mul_sum]
    calc ∑ i, |G i ((circuitState p R x₀ θ i) ^ 2)
          - G i ((circuitState p R x₀ θ' i) ^ 2)|
        ≤ L_G * ∑ i, |(circuitState p R x₀ θ i) ^ 2
          - (circuitState p R x₀ θ' i) ^ 2| := hstep
      _ ≤ L_G * ((2 * c * (p : ℝ)) * d) :=
          mul_le_mul_of_nonneg_left hb hLG
      _ = (L_G * (2 * c * (p : ℝ))) * d := by ring
  exact packing_separation hL hcomp hcover

end Circuit



section TensorInstance

variable {n : ℕ}

/-- Flip the `j`-th bit of a binary string. -/
def flipBit (j : Fin n) (o : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun k => if k = j then (if o j = 0 then 1 else 0) else o k

theorem flipBit_self (j : Fin n) (o : Fin n → Fin 2) :
    flipBit j o j = if o j = 0 then 1 else 0 := by
  simp [flipBit]

theorem flipBit_ne (j : Fin n) (o : Fin n → Fin 2) {k : Fin n} (hk : k ≠ j) :
    flipBit j o k = o k := by
  simp [flipBit, hk]

theorem flipBit_invol (j : Fin n) (o : Fin n → Fin 2) :
    flipBit j (flipBit j o) = o := by
  funext k
  by_cases hk : k = j
  · subst hk
    have hlt := (o k).isLt
    rcases (show (o k).val = 0 ∨ (o k).val = 1 by omega) with hv | hv
    · have h0 : o k = 0 := Fin.ext hv
      simp [flipBit, h0]
    · have h1 : o k = 1 := Fin.ext hv
      simp [flipBit, h1]
  · rw [flipBit_ne j _ hk, flipBit_ne j _ hk]

theorem sum_flipBit_eq (j : Fin n) (g : (Fin n → Fin 2) → ℝ) :
    ∑ o, g (flipBit j o) = ∑ o, g o := by
  have hinj : Function.Injective (flipBit j) := by
    intro a b hab
    have := congrArg (flipBit j) hab
    rw [flipBit_invol, flipBit_invol] at this
    exact this
  have hsurj : Function.Surjective (flipBit j) := by
    intro b
    exact ⟨flipBit j b, flipBit_invol j b⟩
  exact Fintype.sum_bijective (flipBit j) ⟨hinj, hsurj⟩
    (fun o => g (flipBit j o)) g (fun _ => rfl)

/-- The RY gate on qubit `j`: real amplitudes, outcome space the binary
strings (source eq. (1) at `N = n`, one gate). -/
noncomputable def ryTensorGate (j : Fin n) (t : ℝ) :
    ((Fin n → Fin 2) → ℝ) → ((Fin n → Fin 2) → ℝ) :=
  fun x o => Real.cos (t / 2) * x o
    + (if o j = 0 then -Real.sin (t / 2) else Real.sin (t / 2)) * x (flipBit j o)

theorem ryTensorGate_norm (j : Fin n) (t : ℝ) (x : (Fin n → Fin 2) → ℝ) :
    ∑ o, (ryTensorGate j t x o) ^ 2 = ∑ o, x o ^ 2 := by
  have hpair : ∀ o : Fin n → Fin 2,
      (ryTensorGate j t x o) ^ 2 + (ryTensorGate j t x (flipBit j o)) ^ 2
        = x o ^ 2 + x (flipBit j o) ^ 2 := by
    intro o
    have hcs : (Real.cos (t / 2)) ^ 2 + (Real.sin (t / 2)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (t / 2)
    by_cases h : o j = 0
    · have hf2 : (flipBit j o) j = 1 := by rw [flipBit_self]; simp [h]
      unfold ryTensorGate
      rw [hf2, flipBit_invol j o]
      simp only [if_pos h, if_neg (by decide : ¬(1 : Fin 2) = 0)]
      nlinarith [hcs]
    · have hf2 : (flipBit j o) j = 0 := by rw [flipBit_self]; simp [h]
      unfold ryTensorGate
      rw [hf2, flipBit_invol j o]
      simp only [if_neg h, if_true]
      nlinarith [hcs]
  calc ∑ o, (ryTensorGate j t x o) ^ 2
      = ((∑ o, (ryTensorGate j t x o) ^ 2)
          + ∑ o, (ryTensorGate j t x (flipBit j o)) ^ 2) / 2 := by
        have hT : ∑ o, (ryTensorGate j t x (flipBit j o)) ^ 2
            = ∑ o, (ryTensorGate j t x o) ^ 2 :=
          sum_flipBit_eq j (fun o => (ryTensorGate j t x o) ^ 2)
        rw [hT]; ring
    _ = (∑ o, ((ryTensorGate j t x o) ^ 2
          + (ryTensorGate j t x (flipBit j o)) ^ 2)) / 2 := by
        rw [Finset.sum_add_distrib]
    _ = (∑ o, (x o ^ 2 + x (flipBit j o) ^ 2)) / 2 := by
        rw [Finset.sum_congr rfl (fun o _ => hpair o)]
    _ = ((∑ o, x o ^ 2) + ∑ o, x (flipBit j o) ^ 2) / 2 := by
        rw [Finset.sum_add_distrib]
    _ = ∑ o, x o ^ 2 := by
        rw [sum_flipBit_eq j (fun o => x o ^ 2)]; ring

theorem ryTensorGate_sub (j : Fin n) (t : ℝ) (x y : (Fin n → Fin 2) → ℝ) :
    ryTensorGate j t (x - y)
      = (ryTensorGate j t x) - (ryTensorGate j t y) := by
  funext o
  unfold ryTensorGate
  simp only [Pi.sub_apply]
  ring

theorem ryTensorGate_dist (j : Fin n) (t : ℝ) (x y : (Fin n → Fin 2) → ℝ) :
    nrm (ryTensorGate j t x - ryTensorGate j t y) ≤ nrm (x - y) := by
  have h : ryTensorGate j t x - ryTensorGate j t y
      = ryTensorGate j t (x - y) := (ryTensorGate_sub j t x y).symm
  rw [h]
  unfold nrm
  rw [ryTensorGate_norm j t (x - y)]

theorem ryTensorGate_lipschitz (j : Fin n) (t t' : ℝ) (x : (Fin n → Fin 2) → ℝ) :
    nrm (ryTensorGate j t x - ryTensorGate j t' x)
      ≤ (1 / 2) * |t - t'| * nrm x := by
  have hpair : ∀ o : Fin n → Fin 2,
      ((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2
        + ((ryTensorGate j t x (flipBit j o)) - (ryTensorGate j t' x (flipBit j o))) ^ 2
      = ((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
          + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2)
        * (x o ^ 2 + x (flipBit j o) ^ 2) := by
    intro o
    by_cases h : o j = 0
    · have hf2 : (flipBit j o) j = 1 := by rw [flipBit_self]; simp [h]
      unfold ryTensorGate
      rw [hf2, flipBit_invol j o]
      simp only [if_pos h, if_neg (by decide : ¬(1 : Fin 2) = 0)]
      ring
    · have hf2 : (flipBit j o) j = 0 := by rw [flipBit_self]; simp [h]
      unfold ryTensorGate
      rw [hf2, flipBit_invol j o]
      simp only [if_neg h, if_true]
      ring
  have hsq : ∑ o, ((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2
      = ((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
          + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2) * ∑ o, x o ^ 2 := by
    calc ∑ o, ((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2
        = ((∑ o, ((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2)
            + ∑ o, ((ryTensorGate j t x (flipBit j o))
              - (ryTensorGate j t' x (flipBit j o))) ^ 2) / 2 := by
          have hT : ∑ o, ((ryTensorGate j t x (flipBit j o))
                - (ryTensorGate j t' x (flipBit j o))) ^ 2
              = ∑ o, ((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2 :=
            sum_flipBit_eq j (fun o =>
              ((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2)
          rw [hT]; ring
      _ = (∑ o, (((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2
            + ((ryTensorGate j t x (flipBit j o))
              - (ryTensorGate j t' x (flipBit j o))) ^ 2)) / 2 := by
          rw [Finset.sum_add_distrib]
      _ = (∑ o, (((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
              + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2)
            * (x o ^ 2 + x (flipBit j o) ^ 2))) / 2 := by
          rw [Finset.sum_congr rfl (fun o _ => hpair o)]
      _ = (((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
              + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2)
            * ((∑ o, x o ^ 2) + ∑ o, x (flipBit j o) ^ 2)) / 2 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
              + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2)
            * ((∑ o, x o ^ 2) + ∑ o, x o ^ 2)) / 2 := by
          rw [sum_flipBit_eq j (fun o => x o ^ 2)]
      _ = ((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
              + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2) * ∑ o, x o ^ 2 := by ring
  have hident : ((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
      + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2)
      = 4 * Real.sin ((t - t') / 4) ^ 2 := by
    rw [Real.cos_sub_cos, Real.sin_sub_sin,
      show (t / 2 + t' / 2) / 2 = (t + t') / 4 from by ring,
      show (t / 2 - t' / 2) / 2 = (t - t') / 4 from by ring]
    have hcs : (Real.cos ((t + t') / 4)) ^ 2 + (Real.sin ((t + t') / 4)) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq ((t + t') / 4)
    nlinarith [hcs]
  have hsle : (4 * Real.sin ((t - t') / 4) ^ 2) ≤ ((t - t') / 2) ^ 2 := by
    have habs : |Real.sin ((t - t') / 4)| ≤ |t - t'| / 4 := by
      have h0 := Real.abs_sin_le_abs (x := (t - t') / 4)
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h0
    have hsq : Real.sin ((t - t') / 4) ^ 2 = |Real.sin ((t - t') / 4)| ^ 2 :=
      (sq_abs (Real.sin ((t - t') / 4))).symm
    have hR : ((t - t') / 2) ^ 2 = (|t - t'| / 2) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    have hkey : (2 : ℝ) * |Real.sin ((t - t') / 4)| ≤ |t - t'| / 2 := by linarith
    have hmono : ((2 : ℝ) * |Real.sin ((t - t') / 4)|) ^ 2 ≤ (|t - t'| / 2) ^ 2 := by
      have hnn1 : (0 : ℝ) ≤ 2 * |Real.sin ((t - t') / 4)| :=
        mul_nonneg (by norm_num) (abs_nonneg _)
      have hnn2 : (0 : ℝ) ≤ |t - t'| / 2 := by positivity
      nlinarith [hkey, hnn1, hnn2]
    rw [hsq, hR]
    rw [show 4 * |Real.sin ((t - t') / 4)| ^ 2
        = (2 * |Real.sin ((t - t') / 4)|) ^ 2 from by ring]
    exact hmono
  calc nrm (ryTensorGate j t x - ryTensorGate j t' x)
      = Real.sqrt (∑ o, ((ryTensorGate j t x o) - (ryTensorGate j t' x o)) ^ 2) := rfl
    _ = Real.sqrt ((((Real.cos (t / 2) - Real.cos (t' / 2)) ^ 2
          + (Real.sin (t / 2) - Real.sin (t' / 2)) ^ 2)) * ∑ o, x o ^ 2) := by
          rw [hsq]
    _ ≤ Real.sqrt (((t - t') / 2) ^ 2 * ∑ o, x o ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [hident]
          exact mul_le_mul_of_nonneg_right hsle (by positivity)
    _ = Real.sqrt (((t - t') / 2) ^ 2) * Real.sqrt (∑ o, x o ^ 2) := by
          exact Real.sqrt_mul (by positivity) _
    _ ≤ |(t - t') / 2| * nrm x := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [Real.sqrt_sq_eq_abs]
    _ = (1 / 2) * |t - t'| * nrm x := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          unfold nrm
          ring

/-- The all-zero computational basis state. -/
def zeroState (n : ℕ) : (Fin n → Fin 2) → ℝ :=
  fun o => if o = 0 then 1 else 0

theorem zeroState_sq_sum (n : ℕ) : ∑ o, zeroState n o ^ 2 = 1 := by
  have h : ∀ o : Fin n → Fin 2, (zeroState n o) ^ 2
      = if o = 0 then (1 : ℝ) else 0 := by
    intro o
    unfold zeroState
    by_cases h : o = 0 <;> simp [h]
  rw [Finset.sum_congr rfl (fun o _ => h o)]
  simp

/-- **Concrete tensor RY circuit Lipschitz (closes the E″ honest
boundary)**: for any qubit assignment `ι : Fin p → Fin n` (which qubit
each of the `p` trainable angles rotates), the Born map of the RY
tensor circuit on the all-zero input is `p`-Lipschitz in the witness
form — fully concrete, no abstract gate hypotheses. -/
theorem ryTensor_born_lipschitz {p : ℕ} (n : ℕ) (ι : Fin p → Fin n) :
    ∀ ⦃θ θ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |θ j - θ' j| ≤ d) →
      ∑ o, |(circuitState p (fun k t => ryTensorGate (ι k) t)
            (zeroState n) θ o) ^ 2
          - (circuitState p (fun k t => ryTensorGate (ι k) t)
            (zeroState n) θ' o) ^ 2|
        ≤ ((p : ℕ) : ℝ) * d := by
  intro θ θ' d hd
  have h := bornCircuit_lipschitz (1 / 2) (by norm_num)
    (fun k t => ryTensorGate (ι k) t)
    (fun j t x => ryTensorGate_norm (ι j) t x)
    (fun j t x y => ryTensorGate_dist (ι j) t x y)
    (fun j t t' x => ryTensorGate_lipschitz (ι j) t t' x)
    (zeroState n) (zeroState_sq_sum n) hd
  calc ∑ o, |(circuitState p (fun k t => ryTensorGate (ι k) t)
        (zeroState n) θ o) ^ 2
          - (circuitState p (fun k t => ryTensorGate (ι k) t)
        (zeroState n) θ' o) ^ 2|
      ≤ (2 * (1 / 2 : ℝ) * ((p : ℕ) : ℝ)) * d := h
    _ = ((p : ℕ) : ℝ) * d := by ring

end TensorInstance

/-- **积 RY 概率层（-12 轮 G10 Lean 入口）**：
n 个独立 RY 比特的积分布——每比特 P[1] = sin²(θ_j/2)。
marginal-decoder / 捆绑构造（round 10/12）消费的核心对象的形式化起点。 -/
noncomputable def prodLayer (n : ℕ) (θ : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ j, if x j then Real.sin (θ j / 2) ^ 2 else Real.cos (θ j / 2) ^ 2

/-- **积层是概率向量**（E′ 节 prose 声明的 Lean 化）：∑_x prodLayer = 1。 -/
theorem prodLayer_is_prob (n : ℕ) (θ : Fin n → ℝ) :
    (∑ x : Fin n → Bool, prodLayer n θ x) = 1 := by
  classical
  have h := Fintype.prod_sum
    (fun (j : Fin n) (b : Bool) =>
      if b then Real.sin (θ j / 2) ^ 2 else Real.cos (θ j / 2) ^ 2)
  simp only [prodLayer]
  rw [← h]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  simp

/-- **积层边缘恒等式（-12 轮 G10 Lean 入口）**：
`∑_{x: x_j = 1} prodLayer = sin²(θ_j/2)`——捆绑/边际解码构造的解码步骤所
依赖的恒等式（round 10/12 prose 的 Lean 化；证明 = 交换和积（`Fintype.prod_sum`）
后逐坐标 cos²+sin² = 1 收缩）。 -/
theorem prodLayer_marginal (n : ℕ) (θ : Fin n → ℝ) (j : Fin n) :
    (∑ x : Fin n → Bool, (if x j then prodLayer n θ x else 0))
      = Real.sin (θ j / 2) ^ 2 := by
  classical
  set g : Fin n → Bool → ℝ := fun j' b =>
    if j' = j then (if b then Real.sin (θ j / 2) ^ 2 else 0)
    else (if b then Real.sin (θ j' / 2) ^ 2 else Real.cos (θ j' / 2) ^ 2)
    with hg
  have hcongr : ∀ x : Fin n → Bool,
      (if x j then prodLayer n θ x else 0) = ∏ i, g i (x i) := by
    intro x
    by_cases hx : x j
    · rw [if_pos hx]
      unfold prodLayer
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => if x i then Real.sin (θ i / 2) ^ 2
          else Real.cos (θ i / 2) ^ 2) (Finset.mem_univ j)]
      have hj : g j (x j) = Real.sin (θ j / 2) ^ 2 := by
        simp [hg, hx]
      have hne : ∀ i ∈ Finset.univ.erase j, g i (x i)
          = (if x i then Real.sin (θ i / 2) ^ 2
              else Real.cos (θ i / 2) ^ 2) := by
        intro i hi
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [hg, hij]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => g i (x i)) (Finset.mem_univ j)]
      rw [hj, if_pos hx, Finset.prod_congr rfl hne]
    · rw [if_neg hx]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun i => g i (x i)) (Finset.mem_univ j)]
      have hgj : g j (x j) = 0 := by
        simp [hg, hx]
      rw [hgj]
      exact (zero_mul _).symm
  rw [Finset.sum_congr rfl (fun x _ => hcongr x)]
  rw [← Fintype.prod_sum g]
  have hmain : (∏ i, ∑ b, g i b) = Real.sin (θ j / 2) ^ 2 := by
    refine (Finset.prod_eq_single j ?_
      (fun h => absurd (Finset.mem_univ j) h)).trans ?_
    · intro i _ hi
      rw [Fintype.sum_bool]
      simp [hg, hi]
    · rw [Fintype.sum_bool]
      simp [hg]
  rw [hmain]

end Qatlib.QuantumParameterGeneration
