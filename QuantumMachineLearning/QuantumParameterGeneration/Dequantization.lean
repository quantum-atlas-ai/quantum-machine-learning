module

public import QuantumMachineLearning.QuantumParameterGeneration.Born
public import QuantumMachineLearning.QuantumParameterGeneration.Sampling
/-! G11, first beachhead: deployment-side statements.

Two facts separating training-time quantum use from deployment:

* `jointReadout_born_determined`: the deployed readout factors through the
  Born vector — two circuits with the same Born probabilities produce the
  same deployed parameters for every mapper. Deployment therefore needs no
  quantum hardware once the Born data is available (the mapper evaluation
  `G β i (p φ (idx i))` is classical); what is NOT claimed here is any
  bound on the time or space cost of classically obtaining `p φ` by
  simulating the circuit.
* `configs_lower_of_success`: no deployment device whose output family is
  indexed by `ι` configurations achieves success probability `≥ 1/2` on a
  uniform random Boolean-cube target (ℓ₁ ε-covering, `2 ε < 1`) with fewer
  than `2 ^ (M-1)` configurations — an `Ω(M)`-bit description bound. The
  bound is model-free in the family `A` (`Sampling.success_prob_le`), so
  training-time quantum use does not reduce it: the advantage, if any, must
  live in how the configurations are found (training), not in the size of
  the deployable description. Time, space, sampling and repeated-inference
  cost comparisons remain open (G11 residual). -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section Deploy

variable {Φ B : Type*} {N M : ℕ}

/-- G11 bridge: the deployed readout depends on the circuit only through
its Born vector. Two parameter points with equal Born probabilities give
identical deployed parameters for every mapper `β`. -/
theorem jointReadout_born_determined
    (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin M → Fin (2 ^ N)) (G : B → Fin M → ℝ → ℝ)
    (φ φ' : Φ) (β : B) (h : ∀ j, p φ j = p φ' j) :
    jointReadout p idx G (φ, β) = jointReadout p idx G (φ', β) := by
  funext i
  simp only [jointReadout]
  rw [h (idx i)]

/-- Slight generalization: if two mappers agree on the read-out probability
values, the deployed parameters agree. -/
theorem jointReadout_mapper_congr
    (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin M → Fin (2 ^ N))
    (G G' : B → Fin M → ℝ → ℝ) (φ : Φ) (β : B)
    (h : ∀ i, G β i (p φ (idx i)) = G' β i (p φ (idx i))) :
    jointReadout p idx G (φ, β) = jointReadout p idx G' (φ, β) := by
  funext i
  simp only [jointReadout]
  exact h i

end Deploy

section Description

variable {M : ℕ}

/-- G11 description bound: any deployment device whose emitted family `A`
is indexed by `ι` configurations, achieving success probability at least
`1/2` on a uniform random Boolean-cube target (ℓ₁ ε-covering with
`2 ε < 1`), requires at least `2 ^ (M - 1)` configurations — an `Ω(M)`-bit
description. Model-free in `A`, hence indifferent to whether training used
quantum hardware. -/
theorem configs_lower_of_success {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty (Fin M)] (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1)
    (hsucc : (1 : ℝ) / 2 ≤ cubeProb {b | ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε}) :
    2 ^ (M - 1) ≤ Fintype.card ι := by
  have hM : 0 < M := by
    have hcard : 0 < Fintype.card (Fin M) := Fintype.card_pos_iff.mpr ‹_›
    simpa [Fintype.card_fin] using hcard
  have h1 := success_prob_le A hε
  -- hsucc : 1/2 ≤ card ι / 2^M  ⟹  2^M ≤ 2 * card ι
  have h2 : ((2 : ℝ) ^ M) / 2 ≤ (Fintype.card ι : ℝ) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have h3 : (1 : ℝ) / 2 ≤ (Fintype.card ι : ℝ) / ((2 : ℝ) ^ M) := hsucc.trans h1
    have h4 : ((Fintype.card ι : ℝ) / ((2 : ℝ) ^ M)) * ((2 : ℝ) ^ M) ≥ (1 / 2) * ((2 : ℝ) ^ M) := by
      exact mul_le_mul h3 le_rfl (by positivity) (by positivity)
    have h5 : ((Fintype.card ι : ℝ) / ((2 : ℝ) ^ M)) * ((2 : ℝ) ^ M) = (Fintype.card ι : ℝ) := by
      field_simp
    have h6 : (1 / 2) * ((2 : ℝ) ^ M) = ((2 : ℝ) ^ M) / 2 := by ring
    rw [h5, h6] at h4
    exact h4
  -- 2^(M-1) = 2^M / 2 and cast down
  have hsplit : ((2 : ℝ) ^ (M - 1)) = ((2 : ℝ) ^ M) / 2 := by
    obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    subst hk
    rw [Nat.add_sub_cancel, pow_add, pow_one]
    field_simp
  have h7 : ((2 : ℝ) ^ (M - 1)) ≤ (Fintype.card ι : ℝ) := by
    rw [hsplit]
    exact h2
  exact_mod_cast h7


section LawUniversal

/-- **方向 2 · 定理 2.3（律普适描述下界）**：目标族 `T`（索引于任意有限型
`S`，两两 2ε-ℓ₁-分离）在权 `ν` 下随机抽取时，任何以 `ι` 为配置索引、以
≥ 1/2 的 ν-质量 ε-命中目标的部署设备族 `A` 满足 `card ι ≥ 1/(2·νmax)`。
叙述不依赖律的具体形状——均匀律、Born 律或任意显式律皆同界。
与 `jointReadout_born_determined` 合并读出**举证责任**：部署侧描述下界
对任意显式律普适，任何源层优势主张必须证明「目标律无小 νmax 的显式
有限支撑描述（或经典难采样）」，而不能只靠换非均匀律逃避下界。 -/
theorem configs_lower_of_success_law {ι : Type*} [Fintype ι]
    {S : Type*} [Fintype S] {M : ℕ} (T : S → (Fin M → ℝ)) (ν : S → ℝ)
    {ε νmax : ℝ} (hν0 : 0 < νmax) (hνmax : ∀ a, ν a ≤ νmax)
    (hsep : ∀ a b : S, a ≠ b → 2 * ε < l1dist (T a) (T b))
    (A : ι → (Fin M → ℝ))
    (hsucc : (1 : ℝ) / 2 ≤ ∑ a ∈ Finset.univ.filter
      (fun a => ∃ i, l1dist (A i) (T a) ≤ ε), ν a) :
    1 / (2 * νmax) ≤ (Fintype.card ι : ℝ) := by
  classical
  have hmem : ∀ a : {a : S // a ∈ Finset.univ.filter
      (fun a => ∃ i, l1dist (A i) (T a) ≤ ε)},
      ∃ i : ι, l1dist (A i) (T a.1) ≤ ε := fun a => by
    have ha := a.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    exact ha
  choose f hf using hmem
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have hc1 : l1dist (T a.1) (A (f a)) ≤ ε := by
      rw [l1dist_symm]; exact hf a
    have hc2 : l1dist (A (f a)) (T b.1) ≤ ε := by
      have h0 : l1dist (A (f b)) (T b.1) ≤ ε := hf b
      rw [← hab] at h0
      exact h0
    have hchain : l1dist (T a.1) (T b.1)
        ≤ l1dist (T a.1) (A (f a)) + l1dist (A (f a)) (T b.1) :=
      l1dist_triangle _ _ _
    have h3 : l1dist (T a.1) (T b.1) ≤ 2 * ε := by
      have h5 := hchain.trans (add_le_add hc1 hc2)
      linarith
    have h4 : 2 * ε < l1dist (T a.1) (T b.1) :=
      hsep a.1 b.1 (fun h => hne (Subtype.ext h))
    linarith
  have hcardsub : (Finset.univ.filter
      (fun a => ∃ i, l1dist (A i) (T a) ≤ ε)).card ≤ Fintype.card ι := by
    show (Finset.univ.filter (fun a => ∃ i, l1dist (A i) (T a) ≤ ε)).card ≤
      (Finset.univ : Finset ι).card
    refine Finset.card_le_card_of_injective
      (f := fun (a : ↥(Finset.univ.filter
        (fun a => ∃ i, l1dist (A i) (T a) ≤ ε))) =>
        (⟨f a, Finset.mem_univ _⟩ : ↥((Finset.univ : Finset ι)))) ?_
    intro a b hab
    apply hinj
    exact congrArg Subtype.val hab
  have hmassle : ∑ a ∈ Finset.univ.filter
      (fun a => ∃ i, l1dist (A i) (T a) ≤ ε), ν a
      ≤ (Fintype.card ι : ℝ) * νmax := by
    have hstep1 : ∑ a ∈ Finset.univ.filter
        (fun a => ∃ i, l1dist (A i) (T a) ≤ ε), ν a
        ≤ ∑ a ∈ Finset.univ.filter
        (fun a => ∃ i, l1dist (A i) (T a) ≤ ε), νmax :=
      Finset.sum_le_sum (fun a _ => hνmax a)
    have hstep2 : ∑ a ∈ Finset.univ.filter
        (fun a => ∃ i, l1dist (A i) (T a) ≤ ε), νmax
        = ((Finset.univ.filter
          (fun a => ∃ i, l1dist (A i) (T a) ≤ ε)).card : ℝ) * νmax := by
      rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (le_trans hstep1 hstep2.le) ?_
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hν0)
    exact_mod_cast hcardsub
  have hfin := le_trans hsucc hmassle
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * νmax)]
  nlinarith [hfin]


/-- 均匀律退化：目标族取 boolCube、权取均匀 `1/2^M` 时，定理 2.3 给出
`card ι ≥ 2^(M-1)`——第三轮的 `configs_lower_of_success`（均匀版）是律
普适框架的特例（「定理 A 律普适」的落地验证）。 -/
theorem configs_lower_of_success_uniform {ι : Type*} [Fintype ι]
    [Nonempty (Fin M)] (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1)
    (hsucc : (1 : ℝ) / 2 ≤ ∑ b ∈ Finset.univ.filter
      (fun b : Fin M → Bool => ∃ i, l1dist (A i) (boolCube b) ≤ ε),
      (1 / ((2 : ℝ) ^ M))) :
    ((2 : ℝ) ^ (M - 1)) ≤ (Fintype.card ι : ℝ) := by
  have hM : 0 < M := by
    have hcard : 0 < Fintype.card (Fin M) := Fintype.card_pos_iff.mpr ‹_›
    simpa [Fintype.card_fin] using hcard
  have hsep : ∀ a b : Fin M → Bool, a ≠ b →
      2 * ε < l1dist (boolCube a) (boolCube b) := by
    intro a b hab
    have h1 : (1 : ℝ) ≤ l1dist (boolCube a) (boolCube b) :=
      l1dist_boolCube_ge_one hab
    linarith
  have hmain := configs_lower_of_success_law (ι := ι) boolCube
    (fun _ => 1 / ((2 : ℝ) ^ M)) (by positivity) (fun _ => le_refl _) hsep A hsucc
  obtain ⟨k, hk⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  subst hk
  rw [Nat.add_sub_cancel]
  have hEq : (1 : ℝ) / (2 * (1 / ((2 : ℝ) ^ (k + 1)))) = (2 : ℝ) ^ k := by
    field_simp
    ring
  rw [hEq] at hmain
  exact hmain

end LawUniversal

end Description

end Qatlib.QuantumParameterGeneration
