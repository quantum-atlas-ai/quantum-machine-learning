module

public import QuantumMachineLearning.QuantumParameterGeneration.Moments
public import Mathlib.Data.Real.Archimedean
/-! Round 3, Theorem C (G10 continuous coordinates): packing separation
for Lipschitz readouts.

The frontier review of the round-2 absorb noted that the description
bound counts *configurations*, not *continuous real trainable
coordinates*. This module proves the continuous counterpart under the
weakest standard regularity assumption (Lipschitz readout):

* `cornerVec` / `l1_dist_corners_ge`: distinct Boolean corners are at
  ℓ₁ distance at least one.
* `abs_triangle` / `l1_triangle`: the triangle inequality for the
  coordinatewise absolute value and for the ℓ₁ norm (self-contained,
  no norm-space infrastructure).
* `abs_sub_lt_one_of_floor_eq`: two reals in the same integer floor
  cell are at distance < 1 — the geometric core of the grid argument.
* `gridIdx`: the integer-grid cell index of a parameter (side `1/(2L)`).
* **`packing_separation`**: an `L`-Lipschitz readout
  `A : (Fin p → ℝ) → (Fin M → ℝ)` (from `(ℝ^p, ℓ∞)` to `(ℝ^M, ℓ₁)`,
  stated in witness form) that `1/4`-covers the Boolean cube with
  parameters in `[0,1]^p` must satisfy
  `2 ^ M ≤ (2 * ⌈2L⌉) ^ p` — hence `p = Ω(M)` for constant `L`.
* `packing_coord_lower`: the logarithmic form
  `M * log 2 / log (2 * ⌈2L⌉) ≤ p`.

The proof maps each corner's covering parameter to its grid cell;
separation (corners at ℓ₁ distance ≥ 1, covers with error ≤ 1/4, so
readout images at ℓ₁ distance ≥ 1/2, so parameters at ℓ∞ distance
≥ `1/(2L)`) makes the cell map injective, and the grid over `[0,1]^p`
has at most `(⌈2L⌉ + 1)^p ≤ (2⌈2L⌉)^p` cells.

Not claimed: any sufficiency direction (an explicit `p`-dimensional
family covering a structured target class), and any relation of `L` to
concrete ansätze; see the research draft's scope remark. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section Packing

variable (M p : ℕ)

/-- The indicator vector of a Boolean corner. -/
def cornerVec (b : Fin M → Bool) : Fin M → ℝ := fun i => if b i then 1 else 0

/-- Triangle inequality for the absolute value, self-contained. -/
theorem abs_triangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [le_abs_self (a - b), le_abs_self (b - c)]
  · have e1 : |b - a| = |a - b| := abs_sub_comm _ _
    have e2 : |c - b| = |b - c| := abs_sub_comm _ _
    linarith [le_abs_self (b - a), le_abs_self (c - b), e1, e2]

/-- Triangle inequality for the ℓ₁ norm on function space. -/
theorem l1_triangle (x y z : Fin M → ℝ) :
    ∑ i, |x i - z i| ≤ ∑ i, |x i - y i| + ∑ i, |y i - z i| := by
  calc ∑ i, |x i - z i| ≤ ∑ i, (|x i - y i| + |y i - z i|) :=
        Finset.sum_le_sum fun i _ => abs_triangle _ _ _
    _ = ∑ i, |x i - y i| + ∑ i, |y i - z i| := Finset.sum_add_distrib

/-- Distinct Boolean corners are at ℓ₁ distance at least one. -/
theorem l1_dist_corners_ge (b b' : Fin M → Bool) (h : b ≠ b') :
    (1 : ℝ) ≤ ∑ i, |cornerVec M b i - cornerVec M b' i| := by
  have hne : ∃ i, b i ≠ b' i := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact h (funext hcon)
  obtain ⟨i₀, hi₀⟩ := hne
  have hterm : |cornerVec M b i₀ - cornerVec M b' i₀| = 1 := by
    unfold cornerVec
    cases hb : b i₀ with
    | false =>
      cases hb' : b' i₀ with
      | false => rw [hb, hb'] at hi₀; exact absurd rfl hi₀
      | true => simp [hb, hb']
    | true =>
      cases hb' : b' i₀ with
      | false => simp [hb, hb']
      | true => rw [hb, hb'] at hi₀; exact absurd rfl hi₀
  calc (1 : ℝ) = |cornerVec M b i₀ - cornerVec M b' i₀| := hterm.symm
    _ ≤ ∑ i, |cornerVec M b i - cornerVec M b' i| :=
        @Finset.single_le_sum (Fin M) ℝ _ _
          (fun i => |cornerVec M b i - cornerVec M b' i|) Finset.univ _
          (fun i _ => abs_nonneg _) _ (Finset.mem_univ i₀)

/-- Two reals in the same integer floor cell are at distance < 1. -/
theorem abs_sub_lt_one_of_floor_eq {x y : ℝ} (h : Int.floor x = Int.floor y) :
    |x - y| < 1 := by
  have hfx : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hfy : (Int.floor y : ℝ) ≤ y := Int.floor_le y
  have hlx0 := (Int.floor_lt (a := x) (z := Int.floor x + 1)).mp (by omega)
  have hly0 := (Int.floor_lt (a := y) (z := Int.floor y + 1)).mp (by omega)
  push_cast at hlx0 hly0
  rw [← h] at hfy hly0
  rw [abs_lt]
  constructor <;> linarith

/-- The integer-grid cell index of a parameter; the grid has side
`1 / (2 * L)` over the parameter cube `[0, 1]^p`. -/
noncomputable def gridIdx (L : ℝ) (φ : Fin p → ℝ) (j : Fin p) : ℕ :=
  (Int.floor (2 * L * φ j)).toNat

variable {M p}

/-- **Continuous packing separation (Theorem C, G10).**

An `L`-Lipschitz readout (from `(ℝ^p, ℓ∞)` to `(ℝ^M, ℓ₁)`, stated in
witness form) that `1/4`-covers the Boolean cube with parameters in
`[0,1]^p` must satisfy `2 ^ M ≤ (2 * ⌈2L⌉) ^ p`. -/
theorem packing_separation {L : ℝ} (hL : (1 : ℝ) ≤ L)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ L * d)
    (hcover : ∀ b : Fin M → Bool, ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M b i| ≤ 1 / 4) :
    2 ^ M ≤ (2 * Nat.ceil (2 * L)) ^ p := by
  classical
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL
  have h2Lpos : (0 : ℝ) < 2 * L := by linarith
  have h2ceil : (2 : ℕ) ≤ Nat.ceil (2 * L) := by
    have h3 := Nat.le_ceil ((2 : ℝ) * L)
    have h4 : ((2 : ℝ)) ≤ 2 * L := by linarith
    exact (Nat.cast_le (α := ℝ)).mp (le_trans h4 h3)
  choose F hFmem hFcov using hcover
  have hFbounds : ∀ b j, 0 ≤ F b j ∧ F b j ≤ 1 := fun b j =>
    Set.mem_Icc.mp (hFmem b j)
  have hge0 : ∀ b j, (0 : ℝ) ≤ 2 * L * F b j := fun b j =>
    mul_nonneg (by linarith) (hFbounds b j).1
  rcases Nat.eq_zero_or_pos M with hM0 | hM1
  · subst hM0
    simp only [Nat.pow_zero]
    exact Nat.one_le_pow p (2 * Nat.ceil (2 * L)) (by omega)
  rcases Nat.eq_zero_or_pos p with hp0 | hp1
  · -- `p = 0` is contradictory for `M ≥ 1`: all parameters coincide, so
    -- two distinct corners would both be within `1/4` of one image.
    exfalso
    have i0 : Fin M := ⟨0, hM1⟩
    have hb0ne : (fun _ => false : Fin M → Bool) ≠ (fun i : Fin M => i = i0) := by
      intro hcon
      exact absurd (congrFun hcon i0) (by simp)
    have hfeq : F (fun _ => false) = F (fun i : Fin M => i = i0) := by
      funext j
      have hjlt : (j : ℕ) < 0 := by rw [← hp0]; exact j.2
      exact absurd hjlt (Nat.not_lt_zero _)
    have hd1 : ∑ i, |A (F (fun _ => false)) i - cornerVec M (fun _ => false) i|
        ≤ 1 / 4 := hFcov _
    have hd2 : ∑ i, |A (F (fun i : Fin M => i = i0)) i
        - cornerVec M (fun i : Fin M => i = i0) i| ≤ 1 / 4 := hFcov _
    have hsep := l1_dist_corners_ge M (fun _ => false) (fun i : Fin M => i = i0) hb0ne
    have htri1 : ∑ i, |cornerVec M (fun _ => false) i
          - cornerVec M (fun i : Fin M => i = i0) i|
        ≤ ∑ i, |cornerVec M (fun _ => false) i - A (F (fun _ => false)) i|
          + ∑ i, |A (F (fun _ => false)) i - cornerVec M (fun i : Fin M => i = i0) i| :=
      l1_triangle M _ _ _
    have hcomm1 : ∑ i, |cornerVec M (fun _ => false) i - A (F (fun _ => false)) i|
        = ∑ i, |A (F (fun _ => false)) i - cornerVec M (fun _ => false) i| :=
      Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
    rw [hcomm1] at htri1
    have htri2 : ∑ i, |A (F (fun _ => false)) i
          - cornerVec M (fun i : Fin M => i = i0) i|
        ≤ ∑ i, |A (F (fun _ => false)) i - A (F (fun i : Fin M => i = i0)) i|
          + ∑ i, |A (F (fun i : Fin M => i = i0)) i
            - cornerVec M (fun i : Fin M => i = i0) i| :=
      l1_triangle M _ _ _
    have hzero : ∑ i, |A (F (fun _ => false)) i - A (F (fun i : Fin M => i = i0)) i|
        = 0 := by
      rw [hfeq]
      simp
    rw [hzero, zero_add] at htri2
    linarith
  · -- Main case: the grid-cell injection.
    letI : Nonempty (Fin p) := ⟨0, hp1⟩
    have hcellrange : ∀ (b : Fin M → Bool) (j : Fin p),
        gridIdx p L (F b) j < Nat.ceil (2 * L) + 1 := by
      intro b j
      have hfloornonneg : (0 : ℤ) ≤ Int.floor (2 * L * F b j) :=
        Int.floor_nonneg.mpr (hge0 b j)
      have hupper : 2 * L * F b j < ((Nat.ceil (2 * L) + 1 : ℕ) : ℝ) := by
        have h1 : ((2 : ℝ) * L) ≤ ((Nat.ceil (2 * L) : ℕ) : ℝ) := Nat.le_ceil (2 * L)
        have h2 : ((Nat.ceil (2 * L) : ℕ) : ℝ)
            < ((Nat.ceil (2 * L) + 1 : ℕ) : ℝ) :=
          Nat.cast_lt.mpr (Nat.lt_succ_self _)
        have h3 : 2 * L * F b j ≤ 2 * L :=
          calc 2 * L * F b j ≤ 2 * L * 1 :=
                mul_le_mul_of_nonneg_left (hFbounds b j).2 (by linarith)
            _ = 2 * L := mul_one _
        linarith
      have hfloorlt : Int.floor (2 * L * F b j) < ((Nat.ceil (2 * L) + 1 : ℕ) : ℤ) :=
        (Int.floor_lt (a := 2 * L * F b j)).mpr (by exact_mod_cast hupper)
      exact (Int.toNat_lt (n := Nat.ceil (2 * L) + 1) hfloornonneg).mpr hfloorlt
    have hinj : Function.Injective
        (fun b : Fin M → Bool => fun j : Fin p =>
          (⟨gridIdx p L (F b) j, hcellrange b j⟩ :
            Fin (Nat.ceil (2 * L) + 1))) := by
      intro b b' hbb'
      by_contra hne
      -- separation of the readout images
      have hd1 : ∑ i, |A (F b) i - cornerVec M b i| ≤ 1 / 4 := hFcov b
      have hd2 : ∑ i, |A (F b') i - cornerVec M b' i| ≤ 1 / 4 := hFcov b'
      have hsep := l1_dist_corners_ge M b b' hne
      have htri1 : ∑ i, |cornerVec M b i - cornerVec M b' i|
          ≤ ∑ i, |cornerVec M b i - A (F b) i|
            + ∑ i, |A (F b) i - cornerVec M b' i| :=
        l1_triangle M _ _ _
      have hcomm1 : ∑ i, |cornerVec M b i - A (F b) i|
          = ∑ i, |A (F b) i - cornerVec M b i| :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      rw [hcomm1] at htri1
      have htri2 : ∑ i, |A (F b) i - cornerVec M b' i|
          ≤ ∑ i, |A (F b) i - A (F b') i| + ∑ i, |A (F b') i - cornerVec M b' i| :=
        l1_triangle M _ _ _
      have himgsep : (1 : ℝ) / 2 ≤ ∑ i, |A (F b) i - A (F b') i| := by
        linarith
      -- cell equality forces the pointwise distance below 1/(2L)
      have hcell : ∀ j, (Int.floor (2 * L * F b j)).toNat
          = (Int.floor (2 * L * F b' j)).toNat := by
        intro j
        have hval := congrFun hbb' j
        simp only [Fin.mk.injEq] at hval
        exact hval
      have hcellf : ∀ j, Int.floor (2 * L * F b j) = Int.floor (2 * L * F b' j) := by
        intro j
        have e1 : (0 : ℤ) ≤ Int.floor (2 * L * F b j) :=
          Int.floor_nonneg.mpr (hge0 b j)
        have e2 : (0 : ℤ) ≤ Int.floor (2 * L * F b' j) :=
          Int.floor_nonneg.mpr (hge0 b' j)
        calc Int.floor (2 * L * F b j) = ((Int.floor (2 * L * F b j)).toNat : ℤ) :=
              (Int.toNat_of_nonneg e1).symm
          _ = ((Int.floor (2 * L * F b' j)).toNat : ℤ) := by exact_mod_cast hcell j
          _ = Int.floor (2 * L * F b' j) := Int.toNat_of_nonneg e2
      have hpoint : ∀ j, |F b j - F b' j| < 1 / (2 * L) := by
        intro j
        have hcellj := abs_sub_lt_one_of_floor_eq (hcellf j)
        have hexp : |2 * L * F b j - 2 * L * F b' j|
            = |2 * L| * |F b j - F b' j| := by
          rw [← abs_mul]
          congr 1
          ring
        rw [hexp, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * L)] at hcellj
        have hmul : |F b j - F b' j| * (2 * L) < 1 := by
          rw [mul_comm]
          exact hcellj
        exact (lt_div_iff₀ h2Lpos).mpr hmul
      have hsuplt : (Finset.univ.sup' Finset.univ_nonempty)
          (fun j => |F b j - F b' j|) < 1 / (2 * L) :=
        Finset.sup'_lt_iff Finset.univ_nonempty |>.mpr fun j _ => hpoint j
      have hlipapplied : ∑ i, |A (F b) i - A (F b') i|
          ≤ L * (Finset.univ.sup' Finset.univ_nonempty)
            (fun j => |F b j - F b' j|) :=
        hlip (fun j => Finset.le_sup' (fun x => |F b x - F b' x|) (Finset.mem_univ j))
      have hhalf : L * (1 / (2 * L)) = 1 / 2 := by
        field_simp
      have hlt2 : L * (Finset.univ.sup' Finset.univ_nonempty)
          (fun j => |F b j - F b' j|) < 1 / 2 := by
        rw [← hhalf]
        exact mul_lt_mul_of_pos_left hsuplt hLpos
      linarith
    -- cardinality accounting
    have hcard1 : Fintype.card (Fin M → Bool) = 2 ^ M := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have hcard2 : Fintype.card (Fin p → Fin (Nat.ceil (2 * L) + 1))
        = (Nat.ceil (2 * L) + 1) ^ p := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hle : 2 ^ M ≤ (Nat.ceil (2 * L) + 1) ^ p := by
      calc 2 ^ M = Fintype.card (Fin M → Bool) := hcard1.symm
        _ ≤ Fintype.card (Fin p → Fin (Nat.ceil (2 * L) + 1)) :=
              Fintype.card_le_of_injective _ hinj
        _ = (Nat.ceil (2 * L) + 1) ^ p := hcard2
    have hKle : Nat.ceil (2 * L) + 1 ≤ 2 * Nat.ceil (2 * L) := by omega
    exact le_trans hle (Nat.pow_le_pow_left hKle p)

/-- Logarithmic form of `packing_separation`: the number of Lipschitz
trainable coordinates satisfies `M * log 2 / log (2 * ⌈2L⌉) ≤ p`. -/
theorem packing_coord_lower {L : ℝ} (hL : (1 : ℝ) ≤ L) (_hp : 0 < p)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ L * d)
    (hcover : ∀ b : Fin M → Bool, ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M b i| ≤ 1 / 4) :
    ((M : ℝ) * Real.log 2) / Real.log ((2 * Nat.ceil (2 * L) : ℕ)) ≤ (p : ℝ) := by
  have hmain := packing_separation hL hlip hcover
  have hlogK : 0 < Real.log ((2 * Nat.ceil (2 * L) : ℕ)) := by
    apply Real.log_pos
    have hcast : (1 : ℝ) < ((2 * Nat.ceil (2 * L) : ℕ) : ℝ) := by
      have hbig : (1 : ℕ) < 2 * Nat.ceil (2 * L) := by
        have h2ceil : (2 : ℕ) ≤ Nat.ceil (2 * L) := by
          have h3 := Nat.le_ceil ((2 : ℝ) * L)
          have h4 : ((2 : ℝ)) ≤ 2 * L := by linarith
          exact (Nat.cast_le (α := ℝ)).mp (le_trans h4 h3)
        omega
      exact_mod_cast hbig
    linarith
  have hlogmono : Real.log (((2 : ℕ) ^ M : ℝ))
      ≤ Real.log (((2 * Nat.ceil (2 * L) : ℕ) : ℝ) ^ p) := by
    apply Real.log_le_log (by positivity : (0 : ℝ) < ((2 : ℕ) ^ M))
    exact_mod_cast hmain
  rw [Real.log_pow, Real.log_pow] at hlogmono
  rw [div_le_iff₀ hlogK]
  push_cast at hlogmono ⊢
  linarith [hlogmono]


/-- 前 Lift-Left 象限截断：`Fin r → Bool` 嵌入 `Fin M → Bool`（r ≤ M），
其余坐标置 false。 -/
def padSign {r : ℕ} (_hr : r ≤ M) (b : Fin r → Bool) : Fin M → Bool :=
  fun i => if h : (i : ℕ) < r then b ⟨(i : ℕ), h⟩ else false

/-- **方向 3 · 一般分离-覆盖引理**：任意有限目标族 `T`（索引于 `S`，
两两 2ε-ℓ₁-分离）被 `L`-Lipschitz 读出 `A : (ℝ^p, ℓ∞) → (ℝ^M, ℓ₁)` 以
精度 ε 覆盖（参数在 `[0,1]^p`）时，目标族大小受参数维控制：
`card S ≤ (2⌈L/(2ε)⌉)^p`。证明：边长 `1/⌈L/(2ε)⌉` 的整数网格把
`[0,1]^p` 量化；同格参数对的 ℓ∞-距离 `< 2ε/L`，其 ℓ₁-像距离 `< 2ε`，
与 2ε-分离矛盾——故目标→格点的提升单射，`card S ≤ (格数)^p`。
`packing_separation`（boolCube/1/4 特化）是本引理的特例。 -/
theorem separation_covering {L ρ σ : ℝ} (hL : (1 : ℝ) ≤ L) (_hρ : 0 < ρ)
    (hσρ : 2 * ρ < σ)
    {S : Type*} [Fintype S] (T : S → (Fin M → ℝ))
    (hsep : ∀ a b : S, a ≠ b → σ ≤ l1dist (T a) (T b))
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ L * d)
    (hcover : ∀ a : S, ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - T a i| ≤ ρ) :
    Fintype.card S ≤ (2 * Nat.ceil (L / (σ - 2 * ρ))) ^ p := by
  classical
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL
  have hδ : (0 : ℝ) < σ - 2 * ρ := by linarith
  have hg1 : (1 : ℕ) ≤ Nat.ceil (L / (σ - 2 * ρ)) :=
    Nat.one_le_ceil_iff.mpr (by positivity)
  have hgc : L / (σ - 2 * ρ) ≤ ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) :=
    Nat.le_ceil _
  have hgpos : (0 : ℝ) < ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) := by positivity
  choose F hFmem hFcov using hcover
  have hFbounds : ∀ a j, 0 ≤ F a j ∧ F a j ≤ 1 := fun a j =>
    Set.mem_Icc.mp (hFmem a j)
  rcases Nat.eq_zero_or_pos p with hp0 | hp1
  · -- p = 0：参数空间单点，分离性迫使 card S ≤ 1 = (2g)^0
    subst hp0
    have hsub : Subsingleton S := by
      constructor
      intro a b
      by_contra hne
      have hf : F a = F b := by funext j; exact j.elim0
      have hd1 : ∑ i, |A (F a) i - T a i| ≤ ρ := hFcov a
      have hd2 : ∑ i, |A (F b) i - T b i| ≤ ρ := hFcov b
      have hWeq : A (F a) = A (F b) := by rw [hf]
      have hc1 : l1dist (T a) (A (F b)) ≤ ρ := by
        have hthis : ∑ i, |A (F a) i - T a i| ≤ ρ := hd1
        rw [hWeq] at hthis
        have hc1' : l1dist (A (F b)) (T a) ≤ ρ := hthis
        rw [l1dist_symm] at hc1'
        exact hc1'
      have hc2 : l1dist (A (F b)) (T b) ≤ ρ := hd2
      have htri := l1dist_triangle (T a) (A (F b)) (T b)
      have hsepab := hsep a b hne
      linarith
    have hcard1 : Fintype.card S ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hsub
    rw [Nat.pow_zero]
    simpa using hcard1
  · -- 主情形：网格胞单射
    letI : Nonempty (Fin p) := ⟨0, hp1⟩
    have hcellrange : ∀ (a : S) (j : Fin p),
        (Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j)).toNat
          < Nat.ceil (L / (σ - 2 * ρ)) + 1 := by
      intro a j
      have hn : (0 : ℤ) ≤ Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j) :=
        Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hFbounds a j).1)
      have hup : ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j
          < (((Nat.ceil (L / (σ - 2 * ρ)) + 1 : ℕ) : ℝ)) := by
        have h1 : ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j
            ≤ ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hFbounds a j).2 (by positivity)
        have h2 : ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * 1
            = ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) := mul_one _
        have h3 : ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ)
            < (((Nat.ceil (L / (σ - 2 * ρ)) + 1 : ℕ) : ℝ)) :=
          Nat.cast_lt.mpr (Nat.lt_succ_self _)
        rw [h2] at h1
        linarith
      have hflt : Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j)
          < (((Nat.ceil (L / (σ - 2 * ρ)) + 1 : ℕ) : ℤ)) :=
        (Int.floor_lt).mpr (by exact_mod_cast hup)
      exact (Int.toNat_lt (n := Nat.ceil (L / (σ - 2 * ρ)) + 1) hn).mpr hflt
    have hinj : Function.Injective
        (fun a : S => fun j : Fin p =>
          (⟨(Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j)).toNat,
            hcellrange a j⟩ :
            Fin (Nat.ceil (L / (σ - 2 * ρ)) + 1))) := by
      intro a b hab
      by_contra hne
      have hd1 : ∑ i, |A (F a) i - T a i| ≤ ρ := hFcov a
      have hd2 : ∑ i, |A (F b) i - T b i| ≤ ρ := hFcov b
      have hsepab := hsep a b hne
      have himg : σ - 2 * ρ ≤ l1dist (A (F a)) (A (F b)) := by
        have hc1 : l1dist (T a) (A (F a)) ≤ ρ := by
          rw [l1dist_symm]
          exact hd1
        have hc2 : l1dist (A (F b)) (T b) ≤ ρ := hd2
        have htri1 := l1dist_triangle (T a) (A (F a)) (T b)
        have htri2 := l1dist_triangle (A (F a)) (A (F b)) (T b)
        linarith
      have hcellf : ∀ j, Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j)
          = Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F b j) := by
        intro j
        have hval := congrFun hab j
        simp only [Fin.mk.injEq] at hval
        have hn1 : (0 : ℤ) ≤ Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j) :=
          Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hFbounds a j).1)
        have hn2 : (0 : ℤ) ≤ Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F b j) :=
          Int.floor_nonneg.mpr (mul_nonneg (by positivity) (hFbounds b j).1)
        calc Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j)
            = ((Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j)).toNat : ℤ) :=
              (Int.toNat_of_nonneg hn1).symm
          _ = ((Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F b j)).toNat : ℤ) := by
              exact_mod_cast hval
          _ = Int.floor (((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F b j) :=
              Int.toNat_of_nonneg hn2
      have hpoint : ∀ j, |F a j - F b j| < 1 / ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) := by
        intro j
        have hcj := abs_sub_lt_one_of_floor_eq (hcellf j)
        have hexp : |((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F a j
            - ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * F b j|
            = |((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ)| * |F a j - F b j| := by
          rw [← abs_mul]
          congr 1
          ring
        rw [hexp, abs_of_nonneg (by positivity :
          (0 : ℝ) ≤ ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ))] at hcj
        have hmul : |F a j - F b j| * ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) < 1 := by
          rw [mul_comm]
          exact hcj
        exact (lt_div_iff₀ hgpos).mpr hmul
      have hsup : (Finset.univ.sup' Finset.univ_nonempty)
          (fun j => |F a j - F b j|)
          < 1 / ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) :=
        Finset.sup'_lt_iff Finset.univ_nonempty |>.mpr (fun j _ => hpoint j)
      have hlipapplied : ∑ i, |A (F a) i - A (F b) i|
          ≤ L * (Finset.univ.sup' Finset.univ_nonempty)
            (fun j => |F a j - F b j|) :=
        hlip (fun j => Finset.le_sup' (fun x => |F a x - F b x|) (Finset.mem_univ j))
      have hgle : 1 / ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) ≤ (σ - 2 * ρ) / L := by
        have hle2 : L ≤ ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ) * (σ - 2 * ρ) := by
          have hdiv := hgc
          rw [div_le_iff₀ hδ] at hdiv
          exact hdiv
        rw [div_le_div_iff₀ hgpos hLpos]
        linarith [hle2]
      have hltimg : ∑ i, |A (F a) i - A (F b) i| < σ - 2 * ρ := by
        have h3 : L * ((σ - 2 * ρ) / L) = σ - 2 * ρ := by field_simp
        calc ∑ i, |A (F a) i - A (F b) i|
            ≤ L * (Finset.univ.sup' Finset.univ_nonempty)
              (fun j => |F a j - F b j|) := hlipapplied
          _ < L * (1 / ((Nat.ceil (L / (σ - 2 * ρ)) : ℕ) : ℝ)) :=
              mul_lt_mul_of_pos_left hsup hLpos
          _ ≤ L * ((σ - 2 * ρ) / L) := mul_le_mul_of_nonneg_left hgle hLpos.le
          _ = σ - 2 * ρ := h3
      have hdef : l1dist (A (F a)) (A (F b)) = ∑ i, |A (F a) i - A (F b) i| := rfl
      rw [hdef] at himg
      linarith
    have hcard2 : Fintype.card (Fin p → Fin (Nat.ceil (L / (σ - 2 * ρ)) + 1))
        = (Nat.ceil (L / (σ - 2 * ρ)) + 1) ^ p := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc Fintype.card S ≤ Fintype.card (Fin p → Fin (Nat.ceil (L / (σ - 2 * ρ)) + 1)) :=
          Fintype.card_le_of_injective _ hinj
      _ = (Nat.ceil (L / (σ - 2 * ρ)) + 1) ^ p := hcard2
      _ ≤ (2 * Nat.ceil (L / (σ - 2 * ρ))) ^ p :=
          Nat.pow_le_pow_left (by omega) p

/-- **方向 3 · 推论（sign-族参数下界）**：前 r 个坐标的符号向量族
（`padSign` 嵌入后 2^r 个目标、两两 ℓ₁ ≥ 1）被 `L`-Lipschitz 读出以
半径 ρ（2ρ < 1）覆盖时，可训练参数维满足
`r · log 2 / log(2⌈L/(1−2ρ)⌉) ≤ p`——参数量必须随目标族规模
（sign-秩自由度 r）线性增长：`p = Ω(r / log(L/ρ))`。 -/
theorem sign_family_coord_lower {L ρ : ℝ} (hL : (1 : ℝ) ≤ L) (hρ : 0 < ρ)
    (hσρ : 2 * ρ < 1) {r : ℕ} (hr : r ≤ M) (_hp : 0 < p)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ L * d)
    (hcover : ∀ b : Fin r → Bool, ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M (padSign hr b) i| ≤ ρ) :
    ((r : ℝ) * Real.log 2) / Real.log ((2 * Nat.ceil (L / (1 - 2 * ρ)) : ℕ))
      ≤ (p : ℝ) := by
  have hpadinj : Function.Injective (padSign hr) := by
    intro b b' hbb'
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, b k ≠ b' k := by
      by_contra hcon
      push_neg at hcon
      exact hne (funext hcon)
    have hmkm : (k : ℕ) < M := Nat.lt_of_lt_of_le k.isLt hr
    have h1 : padSign hr b ⟨(k : ℕ), hmkm⟩ = b ⟨(k : ℕ), k.isLt⟩ :=
      dif_pos k.isLt
    have h2 : padSign hr b' ⟨(k : ℕ), hmkm⟩ = b' ⟨(k : ℕ), k.isLt⟩ :=
      dif_pos k.isLt
    rw [hbb'] at h1
    rw [h2] at h1
    exact hk h1.symm
  have hsep : ∀ a b : Fin r → Bool, a ≠ b →
      (1 : ℝ) ≤ l1dist (cornerVec M (padSign hr a)) (cornerVec M (padSign hr b)) := by
    intro a b hab
    exact l1_dist_corners_ge M _ _ (fun h => hab (hpadinj h))
  have hmain := separation_covering hL hρ hσρ
    (fun b : Fin r → Bool => cornerVec M (padSign hr b)) hsep (A := A) hlip hcover
  have hcard : Fintype.card (Fin r → Bool) = 2 ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [hcard] at hmain
  have hlogK : 0 < Real.log ((2 * Nat.ceil (L / (1 - 2 * ρ)) : ℕ)) := by
    apply Real.log_pos
    have hbig : (1 : ℕ) < 2 * Nat.ceil (L / (1 - 2 * ρ)) := by
      have hg1 : (1 : ℕ) ≤ Nat.ceil (L / (1 - 2 * ρ)) :=
        Nat.one_le_ceil_iff.mpr (by positivity)
      omega
    exact_mod_cast hbig
  have hlogmono : Real.log (((2 : ℕ) ^ r : ℝ))
      ≤ Real.log (((2 * Nat.ceil (L / (1 - 2 * ρ)) : ℕ) : ℝ) ^ p) := by
    apply Real.log_le_log (by positivity : (0 : ℝ) < ((2 : ℕ) ^ r))
    exact_mod_cast hmain
  rw [Real.log_pow, Real.log_pow] at hlogmono
  rw [div_le_iff₀ hlogK]
  push_cast at hlogmono ⊢
  linarith [hlogmono]

/-- **随机化分离-覆盖（δ-平均形式，-06 轮 G10）**：
对两两 ℓ₁ 分离（≥ σ）的目标族 T 与有限随机源 R 上的 L-Lipschitz 读出族
`A r`（每个 r 一个），若每个目标 a 以边际概率 ≥ δ 被
半径 ρ 覆盖（`#{r | P r a} ≥ δ·|R|`，P 经 `hP` 联系几何覆盖），则
`δ·|S| ≤ (2⌈L/(σ−2ρ)⌉)^p`。
证明：覆盖计数的双计数给出某个 r₀ 至少 δ-分数的目标；对该 r₀ 被覆盖的
（仍然两两分离的）子族应用 `separation_covering`。
**δ 以加性进入分子**（log 尺度：p ≥ (log|S| + log δ)/log(2⌈…⌉)），
使确定性下界（δ=1）与随机化下界（任意 δ ∈ (0,1]）在同一口径下成立——
G10 闭环装配的 δ 一致性件。 -/
theorem separation_covering_randomized {L ρ σ δ : ℝ} (hL : (1 : ℝ) ≤ L)
    (hρ : 0 < ρ) (hσρ : 2 * ρ < σ) (_hδ : 0 ≤ δ)
    {S : Type*} [Fintype S] (T : S → (Fin M → ℝ))
    (hsep : ∀ a b : S, a ≠ b → σ ≤ l1dist (T a) (T b))
    {R : Type*} [Fintype R] [Nonempty R]
    (A : R → (Fin p → ℝ) → (Fin M → ℝ))
    (hlip : ∀ (r : R) ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A r φ i - A r φ' i| ≤ L * d)
    (P : R → S → Prop) [_decidableSample : ∀ a : S, DecidablePred (fun r => P r a)]
    [∀ r : R, DecidablePred (fun s => P r s)]
    (hP : ∀ (r : R) (a : S), P r a → ∃ φ : Fin p → ℝ,
      (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, |A r φ i - T a i| ≤ ρ)
    (hcov : ∀ a : S, δ * (Fintype.card R : ℝ)
      ≤ ((Finset.univ.filter (fun r => P r a)).card : ℝ)) :
    δ * (Fintype.card S : ℝ)
      ≤ ((2 * Nat.ceil (L / (σ - 2 * ρ))) ^ p : ℕ) := by
  classical
  set cov : S → Finset R := fun a => Finset.univ.filter (fun r => P r a)
    with hcovdef
  set covr : R → Finset S := fun r => Finset.univ.filter (fun s => P r s)
    with hcovrdef

  -- 双计数：∑_a card(cov a) = ∑_r card(covr r)
  have hcard1 : ∀ (s : Finset R), s.card
      = ∑ r ∈ (Finset.univ : Finset R), (if r ∈ s then (1 : ℕ) else 0) := by
    intro s
    have hfe : (Finset.univ.filter (fun r => r ∈ s) : Finset R) = s := by
      ext r; simp [Finset.mem_filter]
    calc s.card
        = ((Finset.univ.filter (fun r => r ∈ s) : Finset R)).card := by rw [hfe]
      _ = ∑ r ∈ (Finset.univ.filter (fun r => r ∈ s)), (1 : ℕ) :=
          Finset.card_eq_sum_ones _
      _ = ∑ r ∈ (Finset.univ : Finset R), (if r ∈ s then (1 : ℕ) else 0) :=
          Finset.sum_filter (fun r => r ∈ s) (fun _ => (1 : ℕ))
  have hcard2 : ∀ (t : Finset S), t.card
      = ∑ s ∈ (Finset.univ : Finset S), (if s ∈ t then (1 : ℕ) else 0) := by
    intro t
    have hfe : (Finset.univ.filter (fun s => s ∈ t) : Finset S) = t := by
      ext s; simp [Finset.mem_filter]
    calc t.card
        = ((Finset.univ.filter (fun s => s ∈ t) : Finset S)).card := by rw [hfe]
      _ = ∑ s ∈ (Finset.univ.filter (fun s => s ∈ t)), (1 : ℕ) :=
          Finset.card_eq_sum_ones _
      _ = ∑ s ∈ (Finset.univ : Finset S), (if s ∈ t then (1 : ℕ) else 0) :=
          Finset.sum_filter (fun s => s ∈ t) (fun _ => (1 : ℕ))
  have hDC : ∑ a : S, (cov a).card = ∑ r : R, (covr r).card := by
    rw [Finset.sum_congr rfl (fun a _ => hcard1 (cov a)),
      Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [hcard2 (covr r)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [hcovdef, hcovrdef, Finset.mem_filter, Finset.mem_univ, true_and]
  -- 下界：∑_a card(cov a) ≥ δ·|S|·|R|
  have hGE : δ * (Fintype.card S : ℝ) * (Fintype.card R : ℝ)
      ≤ ∑ a : S, ((cov a).card : ℝ) := by
    have h1 : ∑ a : S, ((cov a).card : ℝ)
        = ∑ a ∈ (Finset.univ : Finset S), ((cov a).card : ℝ) := rfl
    have h2 : ∀ a ∈ (Finset.univ : Finset S),
        δ * (Fintype.card R : ℝ) ≤ ((cov a).card : ℝ) := fun a _ => hcov a
    have h3 : ∑ a ∈ (Finset.univ : Finset S), (δ * (Fintype.card R : ℝ))
        = (Fintype.card S : ℝ) * (δ * (Fintype.card R : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    calc δ * (Fintype.card S : ℝ) * (Fintype.card R : ℝ)
        = (Fintype.card S : ℝ) * (δ * (Fintype.card R : ℝ)) := by ring
      _ = ∑ a ∈ (Finset.univ : Finset S), (δ * (Fintype.card R : ℝ)) := by
          rw [h3]
      _ ≤ ∑ a ∈ (Finset.univ : Finset S), ((cov a).card : ℝ) :=
          Finset.sum_le_sum h2
      _ = ∑ a : S, ((cov a).card : ℝ) := h1
  -- 鸽笼：∃ r₀, δ·|S| ≤ card(covr r₀)
  have hpg : ∃ r₀ : R, δ * (Fintype.card S : ℝ) ≤ ((covr r₀).card : ℝ) := by
    by_contra hno
    push_neg at hno
    have hsum : (∑ r : R, ((covr r).card : ℝ))
        < (Fintype.card R : ℝ) * (δ * (Fintype.card S : ℝ)) := by
      have hlt : ∀ r : R, ((covr r).card : ℝ)
          < δ * (Fintype.card S : ℝ) := hno
      have hη : (0 : ℝ) < ∑ r : R, (δ * (Fintype.card S : ℝ)
          - ((covr r).card : ℝ)) := by
        apply Finset.sum_pos'
        · intro r _; exact sub_nonneg.mpr (le_of_lt (hlt r))
        · exact ⟨Classical.arbitrary R, Finset.mem_univ _, sub_pos.mpr (hlt _)⟩
      have hid : ∑ r : R, ((covr r).card : ℝ)
          = (Fintype.card R : ℝ) * (δ * (Fintype.card S : ℝ))
            - ∑ r : R, (δ * (Fintype.card S : ℝ) - ((covr r).card : ℝ)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.card_univ]
        ring
      rw [hid]
      linarith
    have hDCc : (∑ a : S, ((cov a).card : ℝ))
        = (∑ r : R, ((covr r).card : ℝ)) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) hDC
      rwa [Nat.cast_sum, Nat.cast_sum] at h
    linarith [hGE, hDCc, hsum]
  -- 应用 separation_covering 于被 r₀ 覆盖的子类型
  obtain ⟨r₀, hr₀⟩ := hpg
  have hmain := separation_covering (S := {a : S // a ∈ covr r₀}) hL hρ hσρ
    (fun a => T a.1)
    (fun a b hab => hsep a.1 b.1 (fun hval => hab (Subtype.ext hval)))
    (A := A r₀) (hlip r₀)
    (fun a => hP r₀ a.1 ((Finset.mem_filter.mp a.2).2))
  rw [Fintype.card_coe] at hmain
  have h1 : ((covr r₀).card : ℝ)
      ≤ ((2 * Nat.ceil (L / (σ - 2 * ρ))) ^ p : ℕ) := by
    exact_mod_cast hmain
  linarith

end Packing

end Qatlib.QuantumParameterGeneration
