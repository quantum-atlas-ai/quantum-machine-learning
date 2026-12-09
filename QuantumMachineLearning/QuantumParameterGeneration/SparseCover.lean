module

public import QuantumMachineLearning.QuantumParameterGeneration.Packing
public import Mathlib.Algebra.BigOperators.Fin
/-! Round 3 continuation, Theorem D (positive G10): sparse exact cover.

`Packing.lean` proves the separation side: any `L`-Lipschitz readout
`(ℝ^p, ℓ∞) → (ℝ^M, ℓ₁)` that `1/4`-covers the *whole* Boolean cube
needs `2 ^ M ≤ (2 ⌈2L⌉) ^ p`. This module delivers the matching
positive direction for a *structured* target class — the one-sparse
family — with the same interface:

* `sparseAnsatz`: an explicit ansatz with disjointly supported bumps of
  radius `1/8` at the ternary grid corners of `{0, 1/2, 1} ^ p`.
* `sparseAnsatz_corner_eq`: at corner `c_m` the ansatz is *exactly*
  `e_m` (error `0`, stronger than the `1/4` cover form).
* `sparseAnsatz_lipschitz`: the ansatz is `16`-Lipschitz in the same
  witness form as `packing_separation`. The key step is the
  support-boundary argument: a positive bump with the counterpart zero
  is at distance at most `8 ‖φ - φ'‖∞` from the support boundary.
* `sparse_cover_exists`: for `M ≤ 3 ^ p` there is a `16`-Lipschitz
  family on `[0,1]^p` hitting every one-hot target exactly —
  logarithmically many coordinates (`p = ⌈log₃ M⌉` suffices).
* `cube_cover_sixfold_lower`: by contrast, a `16`-Lipschitz family
  covering the full cube needs `M ≤ 6 * p`.

Together these exhibit the honest trade: the packing obstruction is
*separation* of the target class, not dimension per se — the sparse
family (diameter `2`) is exactly coverable with `O(log M)`
coordinates, while the full cube forces `p = Ω(M / log L)`. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section SparseCover

variable {M p : ℕ}

/-- Contraction property of `x ↦ max 0 x`. -/
theorem abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero]
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith : (0 : ℝ) ≤ a - b)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb]
    have e1 : |0 - b| = |b| := by rw [zero_sub, abs_neg]
    rw [e1, abs_of_nonneg hb,
      abs_of_nonpos (by linarith : (a - b : ℝ) ≤ 0)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]
    simp

/-- The ℓ∞ distance on `Fin p → ℝ` (sup over coordinates; same form as
the packing module's grid argument). -/
noncomputable def supDist [Nonempty (Fin p)] (φ ψ : Fin p → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => |φ j - ψ j|)

theorem supDist_nonneg [Nonempty (Fin p)] (φ ψ : Fin p → ℝ) :
    0 ≤ supDist φ ψ := by
  obtain ⟨j₀⟩ : Nonempty (Fin p) := ‹Nonempty (Fin p)›
  have h1 : (0 : ℝ) ≤ |φ j₀ - ψ j₀| := abs_nonneg _
  exact le_trans h1 (Finset.le_sup' (fun j => |φ j - ψ j|)
    (Finset.mem_univ j₀))

theorem le_supDist [Nonempty (Fin p)] {φ ψ : Fin p → ℝ} {d : ℝ}
    (h : ∀ j, |φ j - ψ j| ≤ d) : supDist φ ψ ≤ d := by
  unfold supDist
  exact (Finset.sup'_le_iff Finset.univ_nonempty
    (fun j => |φ j - ψ j|)).mpr (fun j _ => h j)

theorem supDist_self [Nonempty (Fin p)] (φ : Fin p → ℝ) :
    supDist φ φ = 0 := by
  refine le_antisymm ?_ (supDist_nonneg φ φ)
  exact le_supDist (fun j => by rw [sub_self, abs_zero])

theorem supDist_comm [Nonempty (Fin p)] (φ ψ : Fin p → ℝ) :
    supDist φ ψ = supDist ψ φ := by
  unfold supDist
  exact Finset.sup'_congr Finset.univ_nonempty rfl
    (fun j _ => abs_sub_comm _ _)

theorem supDist_triangle [Nonempty (Fin p)] (φ ψ χ : Fin p → ℝ) :
    supDist φ χ ≤ supDist φ ψ + supDist ψ χ := by
  refine le_supDist ?_
  intro j
  have h1 := abs_triangle (φ j) (ψ j) (χ j)
  have h2 : |φ j - ψ j| ≤ supDist φ ψ :=
    Finset.le_sup' (fun j => |φ j - ψ j|) (Finset.mem_univ j)
  have h3 : |ψ j - χ j| ≤ supDist ψ χ :=
    Finset.le_sup' (fun j => |ψ j - χ j|) (Finset.mem_univ j)
  linarith

/-- The ternary grid corner of target `m` under an injective encoding. -/
noncomputable def sparseCorner (ι : Fin M → Fin p → Fin 3) (m : Fin M)
    (j : Fin p) : ℝ := ((ι m j : ℕ) : ℝ) / 2

/-- Distinct targets have corners at ℓ∞ distance at least `1/2`. -/
theorem sparseCorner_sep [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    (hinj : Function.Injective ι) {m m' : Fin M} (h : m ≠ m') :
    (1 : ℝ) / 2 ≤ supDist (sparseCorner ι m) (sparseCorner ι m') := by
  have hne : ∃ j, ι m j ≠ ι m' j := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact h (hinj (funext hcon))
  obtain ⟨j, hj⟩ := hne
  have h3a : (ι m j : ℕ) < 3 := (ι m j).isLt
  have h3b : (ι m' j : ℕ) < 3 := (ι m' j).isLt
  have hne' : (ι m j : ℕ) ≠ (ι m' j : ℕ) := fun hcon => hj (Fin.ext hcon)
  have habs : (1 : ℤ) ≤ |((ι m j : ℕ) : ℤ) - ((ι m' j : ℕ) : ℤ)| := by
    rcases lt_or_gt_of_ne
      (fun hcon => hne' (by exact_mod_cast hcon)) with h | h
    · rw [abs_of_neg (by linarith)]
      omega
    · rw [abs_of_pos (by linarith)]
      omega
  have hc : (1 : ℝ) ≤ |((ι m j : ℕ) : ℝ) - ((ι m' j : ℕ) : ℝ)| := by
    exact_mod_cast habs
  have hterm : (1 : ℝ) / 2
      ≤ |sparseCorner ι m j - sparseCorner ι m' j| := by
    unfold sparseCorner
    rw [show (((ι m j : ℕ) : ℝ)) / 2 - ((ι m' j : ℕ) : ℝ) / 2
          = (((ι m j : ℕ) : ℝ) - ((ι m' j : ℕ) : ℝ)) / 2 from by ring,
      abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      show ((1 : ℝ) / 2) * 2 = 1 from by ring]
    exact hc
  exact le_trans hterm
    (Finset.le_sup' (fun j => |sparseCorner ι m j - sparseCorner ι m' j|)
      (Finset.mem_univ j))

/-- The one-sparse ansatz: disjointly supported bumps of radius `1/8`
at the ternary corners. -/
noncomputable def sparseAnsatz [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    (φ : Fin p → ℝ) (m : Fin M) : ℝ :=
  max 0 (1 - 8 * supDist φ (sparseCorner ι m))

/-- At its own corner the ansatz is *exactly* the one-hot target. -/
theorem sparseAnsatz_corner_eq [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    (hinj : Function.Injective ι) (m : Fin M) :
    sparseAnsatz ι (sparseCorner ι m)
      = cornerVec M (fun i' => i' = m) := by
  funext i
  rcases eq_or_ne i m with h | h
  · subst h
    unfold sparseAnsatz cornerVec
    rw [supDist_self]
    simp
  · have hsep := sparseCorner_sep ι hinj h
    rw [supDist_comm] at hsep
    have hmax : sparseAnsatz ι (sparseCorner ι m) i = 0 := by
      unfold sparseAnsatz
      exact max_eq_left (by linarith)
    unfold cornerVec
    rw [hmax]
    simp [h]

/-- Positivity pins the bump inside its support. -/
theorem sparseAnsatz_pos_lt [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    {ψ : Fin p → ℝ} {m : Fin M} (h : 0 < sparseAnsatz ι ψ m) :
    supDist ψ (sparseCorner ι m) < 1 / 8 := by
  by_contra hcon
  push_neg at hcon
  have hmax : sparseAnsatz ι ψ m = 0 := by
    unfold sparseAnsatz
    exact max_eq_left (by linarith)
  linarith

/-- The ansatz is `16`-Lipschitz in the witness form of
`packing_separation`. -/
theorem sparseAnsatz_lipschitz [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    (hinj : Function.Injective ι) :
    ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |sparseAnsatz ι φ i - sparseAnsatz ι φ' i| ≤ 16 * d := by
  intro φ φ' d hd
  have hDd : supDist φ φ' ≤ d := le_supDist hd
  have hDnn : (0 : ℝ) ≤ supDist φ φ' := supDist_nonneg φ φ'
  -- raw per-coordinate contraction
  have hb : ∀ m : Fin M,
      |sparseAnsatz ι φ m - sparseAnsatz ι φ' m| ≤ 8 * supDist φ φ' := by
    intro m
    have h1 : |max 0 (1 - 8 * supDist φ (sparseCorner ι m))
          - max 0 (1 - 8 * supDist φ' (sparseCorner ι m))|
        ≤ |(1 - 8 * supDist φ (sparseCorner ι m))
            - (1 - 8 * supDist φ' (sparseCorner ι m))| :=
      abs_max_zero_sub_le _ _
    have h2 : |(1 - 8 * supDist φ (sparseCorner ι m))
          - (1 - 8 * supDist φ' (sparseCorner ι m))|
        = 8 * |supDist φ (sparseCorner ι m)
            - supDist φ' (sparseCorner ι m)| := by
      have e : ∀ x y : ℝ, |(1 - 8 * x) - (1 - 8 * y)| = 8 * |x - y| := by
        intro x y
        rw [show (1 - 8 * x) - (1 - 8 * y) = 8 * (y - x) from by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_sub_comm]
      exact e _ _
    have h3 : |supDist φ (sparseCorner ι m)
          - supDist φ' (sparseCorner ι m)| ≤ supDist φ φ' := by
      have t1 := supDist_triangle φ φ' (sparseCorner ι m)
      have t2 := supDist_triangle φ' φ (sparseCorner ι m)
      rw [supDist_comm φ' φ] at t2
      rw [abs_le]
      constructor <;> linarith
    unfold sparseAnsatz
    exact le_trans (le_trans h1 h2.le)
      (by exact mul_le_mul_of_nonneg_left h3 (by norm_num))
  -- activity analysis
  have hwz : ∀ (ψ : Fin p → ℝ) (m : Fin M),
      ¬(0 < sparseAnsatz ι ψ m) → sparseAnsatz ι ψ m = 0 := by
    intro ψ m h
    rcases lt_or_eq_of_le
      (show (0 : ℝ) ≤ sparseAnsatz ι ψ m by exact le_max_left 0 _) with h0 | h0
    · exact absurd h0 h
    · exact h0.symm
  have hone : ∀ (ψ : Fin p → ℝ) (m m' : Fin M),
      0 < sparseAnsatz ι ψ m → 0 < sparseAnsatz ι ψ m' → m = m' := by
    intro ψ m m' h h'
    by_contra hne
    have hsep := sparseCorner_sep ι hinj hne
    have hs := sparseAnsatz_pos_lt ι h
    have hs' := sparseAnsatz_pos_lt ι h'
    have htri := supDist_triangle (sparseCorner ι m) ψ (sparseCorner ι m')
    rw [supDist_comm (sparseCorner ι m) ψ] at htri
    linarith
  classical
  set S : Finset (Fin M) := Finset.univ.filter
    (fun m => 0 < sparseAnsatz ι φ m ∨ 0 < sparseAnsatz ι φ' m) with hS
  have hcard : S.card ≤ 2 := by
    by_cases hx : ∃ m₀ : Fin M, 0 < sparseAnsatz ι φ m₀
    · obtain ⟨m₀, hm₀⟩ := hx
      by_cases hy : ∃ n₀ : Fin M, 0 < sparseAnsatz ι φ' n₀
      · obtain ⟨n₀, hn₀⟩ := hy
        have hsub : S ⊆ insert m₀ (insert n₀ (∅ : Finset (Fin M))) := by
          intro m hm
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm with h | h
          · exact Finset.mem_insert.mpr
              (Or.inl (hone φ m m₀ h hm₀))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
              (Or.inl (hone φ' m n₀ h hn₀))))
        refine (Finset.card_le_card hsub).trans ?_
        have h1 := Finset.card_insert_le (α := Fin M) m₀
          (insert n₀ (∅ : Finset (Fin M)))
        have h2 := Finset.card_insert_le (α := Fin M) n₀ (∅ : Finset (Fin M))
        rw [Finset.card_empty] at h2
        omega
      · have hsub : S ⊆ insert m₀ (∅ : Finset (Fin M)) := by
          intro m hm
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm with h | h
          · exact Finset.mem_insert.mpr (Or.inl (hone φ m m₀ h hm₀))
          · exact absurd ⟨m, h⟩ hy
        refine (Finset.card_le_card hsub).trans ?_
        simp
    · by_cases hy : ∃ n₀ : Fin M, 0 < sparseAnsatz ι φ' n₀
      · obtain ⟨n₀, hn₀⟩ := hy
        have hsub : S ⊆ insert n₀ (∅ : Finset (Fin M)) := by
          intro m hm
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm with h | h
          · exact absurd ⟨m, h⟩ hx
          · exact Finset.mem_insert.mpr (Or.inl (hone φ' m n₀ h hn₀))
        refine (Finset.card_le_card hsub).trans ?_
        have h1 := Finset.card_insert_le (α := Fin M) n₀ (∅ : Finset (Fin M))
        rw [Finset.card_empty] at h1
        omega
      · have hsub : S ⊆ (∅ : Finset (Fin M)) := by
          intro m hm
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm with h | h
          · exact absurd ⟨m, h⟩ hx
          · exact absurd ⟨m, h⟩ hy
        refine le_trans (Finset.card_le_card hsub) ?_
        rw [Finset.card_empty]
        omega
  have hterm : ∀ m ∈ S,
      |sparseAnsatz ι φ m - sparseAnsatz ι φ' m| ≤ 8 * supDist φ φ' := by
    intro m hm
    have hm' : 0 < sparseAnsatz ι φ m ∨ 0 < sparseAnsatz ι φ' m := by
      simpa [hS] using hm
    rcases hm' with h1 | h1
    · by_cases h2 : 0 < sparseAnsatz ι φ' m
      · exact hb m
      · -- φ-active only: the bump is within `8 D` of its boundary
        have hw0 : sparseAnsatz ι φ' m = 0 := hwz φ' m (by simpa using h2)
        have hfar : 1 / 8 ≤ supDist φ' (sparseCorner ι m) := by
          by_contra hcon
          push_neg at hcon
          have hgt : 0 < sparseAnsatz ι φ' m := by
            unfold sparseAnsatz
            rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1
              - 8 * supDist φ' (sparseCorner ι m))]
            linarith
          exact h2 hgt
        have hs := sparseAnsatz_pos_lt ι h1
        have htri := supDist_triangle φ' φ (sparseCorner ι m)
        rw [supDist_comm φ' φ] at htri
        have hweq : sparseAnsatz ι φ m
            = 1 - 8 * supDist φ (sparseCorner ι m) := by
          unfold sparseAnsatz
          exact max_eq_right (by linarith)
        have hpos : (0 : ℝ) < 1 - 8 * supDist φ (sparseCorner ι m) := by
          linarith [hs]
        rw [hweq, hw0, sub_zero, abs_of_pos hpos]
        linarith
    · by_cases h2 : 0 < sparseAnsatz ι φ m
      · exact hb m
      · -- φ'-active only: symmetric boundary argument
        have hw0 : sparseAnsatz ι φ m = 0 := hwz φ m (by simpa using h2)
        have hfar : 1 / 8 ≤ supDist φ (sparseCorner ι m) := by
          by_contra hcon
          push_neg at hcon
          have hgt : 0 < sparseAnsatz ι φ m := by
            unfold sparseAnsatz
            rw [max_eq_right (by linarith : (0 : ℝ) ≤ 1
              - 8 * supDist φ (sparseCorner ι m))]
            linarith
          exact h2 hgt
        have hs := sparseAnsatz_pos_lt ι h1
        have htri := supDist_triangle φ φ' (sparseCorner ι m)
        have hweq : sparseAnsatz ι φ' m
            = 1 - 8 * supDist φ' (sparseCorner ι m) := by
          unfold sparseAnsatz
          exact max_eq_right (by linarith)
        have hneg : (0 : ℝ) - (1 - 8 * supDist φ' (sparseCorner ι m)) < 0 := by
          linarith [hs]
        rw [hw0, hweq, abs_of_neg hneg]
        linarith
  have hcomp : ∀ m ∈ Sᶜ,
      |sparseAnsatz ι φ m - sparseAnsatz ι φ' m| = 0 := by
    intro m hm
    have h : ¬(0 < sparseAnsatz ι φ m ∨ 0 < sparseAnsatz ι φ' m) := by
      simpa [hS] using hm
    rw [not_or] at h
    have e1 : sparseAnsatz ι φ m = 0 := hwz φ m (by simpa using h.1)
    have e2 : sparseAnsatz ι φ' m = 0 := hwz φ' m (by simpa using h.2)
    rw [e1, e2]
    ring
  have hsumsplit := Finset.sum_add_sum_compl S
    (fun m => |sparseAnsatz ι φ m - sparseAnsatz ι φ' m|)
  rw [← hsumsplit,
    Finset.sum_eq_zero fun m hm => hcomp m hm, add_zero]
  calc ∑ m ∈ S, |sparseAnsatz ι φ m - sparseAnsatz ι φ' m|
      ≤ ∑ m ∈ S, (8 * supDist φ φ') :=
        Finset.sum_le_sum fun m hm => hterm m hm
    _ = ((S.card : ℕ) : ℝ) * (8 * supDist φ φ') := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (8 * supDist φ φ') :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (mul_nonneg (by norm_num) hDnn)
    _ ≤ 2 * (8 * d) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left hDd (by norm_num)
    _ = 16 * d := by ring

/-- **Sparse exact cover (Theorem D, positive G10).** For `M ≤ 3 ^ p`
there is a `16`-Lipschitz ansatz `(Fin p → ℝ) → (Fin M → ℝ)` (witness
form, `(ℓ∞, ℓ₁)`) whose parameters include the ternary corners of
`[0,1]^p`, and at corner `c_m` the ansatz equals the one-hot target
`e_m` *exactly*. So the one-sparse family needs only
`p = ⌈log₃ M⌉` Lipschitz coordinates. -/
theorem sparse_cover_exists (hp : 0 < p) (hMp : M ≤ 3 ^ p) :
    ∃ A : (Fin p → ℝ) → (Fin M → ℝ),
      (∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
        ∑ i, |A φ i - A φ' i| ≤ 16 * d) ∧
      (∀ m : Fin M, ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
        A φ = cornerVec M (fun i' => i' = m)) := by
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hcast : Function.Injective
      (fun (i : Fin M) => (⟨i.1, lt_of_lt_of_le i.2 hMp⟩ : Fin (3 ^ p))) := by
    intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  set ι : Fin M → Fin p → Fin 3 :=
    fun i => (finFunctionFinEquiv (m := 3) (n := p)).symm
      (⟨i.1, lt_of_lt_of_le i.2 hMp⟩ : Fin (3 ^ p)) with hι
  have hinj : Function.Injective ι :=
    fun a b h => hcast ((finFunctionFinEquiv (m := 3) (n := p)).symm.injective h)
  refine ⟨sparseAnsatz ι, sparseAnsatz_lipschitz ι hinj, fun m => ?_⟩
  refine ⟨sparseCorner ι m, ?_, sparseAnsatz_corner_eq ι hinj m⟩
  intro j
  have h3 : (ι m j : ℕ) ≤ 2 := by
    have hlt := (ι m j).isLt
    omega
  unfold sparseCorner
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact_mod_cast h3

/-- **Contrast with the cube (packing side, `L = 16`).** Any
`16`-Lipschitz family `1/4`-covering the *whole* Boolean cube satisfies
`M ≤ 6 * p`, while `sparse_cover_exists` covers the one-sparse family
exactly with `M ≤ 3 ^ p`. The packing obstruction is separation of the
target class, not dimension per se. -/
theorem cube_cover_sixfold_lower (_hp : 0 < p)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ 16 * d)
    (hcover : ∀ b : Fin M → Bool, ∃ φ : Fin p → ℝ,
      (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M b i| ≤ 1 / 4) :
    M ≤ 6 * p := by
  have h := packing_separation (L := 16) (by norm_num) hlip hcover
  have h32 : ((2 : ℕ) * Nat.ceil ((2 : ℝ) * 16)) = 64 := by
    norm_num
  rw [h32, show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h


variable {k : ℕ}

/-- The k-sparse ansatz: superposition of `k` one-sparse selectors on
independent parameter chunks. -/
noncomputable def ksparseAnsatz [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    (Φ : Fin k → Fin p → ℝ) (m : Fin M) : ℝ :=
  ∑ s, sparseAnsatz ι (Φ s) m

/-- The k-sparse ansatz is `16 * k`-Lipschitz, reusing the one-sparse
bound chunk by chunk. -/
theorem ksparseAnsatz_lipschitz [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    (hinj : Function.Injective ι) :
    ∀ ⦃Φ Φ' : Fin k → Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ s j, |Φ s j - Φ' s j| ≤ d) →
      ∑ m, |ksparseAnsatz ι Φ m - ksparseAnsatz ι Φ' m| ≤ (16 * k) * d := by
  intro Φ Φ' d hd
  have hkey : ∀ m : Fin M,
      ksparseAnsatz ι Φ m - ksparseAnsatz ι Φ' m
        = ∑ s, (sparseAnsatz ι (Φ s) m - sparseAnsatz ι (Φ' s) m) := by
    intro m
    unfold ksparseAnsatz
    rw [← Finset.sum_sub_distrib]
  calc ∑ m, |ksparseAnsatz ι Φ m - ksparseAnsatz ι Φ' m|
      = ∑ m, |∑ s, (sparseAnsatz ι (Φ s) m - sparseAnsatz ι (Φ' s) m)| := by
        exact Finset.sum_congr rfl fun m _ => by rw [hkey m]
    _ ≤ ∑ m, ∑ s, |sparseAnsatz ι (Φ s) m - sparseAnsatz ι (Φ' s) m| :=
        Finset.sum_le_sum fun m _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s, ∑ m, |sparseAnsatz ι (Φ s) m - sparseAnsatz ι (Φ' s) m| :=
        Finset.sum_comm
    _ ≤ ∑ s, (16 * d) := Finset.sum_le_sum fun s _ =>
        sparseAnsatz_lipschitz ι hinj (fun j => hd s j)
    _ = k * (16 * d) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ = (16 * k) * d := by ring

/-- At an injective selection's corners the k-sparse ansatz is exactly
the selection's Boolean vector (collision handling: exactness is
promised on distinct selections). -/
theorem ksparseAnsatz_corner_eq [Nonempty (Fin p)] (ι : Fin M → Fin p → Fin 3)
    (hinj : Function.Injective ι) (σ : Fin k ↪ Fin M) :
    ksparseAnsatz ι (fun s => sparseCorner ι (σ s))
      = cornerVec M (fun m => m ∈ Finset.image σ Finset.univ) := by
  funext m
  unfold ksparseAnsatz
  rw [Finset.sum_congr rfl fun s _ =>
    congrFun (sparseAnsatz_corner_eq ι hinj (σ s)) m]
  by_cases hm : m ∈ Finset.image σ Finset.univ
  · obtain ⟨s₀, _, hs₀⟩ := Finset.mem_image.mp hm
    have h1 : ∑ s, cornerVec M (fun i' => i' = σ s) m
        = cornerVec M (fun i' => i' = σ s₀) m := by
      rw [Finset.sum_eq_single s₀]
      · intro s _ hne
        have hne2 : m ≠ σ s := fun hcon =>
          hne (σ.injective (hs₀.trans hcon).symm)
        simp [cornerVec, hne2]
      · intro hcon
        exact absurd (Finset.mem_univ s₀) hcon
    rw [h1]
    simp [cornerVec, hm, hs₀]
  · have h0 : ∀ s : Fin k, cornerVec M (fun i' => i' = σ s) m = 0 := by
      intro s
      have hne2 : m ≠ σ s := fun hcon =>
        hm (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hcon.symm⟩)
      simp [cornerVec, hne2]
    rw [Finset.sum_eq_zero fun s _ => h0 s]
    simp [cornerVec, hm]

/-- **k-sparse exact cover (Theorem D′, positive G10 generalization).**
For `M ≤ 3 ^ p` there is a `(16 * k)`-Lipschitz ansatz on `k` chunks of
`[0,1]^p` that hits the Boolean vector of *every* injective selection
`σ : Fin k ↪ Fin M` exactly — i.e. the whole k-sparse family with
`p = k * ⌈log₃ M⌉` Lipschitz coordinates (within an absolute constant
of the packing bound, which forces `L ≥ 2k` by image diameter). -/
theorem ksparse_cover_exists (hp : 0 < p) (hMp : M ≤ 3 ^ p) :
    ∃ A : (Fin k → Fin p → ℝ) → (Fin M → ℝ),
      (∀ ⦃Φ Φ' : Fin k → Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ s j, |Φ s j - Φ' s j| ≤ d) →
        ∑ m, |A Φ m - A Φ' m| ≤ (16 * k) * d) ∧
      (∀ σ : Fin k ↪ Fin M, ∃ Φ : Fin k → Fin p → ℝ,
        (∀ s j, Φ s j ∈ Set.Icc (0 : ℝ) 1) ∧
        A Φ = cornerVec M (fun m => m ∈ Finset.image σ Finset.univ)) := by
  haveI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hcast : Function.Injective
      (fun (i : Fin M) => (⟨i.1, lt_of_lt_of_le i.2 hMp⟩ : Fin (3 ^ p))) := by
    intro a b h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  set ι : Fin M → Fin p → Fin 3 :=
    fun i => (finFunctionFinEquiv (m := 3) (n := p)).symm
      (⟨i.1, lt_of_lt_of_le i.2 hMp⟩ : Fin (3 ^ p)) with hι
  have hinj : Function.Injective ι :=
    fun a b h => hcast ((finFunctionFinEquiv (m := 3) (n := p)).symm.injective h)
  refine ⟨ksparseAnsatz ι, ksparseAnsatz_lipschitz ι hinj, fun σ => ?_⟩
  refine ⟨fun s => sparseCorner ι (σ s), fun s j => ?_,
    ksparseAnsatz_corner_eq ι hinj σ⟩
  have h3 : (ι (σ s) j : ℕ) ≤ 2 := by
    have hlt := (ι (σ s) j).isLt
    omega
  unfold sparseCorner
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact_mod_cast h3


/-- **Generalized packing separation (any target family).** An
`L`-Lipschitz readout that `1/4`-covers a *family* `F` of Boolean
targets (not necessarily the whole cube) satisfies
`#F ≤ (2 ⌈2L⌉) ^ p` — distinct Boolean targets are automatically
ℓ₁-separated, which is all the grid-injection argument needs. -/
theorem packing_separation_family {L : ℝ} (hL : (1 : ℝ) ≤ L)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ L * d)
    (F : Finset (Fin M → Bool))
    (hcover : ∀ b ∈ F, ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M b i| ≤ 1 / 4) :
    F.card ≤ (2 * Nat.ceil (2 * L)) ^ p := by
  classical
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL
  have h2Lpos : (0 : ℝ) < 2 * L := by linarith
  choose G hGmem hGcov using hcover
  have hGbounds : ∀ (b : Fin M → Bool), ∀ hb : b ∈ F, ∀ j,
      0 ≤ G b hb j ∧ G b hb j ≤ 1 := fun b hb j =>
    Set.mem_Icc.mp (hGmem b hb j)
  have hge0 : ∀ (b : Fin M → Bool), ∀ hb : b ∈ F, ∀ j,
      (0 : ℝ) ≤ 2 * L * G b hb j := fun b hb j =>
    mul_nonneg (by linarith) (hGbounds b hb j).1
  rcases Nat.eq_zero_or_pos p with hp0 | hp1
  · -- p = 0: all parameters coincide, so at most one target
    have hle : F.card ≤ 1 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨b, b', hb, hb', hne⟩ := Finset.one_lt_card_iff.mp hcon
      have hfeq : G b hb = G b' hb' := by
        funext j
        exact absurd (show (j : ℕ) < 0 by rw [← hp0]; exact j.2)
          (Nat.not_lt_zero _)
      have hd1 := hGcov b hb
      have hd2 := hGcov b' hb'
      have hsep := l1_dist_corners_ge M b b' hne
      have htri1 : ∑ i, |cornerVec M b i - cornerVec M b' i|
          ≤ ∑ i, |cornerVec M b i - A (G b hb) i|
            + ∑ i, |A (G b hb) i - cornerVec M b' i| :=
        l1_triangle M _ _ _
      have hcomm1 : ∑ i, |cornerVec M b i - A (G b hb) i|
          = ∑ i, |A (G b hb) i - cornerVec M b i| :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      rw [hcomm1] at htri1
      have htri2 : ∑ i, |A (G b hb) i - cornerVec M b' i|
          ≤ ∑ i, |A (G b hb) i - A (G b' hb') i|
            + ∑ i, |A (G b' hb') i - cornerVec M b' i| :=
        l1_triangle M _ _ _
      have hzero : ∑ i, |A (G b hb) i - A (G b' hb') i| = 0 := by
        rw [hfeq]
        simp
      rw [hzero, zero_add] at htri2
      linarith
    rw [hp0, pow_zero]
    exact hle
  · -- main case: the grid-cell injection on ↥F
    letI : Nonempty (Fin p) := ⟨0, hp1⟩
    have hcellrange : ∀ (b : ↥F) (j : Fin p),
        gridIdx p L (G b b.2) j < Nat.ceil (2 * L) + 1 := by
      intro b j
      have hfloornonneg : (0 : ℤ) ≤ Int.floor (2 * L * G b b.2 j) :=
        Int.floor_nonneg.mpr (hge0 b b.2 j)
      have hupper : 2 * L * G b b.2 j < ((Nat.ceil (2 * L) + 1 : ℕ) : ℝ) := by
        have h1 : ((2 : ℝ) * L) ≤ ((Nat.ceil (2 * L) : ℕ) : ℝ) := Nat.le_ceil (2 * L)
        have h2 : ((Nat.ceil (2 * L) : ℕ) : ℝ)
            < ((Nat.ceil (2 * L) + 1 : ℕ) : ℝ) :=
          Nat.cast_lt.mpr (Nat.lt_succ_self _)
        have h3 : 2 * L * G b b.2 j ≤ 2 * L :=
          calc 2 * L * G b b.2 j ≤ 2 * L * 1 :=
                mul_le_mul_of_nonneg_left (hGbounds b b.2 j).2 (by linarith)
            _ = 2 * L := mul_one _
        linarith
      have hfloorlt : Int.floor (2 * L * G b b.2 j)
          < ((Nat.ceil (2 * L) + 1 : ℕ) : ℤ) :=
        (Int.floor_lt (a := 2 * L * G b b.2 j)).mpr (by exact_mod_cast hupper)
      exact (Int.toNat_lt (n := Nat.ceil (2 * L) + 1) hfloornonneg).mpr hfloorlt
    have hinj : Function.Injective
        (fun b : ↥F => fun j : Fin p =>
          (⟨gridIdx p L (G b b.2) j, hcellrange b j⟩ :
            Fin (Nat.ceil (2 * L) + 1))) := by
      intro b b' hbb'
      by_contra hne
      have hd1 := hGcov b b.2
      have hd2 := hGcov b' b'.2
      have hsep := l1_dist_corners_ge M (b : Fin M → Bool) (b' : Fin M → Bool)
        (fun h => hne (Subtype.ext h))
      have htri1 : ∑ i, |cornerVec M (b : Fin M → Bool) i
            - cornerVec M (b' : Fin M → Bool) i|
          ≤ ∑ i, |cornerVec M (b : Fin M → Bool) i - A (G b b.2) i|
            + ∑ i, |A (G b b.2) i - cornerVec M (b' : Fin M → Bool) i| :=
        l1_triangle M _ _ _
      have hcomm1 : ∑ i, |cornerVec M (b : Fin M → Bool) i - A (G b b.2) i|
          = ∑ i, |A (G b b.2) i - cornerVec M (b : Fin M → Bool) i| :=
        Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
      rw [hcomm1] at htri1
      have htri2 : ∑ i, |A (G b b.2) i - cornerVec M (b' : Fin M → Bool) i|
          ≤ ∑ i, |A (G b b.2) i - A (G b' b'.2) i|
            + ∑ i, |A (G b' b'.2) i - cornerVec M (b' : Fin M → Bool) i| :=
        l1_triangle M _ _ _
      have himgsep : (1 : ℝ) / 2
          ≤ ∑ i, |A (G b b.2) i - A (G b' b'.2) i| := by
        linarith
      have hcell : ∀ j, (Int.floor (2 * L * G b b.2 j)).toNat
          = (Int.floor (2 * L * G b' b'.2 j)).toNat := by
        intro j
        have hval := congrFun hbb' j
        simp only [Fin.mk.injEq] at hval
        exact hval
      have hcellf : ∀ j, Int.floor (2 * L * G b b.2 j)
          = Int.floor (2 * L * G b' b'.2 j) := by
        intro j
        have e1 : (0 : ℤ) ≤ Int.floor (2 * L * G b b.2 j) :=
          Int.floor_nonneg.mpr (hge0 b b.2 j)
        have e2 : (0 : ℤ) ≤ Int.floor (2 * L * G b' b'.2 j) :=
          Int.floor_nonneg.mpr (hge0 b' b'.2 j)
        calc Int.floor (2 * L * G b b.2 j) = ((Int.floor (2 * L * G b b.2 j)).toNat : ℤ) :=
              (Int.toNat_of_nonneg e1).symm
          _ = ((Int.floor (2 * L * G b' b'.2 j)).toNat : ℤ) := by exact_mod_cast hcell j
          _ = Int.floor (2 * L * G b' b'.2 j) := Int.toNat_of_nonneg e2
      have hpoint : ∀ j, |G b b.2 j - G b' b'.2 j| < 1 / (2 * L) := by
        intro j
        have hcellj := abs_sub_lt_one_of_floor_eq (hcellf j)
        have hexp : |2 * L * G b b.2 j - 2 * L * G b' b'.2 j|
            = |2 * L| * |G b b.2 j - G b' b'.2 j| := by
          rw [← abs_mul]
          congr 1
          ring
        rw [hexp, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * L)] at hcellj
        have hmul : |G b b.2 j - G b' b'.2 j| * (2 * L) < 1 := by
          rw [mul_comm]
          exact hcellj
        exact (lt_div_iff₀ h2Lpos).mpr hmul
      have hsuplt : (Finset.univ.sup' Finset.univ_nonempty)
          (fun j => |G b b.2 j - G b' b'.2 j|) < 1 / (2 * L) :=
        Finset.sup'_lt_iff Finset.univ_nonempty |>.mpr fun j _ => hpoint j
      have hlipapplied : ∑ i, |A (G b b.2) i - A (G b' b'.2) i|
          ≤ L * (Finset.univ.sup' Finset.univ_nonempty)
            (fun j => |G b b.2 j - G b' b'.2 j|) :=
        hlip (fun j => Finset.le_sup' (fun x => |G b b.2 x - G b' b'.2 x|)
          (Finset.mem_univ j))
      have hhalf : L * (1 / (2 * L)) = 1 / 2 := by
        field_simp
      have hlt2 : L * (Finset.univ.sup' Finset.univ_nonempty)
          (fun j => |G b b.2 j - G b' b'.2 j|) < 1 / 2 := by
        rw [← hhalf]
        exact mul_lt_mul_of_pos_left hsuplt hLpos
      linarith
    have hcard1 : Fintype.card ↥F = F.card := Fintype.card_coe F
    have hcard2 : Fintype.card (Fin p → Fin (Nat.ceil (2 * L) + 1))
        = (Nat.ceil (2 * L) + 1) ^ p := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hle : F.card ≤ (Nat.ceil (2 * L) + 1) ^ p := by
      rw [← hcard1]
      calc Fintype.card ↥F ≤ Fintype.card (Fin p → Fin (Nat.ceil (2 * L) + 1)) :=
            Fintype.card_le_of_injective _ hinj
        _ = (Nat.ceil (2 * L) + 1) ^ p := hcard2
    have h2ceil : (2 : ℕ) ≤ Nat.ceil (2 * L) := by
      have h3 := Nat.le_ceil ((2 : ℝ) * L)
      have h4 : ((2 : ℝ)) ≤ 2 * L := by linarith
      exact (Nat.cast_le (α := ℝ)).mp (le_trans h4 h3)
    have hKle : Nat.ceil (2 * L) + 1 ≤ 2 * Nat.ceil (2 * L) := by omega
    exact le_trans hle (Nat.pow_le_pow_left hKle p)

/-- The true-set of a Boolean vector. -/
def boolTrueSet {M : ℕ} (b : Fin M → Bool) : Finset (Fin M) :=
  Finset.univ.filter (fun i => b i)

/-- Weight-`k` Boolean vectors number exactly `C(M,k)` (via the
true-set / `powersetLen` bijection). -/
theorem card_weight_eq_choose (M k : ℕ) :
    (Finset.univ.filter (fun b : Fin M → Bool =>
      (boolTrueSet b).card = k)).card = Nat.choose M k := by
  classical
  have hsub1 : (Finset.univ.filter (fun b : Fin M → Bool =>
      (boolTrueSet b).card = k)).image boolTrueSet
      ⊆ Finset.univ.powersetCard k := by
    intro s hs
    obtain ⟨b, hb, hbs⟩ := Finset.mem_image.mp hs
    have hcard := (Finset.mem_filter.mp hb).2
    subst hbs
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by simpa [boolTrueSet] using hcard⟩
  have hsub2 : (Finset.univ.powersetCard k).image
      (fun s => (fun i => i ∈ s : Fin M → Bool))
      ⊆ Finset.univ.filter (fun b : Fin M → Bool => (boolTrueSet b).card = k) := by
    intro b hb
    obtain ⟨s, hs, hbs⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_powersetCard] at hs
    subst hbs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : boolTrueSet (fun i => i ∈ s) = s := by
      ext i
      simp [boolTrueSet, Finset.mem_filter]
    rw [heq, hs.2]
  have hinj1 : Function.Injective
      (boolTrueSet : (Fin M → Bool) → Finset (Fin M)) := by
    intro b b' h
    funext i
    have h1 : i ∈ boolTrueSet b ↔ i ∈ boolTrueSet b' := by rw [h]
    simpa [boolTrueSet, Finset.mem_filter] using h1
  have hinj2 : Function.Injective
      (fun s : Finset (Fin M) => (fun i => i ∈ s : Fin M → Bool)) := by
    intro s s' h
    have heq : ∀ t : Finset (Fin M),
        boolTrueSet (fun i => i ∈ t) = t := by
      intro t
      ext i
      simp [boolTrueSet, Finset.mem_filter]
    calc s = boolTrueSet (fun i => i ∈ s) := (heq s).symm
      _ = boolTrueSet (fun i => i ∈ s') := congrArg boolTrueSet h
      _ = s' := heq s'
  have hle1 : (Finset.univ.filter (fun b : Fin M → Bool =>
      (boolTrueSet b).card = k)).card
      ≤ ((Finset.univ.powersetCard k : Finset (Finset (Fin M)))).card := by
    calc (Finset.univ.filter (fun b : Fin M → Bool =>
          (boolTrueSet b).card = k)).card
        = ((Finset.univ.filter (fun b : Fin M → Bool =>
            (boolTrueSet b).card = k)).image boolTrueSet).card :=
          (Finset.card_image_of_injective _ hinj1).symm
      _ ≤ ((Finset.univ.powersetCard k : Finset (Finset (Fin M)))).card :=
          Finset.card_le_card hsub1
  have hle2 : ((Finset.univ.powersetCard k : Finset (Finset (Fin M)))).card
      ≤ (Finset.univ.filter (fun b : Fin M → Bool =>
        (boolTrueSet b).card = k)).card := by
    calc ((Finset.univ.powersetCard k : Finset (Finset (Fin M)))).card
        = ((Finset.univ.powersetCard k).image
            (fun s => (fun i => i ∈ s : Fin M → Bool))).card :=
          (Finset.card_image_of_injective _ hinj2).symm
      _ ≤ (Finset.univ.filter (fun b : Fin M → Bool =>
          (boolTrueSet b).card = k)).card := Finset.card_le_card hsub2
  have hcount : ((Finset.univ.powersetCard k : Finset (Finset (Fin M)))).card
      = Nat.choose M k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcount]
  exact le_antisymm hle1 hle2

/-- **k-sparse matching lower bound (Theorem D'').** Any `L`-Lipschitz
family `1/4`-covering all weight-`k` Boolean corners satisfies
`C(M,k) ≤ (2 ⌈2L⌉) ^ p`. With `ksparse_cover_exists` (upper bound
`p = k·⌈log₃ M⌉` at `L = 16k`) this pins the k-sparse coordinate
complexity: the standard bound `C(M,k) ≥ (M/k) ^ k` gives
`p ≥ k·log₂(M/k) / log₂(2⌈2L⌉)`. -/
theorem ksparse_cover_needs {L : ℝ} (hL : (1 : ℝ) ≤ L)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ L * d)
    (hcover : ∀ s : Finset (Fin M), s.card = k → ∃ φ : Fin p → ℝ,
      (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M (fun i' => i' ∈ s) i| ≤ 1 / 4) :
    Nat.choose M k ≤ (2 * Nat.ceil (2 * L)) ^ p := by
  classical
  have hcv : ∀ b ∈ Finset.univ.filter
      (fun b : Fin M → Bool => (boolTrueSet b).card = k),
      ∃ φ : Fin p → ℝ, (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M b i| ≤ 1 / 4 := by
    intro b hb
    have hcard := (Finset.mem_filter.mp hb).2
    obtain ⟨φ, hφmem, hφcov⟩ := hcover (boolTrueSet b) hcard
    refine ⟨φ, hφmem, ?_⟩
    have hbeq : (b : Fin M → Bool) = (fun i' => i' ∈ boolTrueSet b) := by
      funext i
      simp [boolTrueSet, Finset.mem_filter]
    rw [hbeq]
    exact hφcov
  have h1 := packing_separation_family hL hlip _ hcv
  rw [card_weight_eq_choose M k] at h1
  exact h1

/-- The `L = 16k` specialization of `ksparse_cover_needs`, matching the
Lipschitz constant of `ksparse_cover_exists`. -/
theorem ksparse_cover_sixfold (hk : 0 < k)
    {A : (Fin p → ℝ) → (Fin M → ℝ)}
    (hlip : ∀ ⦃φ φ' : Fin p → ℝ⦄ ⦃d : ℝ⦄, (∀ j, |φ j - φ' j| ≤ d) →
      ∑ i, |A φ i - A φ' i| ≤ (16 * k) * d)
    (hcover : ∀ s : Finset (Fin M), s.card = k → ∃ φ : Fin p → ℝ,
      (∀ j, φ j ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ i, |A φ i - cornerVec M (fun i' => i' ∈ s) i| ≤ 1 / 4) :
    Nat.choose M k ≤ (64 * k) ^ p := by
  have hL : (1 : ℝ) ≤ 16 * (k : ℝ) := by
    exact_mod_cast (by omega : (1 : ℕ) ≤ 16 * k)
  have h := ksparse_cover_needs hL hlip hcover
  have hceil : ((2 : ℕ) * Nat.ceil ((2 : ℝ) * ((16 : ℝ) * ((k : ℕ) : ℝ))))
      = 64 * k := by
    have e : ((2 : ℝ) * ((16 : ℝ) * ((k : ℕ) : ℝ)))
        = (((32 * k : ℕ) : ℝ)) := by
      push_cast
      ring
    rw [e, Nat.ceil_natCast]
    omega
  rw [hceil] at h
  exact h

end SparseCover

end Qatlib.QuantumParameterGeneration
