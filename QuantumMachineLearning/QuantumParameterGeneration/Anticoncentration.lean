module

public import QuantumMachineLearning.QuantumParameterGeneration.ClassicalSim
public import QuantumMachineLearning.QuantumParameterGeneration.ExplicitLaw
public import Mathlib.Data.Fintype.Card
/-! Round 3, anti-concentration (matching lower bound): counting core.

The research plan targets the matching lower bound for the ℓ₁ risk:
`E[ℓ₁] ≥ c · √((M-1)/T)` for an explicit constant, showing the upper
bound of Theorem A is tight for the empirical estimator. The route is
falling-factorial moments + Stirling inversion + Paley–Zygmund; this
module lands the counting core:

* `card_eq_at_three`: records fixing three distinct positions number
  `M^(T-3)` (the same partition argument as `card_eq_at_two`).
* `sum_fall3`: the third falling-factorial moment —
  `∑_f c(c-1)(c-2) = T(T-1)(T-2) · M^(T-3)` — by double counting over
  pairwise-distinct position triples (fiber restriction + swap).
* `sum_countAt_three`: the third raw moment via Stirling inversion,
  `n³ = n(n-1)(n-2) + 3n(n-1) + n`, deriving the second
  falling-factorial sum from the exact moments of `Moments.lean`.

* `sum_fall4` / `sum_countAt_four`: the fourth falling-factorial and raw
  moments (same structure one level deeper).
* `exp_fourth_dev_le`: `E[(p̂_i - 1/M)^4] ≤ 4 · (E[(p̂_i - 1/M)^2])²`
  for `2 ≤ M ≤ T` (the constant from `E[Δ⁴] = 3σ⁴ + σ²(1 - 6pq)`).
* `exp_l1_ge`: **the matching lower bound** — the expected ℓ₁ error is
  at least `(1/(16√2)) · √((M-1)/T)`, so the ℓ₁ scale of Theorem A is
  tight up to the absolute constant `16√2`. -/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

section Anticoncentration

variable (M T : ℕ)

/-- Pointwise cardinality: records with fixed values at three distinct
positions. -/
theorem card_eq_at_three (i : Fin M) {a b c : Fin T}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fintype.card {f : Fin T → Fin M // f a = i ∧ f b = i ∧ f c = i}
      = M ^ (T - 3) := by
  classical
  have h1 : ∀ f : Fin T → Fin M,
      (f a = i ∧ f b = i ∧ f c = i) ↔ ∀ j : Fin T,
        (if j = a ∨ j = b ∨ j = c then f j = i else True) := by
    intro f
    constructor
    · rintro ⟨ha, hb, hc⟩ j
      by_cases hj : j = a ∨ j = b ∨ j = c
      · rw [if_pos hj]
        rcases hj with h | h
        · rw [h, ha]
        · rcases h with h | h
          · rw [h, hb]
          · rw [h, hc]
      · rw [if_neg hj]
        exact trivial
    · intro h
      have ea := h a
      have eb := h b
      have ec := h c
      have hA : a = a ∨ a = b ∨ a = c := Or.inl rfl
      have hB : b = a ∨ b = b ∨ b = c := Or.inr (Or.inl rfl)
      have hC : c = a ∨ c = b ∨ c = c := Or.inr (Or.inr rfl)
      rw [if_pos hA] at ea
      rw [if_pos hB] at eb
      rw [if_pos hC] at ec
      exact ⟨ea, eb, ec⟩
  have hcard : ∀ j : Fin T,
      Fintype.card {x : Fin M // (if j = a ∨ j = b ∨ j = c then x = i else True)}
        = if j = a ∨ j = b ∨ j = c then 1 else M := by
    intro j
    by_cases hj : j = a ∨ j = b ∨ j = c
    · rw [if_pos hj]
      have e : {x : Fin M // (if j = a ∨ j = b ∨ j = c then x = i else True)}
          ≃ {x : Fin M // x = i} := Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e, Fintype.card_subtype_eq]
    · rw [if_neg hj]
      have e : {x : Fin M // (if j = a ∨ j = b ∨ j = c then x = i else True)}
          ≃ {x : Fin M // True} := Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e,
        Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
      simp
  have h3 : (2 : ℕ) ≤ T := by
    have hv1 := a.isLt
    have hv2 := b.isLt
    have hv3 := c.isLt
    have hne1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
    have hne2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
    have hne3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
    omega
  calc Fintype.card {f : Fin T → Fin M // f a = i ∧ f b = i ∧ f c = i}
      = Fintype.card {f : Fin T → Fin M //
          ∀ j, (if j = a ∨ j = b ∨ j = c then f j = i else True)} :=
        Fintype.card_congr
          (Equiv.subtypeEquivProp (funext fun f => propext (h1 f)))
    _ = Fintype.card (∀ j, {x : Fin M //
          (if j = a ∨ j = b ∨ j = c then x = i else True)}) :=
        Fintype.card_congr
          (Equiv.subtypePiEquivPi (β := fun _ => Fin M)
            (p := fun (_ : Fin T) (x : Fin M) =>
              if _ = a ∨ _ = b ∨ _ = c then x = i else True))
    _ = ∏ j, Fintype.card {x : Fin M //
          (if j = a ∨ j = b ∨ j = c then x = i else True)} :=
        Fintype.card_pi
    _ = ∏ j, (if j = a ∨ j = b ∨ j = c then (1 : ℕ) else M) :=
        Finset.prod_congr rfl fun j _ => hcard j
    _ = M ^ (T - 3) := by
        have hmem_b : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
        have hmem_c : c ∈ (Finset.univ.erase a).erase b :=
          Finset.mem_erase.mpr ⟨Ne.symm hbc,
            Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩⟩
        have hne_mem : ∀ j ∈ ((Finset.univ.erase a).erase b).erase c,
            (if j = a ∨ j = b ∨ j = c then (1 : ℕ) else M) = M := by
          intro j hj
          have j3 : j ≠ c := (Finset.mem_erase.mp hj).1
          have hj2 : j ∈ (Finset.univ.erase a).erase b := Finset.mem_of_mem_erase hj
          have j2 : j ≠ b := (Finset.mem_erase.mp hj2).1
          have hj1 : j ∈ Finset.univ.erase a := Finset.mem_of_mem_erase hj2
          have j1' : j ≠ a := (Finset.mem_erase.mp hj1).1
          rw [if_neg (by
            rintro (h | h | h)
            · exact j1' h
            · exact j2 h
            · exact j3 h)]
        have hpart : (Finset.univ : Finset (Fin T))
            = insert a (insert b (insert c (((Finset.univ.erase a).erase b).erase c))) := by
          have e1 : (Finset.univ : Finset (Fin T)) = insert a (Finset.univ.erase a) :=
            (Finset.insert_erase (Finset.mem_univ a)).symm
          have e2 : Finset.univ.erase a = insert b ((Finset.univ.erase a).erase b) :=
            (Finset.insert_erase hmem_b).symm
          have e3 : (Finset.univ.erase a).erase b
              = insert c (((Finset.univ.erase a).erase b).erase c) :=
            (Finset.insert_erase hmem_c).symm
          conv_lhs => rw [e1]
          conv_lhs => rw [e2]
          conv_lhs => rw [e3]
        have hna : a ∉ insert b (insert c (((Finset.univ.erase a).erase b).erase c)) := by
          intro hcon
          rcases Finset.mem_insert.mp hcon with h | h
          · exact hab h
          · rcases Finset.mem_insert.mp h with h | h
            · exact hac h
            · exact (Finset.mem_erase.mp
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1 rfl
        have hnb : b ∉ insert c (((Finset.univ.erase a).erase b).erase c) := by
          intro hcon
          rcases Finset.mem_insert.mp hcon with h | h
          · exact hbc h
          · exact ((Finset.mem_erase.mp ((Finset.mem_erase.mp h).2)).1) rfl
        have hnc : c ∉ ((Finset.univ.erase a).erase b).erase c :=
          Finset.notMem_erase c _
        have hA1 : a = a ∨ a = b ∨ a = c := Or.inl rfl
        have hB1 : b = a ∨ b = b ∨ b = c := Or.inr (Or.inl rfl)
        have hC1 : c = a ∨ c = b ∨ c = c := Or.inr (Or.inr rfl)
        rw [hpart, Finset.prod_insert hna, Finset.prod_insert hnb, Finset.prod_insert hnc,
          if_pos hA1, if_pos hB1, if_pos hC1,
          one_mul, one_mul, one_mul,
          Finset.prod_congr rfl hne_mem, Finset.prod_const,
          Finset.card_erase_of_mem hmem_c, Finset.card_erase_of_mem hmem_b,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
          show T - 1 - 1 - 1 = T - 3 by omega]

/-- Pointwise cardinality: records with fixed values at four distinct
positions. -/
theorem card_eq_at_four (i : Fin M) {a b c d : Fin T}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    Fintype.card {f : Fin T → Fin M // f a = i ∧ f b = i ∧ f c = i ∧ f d = i}
      = M ^ (T - 4) := by
  classical
  have h1 : ∀ f : Fin T → Fin M,
      (f a = i ∧ f b = i ∧ f c = i ∧ f d = i) ↔ ∀ j : Fin T,
        (if j = a ∨ j = b ∨ j = c ∨ j = d then f j = i else True) := by
    intro f
    constructor
    · rintro ⟨ha, hb, hc, hd⟩ j
      by_cases hj : j = a ∨ j = b ∨ j = c ∨ j = d
      · rw [if_pos hj]
        rcases hj with h | h
        · rw [h, ha]
        · rcases h with h | h
          · rw [h, hb]
          · rcases h with h | h
            · rw [h, hc]
            · rw [h, hd]
      · rw [if_neg hj]
        exact trivial
    · intro h
      have ea := h a
      have eb := h b
      have ec := h c
      have ed := h d
      have hA : a = a ∨ a = b ∨ a = c ∨ a = d := Or.inl rfl
      have hB : b = a ∨ b = b ∨ b = c ∨ b = d := Or.inr (Or.inl rfl)
      have hC : c = a ∨ c = b ∨ c = c ∨ c = d := Or.inr (Or.inr (Or.inl rfl))
      have hD : d = a ∨ d = b ∨ d = c ∨ d = d := Or.inr (Or.inr (Or.inr rfl))
      rw [if_pos hA] at ea
      rw [if_pos hB] at eb
      rw [if_pos hC] at ec
      rw [if_pos hD] at ed
      exact ⟨ea, eb, ec, ed⟩
  have hcard : ∀ j : Fin T,
      Fintype.card {x : Fin M //
        (if j = a ∨ j = b ∨ j = c ∨ j = d then x = i else True)}
        = if j = a ∨ j = b ∨ j = c ∨ j = d then 1 else M := by
    intro j
    by_cases hj : j = a ∨ j = b ∨ j = c ∨ j = d
    · rw [if_pos hj]
      have e : {x : Fin M // (if j = a ∨ j = b ∨ j = c ∨ j = d then x = i else True)}
          ≃ {x : Fin M // x = i} := Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e, Fintype.card_subtype_eq]
    · rw [if_neg hj]
      have e : {x : Fin M // (if j = a ∨ j = b ∨ j = c ∨ j = d then x = i else True)}
          ≃ {x : Fin M // True} := Equiv.subtypeEquivProp (by simp [hj])
      rw [Fintype.card_congr e,
        Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))]
      simp
  calc Fintype.card {f : Fin T → Fin M // f a = i ∧ f b = i ∧ f c = i ∧ f d = i}
      = Fintype.card {f : Fin T → Fin M //
          ∀ j, (if j = a ∨ j = b ∨ j = c ∨ j = d then f j = i else True)} :=
        Fintype.card_congr
          (Equiv.subtypeEquivProp (funext fun f => propext (h1 f)))
    _ = Fintype.card (∀ j, {x : Fin M //
          (if j = a ∨ j = b ∨ j = c ∨ j = d then x = i else True)}) :=
        Fintype.card_congr
          (Equiv.subtypePiEquivPi (β := fun _ => Fin M)
            (p := fun (_ : Fin T) (x : Fin M) =>
              if _ = a ∨ _ = b ∨ _ = c ∨ _ = d then x = i else True))
    _ = ∏ j, Fintype.card {x : Fin M //
          (if j = a ∨ j = b ∨ j = c ∨ j = d then x = i else True)} :=
        Fintype.card_pi
    _ = ∏ j, (if j = a ∨ j = b ∨ j = c ∨ j = d then (1 : ℕ) else M) :=
        Finset.prod_congr rfl fun j _ => hcard j
    _ = M ^ (T - 4) := by
        have hmem_b : b ∈ Finset.univ.erase a :=
          Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
        have hmem_c : c ∈ (Finset.univ.erase a).erase b :=
          Finset.mem_erase.mpr ⟨Ne.symm hbc,
            Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩⟩
        have hmem_d : d ∈ ((Finset.univ.erase a).erase b).erase c :=
          Finset.mem_erase.mpr ⟨Ne.symm hcd,
            Finset.mem_erase.mpr ⟨Ne.symm hbd,
              Finset.mem_erase.mpr ⟨Ne.symm had, Finset.mem_univ d⟩⟩⟩
        have hne_mem : ∀ j ∈ (((Finset.univ.erase a).erase b).erase c).erase d,
            (if j = a ∨ j = b ∨ j = c ∨ j = d then (1 : ℕ) else M) = M := by
          intro j hj
          have j4 : j ≠ d := (Finset.mem_erase.mp hj).1
          have hj3 : j ∈ ((Finset.univ.erase a).erase b).erase c :=
            Finset.mem_of_mem_erase hj
          have j3 : j ≠ c := (Finset.mem_erase.mp hj3).1
          have hj2 : j ∈ (Finset.univ.erase a).erase b :=
            Finset.mem_of_mem_erase hj3
          have j2 : j ≠ b := (Finset.mem_erase.mp hj2).1
          have hj1 : j ∈ Finset.univ.erase a := Finset.mem_of_mem_erase hj2
          have j1' : j ≠ a := (Finset.mem_erase.mp hj1).1
          rw [if_neg (by
            rintro (h | h | h | h)
            · exact j1' h
            · exact j2 h
            · exact j3 h
            · exact j4 h)]
        have hpart : (Finset.univ : Finset (Fin T))
            = insert a (insert b (insert c (insert d
                ((((Finset.univ.erase a).erase b).erase c).erase d)))) := by
          have e1 : (Finset.univ : Finset (Fin T)) = insert a (Finset.univ.erase a) :=
            (Finset.insert_erase (Finset.mem_univ a)).symm
          have e2 : Finset.univ.erase a = insert b ((Finset.univ.erase a).erase b) :=
            (Finset.insert_erase hmem_b).symm
          have e3 : (Finset.univ.erase a).erase b
              = insert c (((Finset.univ.erase a).erase b).erase c) :=
            (Finset.insert_erase hmem_c).symm
          have e4 : ((Finset.univ.erase a).erase b).erase c
              = insert d ((((Finset.univ.erase a).erase b).erase c).erase d) :=
            (Finset.insert_erase hmem_d).symm
          conv_lhs => rw [e1]
          conv_lhs => rw [e2]
          conv_lhs => rw [e3]
          conv_lhs => rw [e4]
        have hna : a ∉ insert b (insert c (insert d
                ((((Finset.univ.erase a).erase b).erase c).erase d))) := by
          intro hcon
          rcases Finset.mem_insert.mp hcon with h | h
          · exact hab h
          · rcases Finset.mem_insert.mp h with h | h
            · exact hac h
            · rcases Finset.mem_insert.mp h with h | h
              · exact had h
              · exact (Finset.mem_erase.mp
                  (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                    (Finset.mem_of_mem_erase h)))).1 rfl
        have hnb : b ∉ insert c (insert d
                ((((Finset.univ.erase a).erase b).erase c).erase d)) := by
          intro hcon
          rcases Finset.mem_insert.mp hcon with h | h
          · exact hbc h
          · rcases Finset.mem_insert.mp h with h | h
            · exact hbd h
            · exact (Finset.mem_erase.mp
                (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).2).1 rfl
        have hnc : c ∉ insert d ((((Finset.univ.erase a).erase b).erase c).erase d) := by
          intro hcon
          rcases Finset.mem_insert.mp hcon with h | h
          · exact hcd h
          · exact Finset.notMem_erase c _ (Finset.mem_erase.mp h).2
        have hnd : d ∉ (((Finset.univ.erase a).erase b).erase c).erase d :=
          Finset.notMem_erase d _
        have hA1 : a = a ∨ a = b ∨ a = c ∨ a = d := Or.inl rfl
        have hB1 : b = a ∨ b = b ∨ b = c ∨ b = d := Or.inr (Or.inl rfl)
        have hC1 : c = a ∨ c = b ∨ c = c ∨ c = d := Or.inr (Or.inr (Or.inl rfl))
        have hD1 : d = a ∨ d = b ∨ d = c ∨ d = d := Or.inr (Or.inr (Or.inr rfl))
        rw [hpart, Finset.prod_insert hna, Finset.prod_insert hnb,
          Finset.prod_insert hnc, Finset.prod_insert hnd,
          if_pos hA1, if_pos hB1, if_pos hC1, if_pos hD1,
          one_mul, one_mul, one_mul, one_mul,
          Finset.prod_congr rfl hne_mem, Finset.prod_const,
          Finset.card_erase_of_mem hmem_d, Finset.card_erase_of_mem hmem_c,
          Finset.card_erase_of_mem hmem_b,
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
          show T - 1 - 1 - 1 - 1 = T - 4 by omega]

variable {M T}


/-- Third falling-factorial moment by double counting over
pairwise-distinct position triples. -/
theorem sum_fall3 [_neZeroM : NeZero M] (i : Fin M) :
    ∑ f, ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
        * ((countAt M T f i : ℝ) - 2))
      = (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) * (M : ℝ) ^ (T - 3) := by
  classical
  -- the flat indicator form of the falling factorial
  have hper : ∀ f : Fin T → Fin M,
      ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
          * ((countAt M T f i : ℝ) - 2))
        = ∑ a, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b,
            ((if f a = i then (1 : ℝ) else 0)
              * ((if f b = i then (1 : ℝ) else 0)
                * (if f c = i then (1 : ℝ) else 0))) := by
    intro f
    set F : Finset (Fin T) := Finset.univ.filter (fun t => f t = i) with hF
    -- innermost value on the fiber
    have Wval : ∀ a ∈ F, ∀ b ∈ F.erase a,
        ∑ c ∈ (Finset.univ.erase a).erase b, (if f c = i then (1 : ℝ) else 0)
          = ((F.card : ℕ) : ℝ) - 2 := by
      intro a ha b hb
      rw [← Finset.sum_filter (fun t => f t = i) (fun _ => (1 : ℝ))]
      rw [show ((Finset.univ.erase a).erase b).filter (fun t => f t = i)
          = (F.erase a).erase b from by
        ext x
        simp [Finset.mem_filter, Finset.mem_erase, hF, and_assoc]]
      have h2F : 2 ≤ F.card := by
        have h1 : 0 < (F.erase a).card := Finset.card_pos.mpr ⟨b, hb⟩
        rw [Finset.card_erase_of_mem ha] at h1
        omega
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
        show ((F.card : ℕ) - 1 - 1) = F.card - 2 from by omega,
        Nat.cast_sub h2F]
      norm_num
    -- middle value on the fiber
    have Vval : ∀ a ∈ F,
        ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
          * ∑ c ∈ (Finset.univ.erase a).erase b,
              (if f c = i then (1 : ℝ) else 0))
        = (((F.card : ℕ) : ℝ) - 1) * (((F.card : ℕ) : ℝ) - 2) := by
      intro a ha
      have wrap : ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
          * ∑ c ∈ (Finset.univ.erase a).erase b,
              (if f c = i then (1 : ℝ) else 0))
        = ∑ b ∈ Finset.univ.erase a,
            (if f b = i then ∑ c ∈ (Finset.univ.erase a).erase b,
              (if f c = i then (1 : ℝ) else 0) else 0) :=
        Finset.sum_congr rfl fun b _ => by
          by_cases hb : f b = i
          · rw [if_pos hb, if_pos hb, one_mul]
          · rw [if_neg hb, if_neg hb, zero_mul]
      rw [wrap, ← Finset.sum_filter (fun t => f t = i)
        (fun b => ∑ c ∈ (Finset.univ.erase a).erase b,
          (if f c = i then (1 : ℝ) else 0))]
      rw [show (Finset.univ.erase a).filter (fun t => f t = i) = F.erase a from by
        ext x
        simp [Finset.mem_filter, Finset.mem_erase, hF, and_assoc]]
      rw [Finset.sum_congr rfl fun b hb => Wval a ha b hb,
        Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul,
        Nat.cast_sub (by
          have : 0 < F.card := Finset.card_pos.mpr ⟨a, ha⟩
          omega : 1 ≤ F.card)]
      ring
    -- top conversion and evaluation
    have semi : ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
          * ((countAt M T f i : ℝ) - 2))
        = ∑ a, ((if f a = i then (1 : ℝ) else 0)
          * ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
            * ∑ c ∈ (Finset.univ.erase a).erase b,
                (if f c = i then (1 : ℝ) else 0))) := by
      have hcF : (countAt M T f i : ℝ) = ((F.card : ℕ) : ℝ) := rfl
      have wrapA : ∑ a, ((if f a = i then (1 : ℝ) else 0)
          * ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
            * ∑ c ∈ (Finset.univ.erase a).erase b,
                (if f c = i then (1 : ℝ) else 0)))
        = ∑ a ∈ F, (((F.card : ℕ) : ℝ) - 1) * (((F.card : ℕ) : ℝ) - 2) := by
        have wrap0 : ∀ a : Fin T, ((if f a = i then (1 : ℝ) else 0)
            * ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
              * ∑ c ∈ (Finset.univ.erase a).erase b,
                  (if f c = i then (1 : ℝ) else 0)))
          = if f a = i then
              ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
                * ∑ c ∈ (Finset.univ.erase a).erase b,
                    (if f c = i then (1 : ℝ) else 0))
            else 0 := by
          intro a
          by_cases ha : f a = i
          · rw [if_pos ha, if_pos ha, one_mul]
          · rw [if_neg ha, if_neg ha, zero_mul]
        rw [Finset.sum_congr rfl fun a _ => wrap0 a,
          ← Finset.sum_filter (fun t => f t = i)
            (fun a => ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
              * ∑ c ∈ (Finset.univ.erase a).erase b,
                  (if f c = i then (1 : ℝ) else 0)))]
        rw [Finset.sum_congr rfl fun a ha => Vval a ha,
          Finset.sum_const, nsmul_eq_mul]
      rw [hcF, wrapA, Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    -- flatten the products into the innermost sum
    refine semi.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show ((if f a = i then (1 : ℝ) else 0)
        * ((if f b = i then (1 : ℝ) else 0)
          * ∑ c ∈ (Finset.univ.erase a).erase b,
              (if f c = i then (1 : ℝ) else 0)))
      = ((if f a = i then (1 : ℝ) else 0) * (if f b = i then (1 : ℝ) else 0))
        * ∑ c ∈ (Finset.univ.erase a).erase b,
            (if f c = i then (1 : ℝ) else 0) from by ring] at *
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

  -- swap the record sum to the innermost position
  rw [Finset.sum_congr rfl fun f _ => hper f, Finset.sum_comm,
    Finset.sum_congr rfl fun a _ => Finset.sum_comm,
    Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  -- inner record sum over a fixed distinct triple
  have inner : ∀ (a b c : Fin T), b ∈ Finset.univ.erase a →
      c ∈ (Finset.univ.erase a).erase b →
      ∑ f : Fin T → Fin M, ((if f a = i then (1 : ℝ) else 0)
        * ((if f b = i then (1 : ℝ) else 0)
          * (if f c = i then (1 : ℝ) else 0)))
      = (M : ℝ) ^ (T - 3) := by
    intro a b c hba hcb
    have hba' : b ≠ a := (Finset.mem_erase.mp hba).1
    have hcb' : c ≠ b := (Finset.mem_erase.mp hcb).1
    have hca' : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcb).2).1
    have hprod : ∀ f : Fin T → Fin M,
        ((if f a = i then (1 : ℝ) else 0)
          * ((if f b = i then (1 : ℝ) else 0)
            * (if f c = i then (1 : ℝ) else 0)))
        = if f a = i ∧ f b = i ∧ f c = i then (1 : ℝ) else 0 := by
      intro f
      by_cases h1 : f a = i <;> by_cases h2 : f b = i <;>
        by_cases h3 : f c = i <;> simp [h1, h2, h3]
    have hcard : (((Finset.univ.filter (fun f : Fin T → Fin M =>
          f a = i ∧ f b = i ∧ f c = i)).card : ℕ) : ℝ) = (M : ℝ) ^ (T - 3) := by
      rw [card_filter_eq_subtype,
        card_eq_at_three M T i (Ne.symm hba') (Ne.symm hca') (Ne.symm hcb'),
        Nat.cast_pow]
    rw [Finset.sum_congr rfl fun f _ => hprod f]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
  -- evaluate the outer nested sums over distinct triples
  have outc : ∀ (a b : Fin T), b ∈ Finset.univ.erase a →
      ∑ c ∈ (Finset.univ.erase a).erase b, (M : ℝ) ^ (T - 3)
      = ((T : ℝ) - 2) * (M : ℝ) ^ (T - 3) := by
    intro a b hb
    have hTa : a ∈ Finset.univ := Finset.mem_univ a
    have hb2 : b ∈ Finset.univ.erase a := hb
    have h2T : 2 ≤ T := by
      have hv1 := a.isLt
      have hv2 := b.isLt
      have hne := (Finset.mem_erase.mp hb).1
      omega
    rw [Finset.sum_const, Finset.card_erase_of_mem hb2, Finset.card_erase_of_mem hTa,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((T - 1 - 1 : ℕ)) = T - 2 from by omega,
      Nat.cast_sub h2T]
    norm_num
  have outb : ∀ a : Fin T,
      ∑ b ∈ Finset.univ.erase a, (((T : ℝ) - 2) * (M : ℝ) ^ (T - 3))
      = ((T : ℝ) - 1) * ((T : ℝ) - 2) * (M : ℝ) ^ (T - 3) := by
    intro a
    have h1T : 1 ≤ T := by
      have hv := a.isLt
      omega
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((T - 1 : ℕ)) = T - 1 from by omega,
      Nat.cast_sub h1T]
    ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c hc => by rw [inner a b c hb hc]]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => outc a b hb]
  rw [Finset.sum_congr rfl fun a _ => outb a]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Third raw moment via Stirling inversion:
`n³ = n(n-1)(n-2) + 3n(n-1) + n`, with the second falling-factorial sum
derived from the exact moments of `Moments.lean`. -/
theorem sum_countAt_three [NeZero M] (i : Fin M) :
    ∑ f, (countAt M T f i : ℝ) ^ 3
      = (T : ℝ) * (M : ℝ) ^ (T - 1) + 3 * ((T : ℝ) * ((T : ℝ) - 1)
          * (M : ℝ) ^ (T - 2)) + (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2)
          * (M : ℝ) ^ (T - 3) := by
  classical
  have hfall2 : ∑ f, ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1))
      = (T : ℝ) * ((T : ℝ) - 1) * (M : ℝ) ^ (T - 2) := by
    have hper : ∀ f : Fin T → Fin M,
        ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1))
          = (countAt M T f i : ℝ) ^ 2 - (countAt M T f i : ℝ) := by
      intro f
      ring
    rw [Finset.sum_congr rfl fun f _ => hper f, Finset.sum_sub_distrib,
      sum_countAt_sq M T i, sum_countAt M T i]
    ring
  have hstir : ∀ f : Fin T → Fin M,
      (countAt M T f i : ℝ) ^ 3
        = ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
            * ((countAt M T f i : ℝ) - 2))
          + 3 * ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1))
          + (countAt M T f i : ℝ) := by
    intro f
    ring
  rw [Finset.sum_congr rfl fun f _ => hstir f, Finset.sum_add_distrib,
    Finset.sum_add_distrib, sum_fall3 (M := M) (T := T) i,
    ← Finset.mul_sum, hfall2, sum_countAt M T i]
  ring

/-- Cauchy–Schwarz over an arbitrary finset (the `sum_sq_card_le`
argument with the domain generalized from `univ`). -/
theorem sum_sq_finset_le (s : Finset (Fin T → Fin M)) (X : (Fin T → Fin M) → ℝ) :
    (∑ f ∈ s, X f) ^ 2 ≤ ((s.card : ℕ) : ℝ) * ∑ f ∈ s, X f * X f := by
  have h2 : ∀ f g : Fin T → Fin M,
      X f * X g ≤ (X f * X f + X g * X g) / 2 := fun f g => by
    have hsq : 0 ≤ (X f - X g) ^ 2 := sq_nonneg _
    nlinarith [hsq]
  have hsplit : ∑ f ∈ s, ∑ g ∈ s, (X f * X f + X g * X g) / 2
      = ((∑ f ∈ s, X f * X f) * ((s.card : ℕ) : ℝ)
          + ((s.card : ℕ) : ℝ) * ∑ g ∈ s, X g * X g) / 2 := by
    have e1 : ∀ f : Fin T → Fin M, ∑ g ∈ s, (X f * X f + X g * X g) / 2
        = ((X f * X f) * ((s.card : ℕ) : ℝ) + ∑ g ∈ s, X g * X g) / 2 := by
      intro f
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      ring

    calc ∑ f ∈ s, ∑ g ∈ s, (X f * X f + X g * X g) / 2
        = ∑ f ∈ s, (((X f * X f) * ((s.card : ℕ) : ℝ)
            + ∑ g ∈ s, X g * X g) / 2) :=
          Finset.sum_congr rfl fun f _ => e1 f
      _ = ((∑ f ∈ s, X f * X f) * ((s.card : ℕ) : ℝ)
          + ((s.card : ℕ) : ℝ) * ∑ g ∈ s, X g * X g) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib,
            show ∑ f ∈ s, (X f * X f) * ((s.card : ℕ) : ℝ)
                = (∑ f ∈ s, X f * X f) * ((s.card : ℕ) : ℝ) from by
              rw [Finset.sum_mul],
            show ∑ f ∈ s, ∑ g ∈ s, X g * X g
                = ((s.card : ℕ) : ℝ) * ∑ g ∈ s, X g * X g from by
              rw [Finset.sum_const, nsmul_eq_mul]]
  calc (∑ f ∈ s, X f) ^ 2 = (∑ f ∈ s, X f) * (∑ f ∈ s, X f) := by ring
    _ = ∑ f ∈ s, ∑ g ∈ s, X f * X g := Finset.sum_mul_sum _ _ _ _
    _ ≤ ∑ f ∈ s, ∑ g ∈ s, (X f * X f + X g * X g) / 2 :=
        Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun g _ => h2 f g
    _ = ((∑ f ∈ s, X f * X f) * ((s.card : ℕ) : ℝ)
          + ((s.card : ℕ) : ℝ) * ∑ g ∈ s, X g * X g) / 2 := hsplit
    _ = ((s.card : ℕ) : ℝ) * ∑ f ∈ s, X f * X f := by ring

/-- **Paley–Zygmund for the record law**: a nonnegative random variable
stays above a fixed fraction of its expectation with probability at
least `(1-θ)²(EX)²/E[X²]`. Together with a fourth-moment bound
`E[X⁴] ≤ K·(E[X²])²` this yields anti-concentration; see the module
docstring for the remaining assembly. -/
theorem paley_zygmund_recordProb [NeZero M] {X : (Fin T → Fin M) → ℝ}
    (hX : ∀ f, 0 ≤ X f) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hE2 : 0 < expRecord M T (fun f => X f * X f)) :
    (1 - θ) ^ 2 * (expRecord M T X) ^ 2 / expRecord M T (fun f => X f * X f)
      ≤ recordProb M T {f | θ * expRecord M T X ≤ X f} := by
  classical
  set N : ℝ := (M : ℝ) ^ T with hN
  have hMp : (0 : ℝ) < (M : ℝ) ^ T :=
    pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))) T
  have hNpos : 0 < N := hMp
  set S : Finset (Fin T → Fin M) :=
    Finset.univ.filter (fun f => θ * expRecord M T X ≤ X f) with hS
  have hPS : recordProb M T {f | θ * expRecord M T X ≤ X f}
      = ((S.card : ℕ) : ℝ) / N := by
    have hset : ({f : Fin T → Fin M | θ * expRecord M T X ≤ X f} : Set (Fin T → Fin M))
        = (↑S : Set (Fin T → Fin M)) := by
      ext f
      simp [hS]
    rw [hset, recordProb_eq_card_finset S]
  -- the complement sum is bounded by θ · EX · N
  have hEXnn : 0 ≤ expRecord M T X :=
    div_nonneg (Finset.sum_nonneg fun f _ => hX f) (le_of_lt hNpos)
  have hcompl : ∑ f ∈ Sᶜ, X f ≤ θ * expRecord M T X * N := by
    have hpt : ∀ f ∈ Sᶜ, X f ≤ θ * expRecord M T X := by
      intro f hf
      have hmem : f ∉ S := by simpa [hS] using hf
      by_contra hcon
      have hle : θ * expRecord M T X ≤ X f := (not_le.mp hcon).le
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hle⟩)
    calc ∑ f ∈ Sᶜ, X f ≤ ∑ f ∈ Sᶜ, θ * expRecord M T X :=
          Finset.sum_le_sum fun f hf => hpt f hf
      _ = ((Sᶜ.card : ℕ) : ℝ) * (θ * expRecord M T X) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (θ * expRecord M T X) := by
          have hcard : ((Sᶜ.card : ℕ) : ℝ) ≤ N := by
            have h1 : (Sᶜ.card : ℕ) ≤ Fintype.card (Fin T → Fin M) :=
              Finset.card_le_card (Finset.subset_univ _)
            rw [card_recordSpace M T] at h1
            rw [hN]
            exact_mod_cast h1
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hθ0 hEXnn)
      _ = θ * expRecord M T X * N := by ring
  have hone : (1 - θ) * expRecord M T X * N ≤ ∑ f ∈ S, X f := by
    have hEXN : expRecord M T X * N = ∑ f : Fin T → Fin M, X f := by
      unfold expRecord
      rw [hN]
      field_simp
    have hc2 : ∑ f ∈ Sᶜ, X f ≤ θ * (∑ f : Fin T → Fin M, X f) := by
      have h1 := hcompl
      rw [show θ * expRecord M T X * N = θ * (expRecord M T X * N) from by ring,
        hEXN] at h1
      exact h1
    have huniv : (∑ f ∈ S, X f) + (∑ f ∈ Sᶜ, X f)
        = ∑ f : Fin T → Fin M, X f := by
      rw [← Finset.sum_union
          (Finset.subset_compl_iff_disjoint_right.mp (by simp)),
        Finset.union_compl]
    rw [show (1 - θ) * expRecord M T X * N = (1 - θ) * (expRecord M T X * N) from by
        ring, hEXN]
    have hexp : (1 - θ) * (∑ f : Fin T → Fin M, X f)
        = (∑ f : Fin T → Fin M, X f) - θ * (∑ f : Fin T → Fin M, X f) := by ring
    linarith
  -- Cauchy–Schwarz over S
  have hcs := sum_sq_finset_le S X
  have hLnn : (0 : ℝ) ≤ (1 - θ) * expRecord M T X * N := by
    have h1 : (0 : ℝ) ≤ 1 - θ := by linarith
    exact mul_nonneg (mul_nonneg h1 hEXnn) (le_of_lt hNpos)
  have hBnn : (0 : ℝ) ≤ ∑ f ∈ S, X f := by nlinarith [hone, hLnn]
  have hsq : ((1 - θ) * expRecord M T X * N) ^ 2
      ≤ ((S.card : ℕ) : ℝ) * ∑ f ∈ S, X f * X f := by
    calc ((1 - θ) * expRecord M T X * N) ^ 2
        = ((1 - θ) * expRecord M T X * N) * ((1 - θ) * expRecord M T X * N) := by
          ring
      _ ≤ (∑ f ∈ S, X f) * (∑ f ∈ S, X f) := mul_le_mul hone hone hLnn hBnn
      _ = (∑ f ∈ S, X f) ^ 2 := by ring
      _ ≤ ((S.card : ℕ) : ℝ) * ∑ f ∈ S, X f * X f := hcs
  -- the S-sum of squares is at most the full expectation
  have hE2N : expRecord M T (fun f => X f * X f) * N
      = ∑ f : Fin T → Fin M, X f * X f := by
    unfold expRecord
    rw [hN]
    field_simp
  have hSle : ((S.card : ℕ) : ℝ) * ∑ f ∈ S, X f * X f
      ≤ ((S.card : ℕ) : ℝ) * (expRecord M T (fun f => X f * X f) * N) := by
    have hsub : (∑ f ∈ S, X f * X f) ≤ ∑ f : Fin T → Fin M, X f * X f := by
      have hfull := Finset.sum_add_sum_compl S (fun f => X f * X f)
      have hcnn : (0 : ℝ) ≤ ∑ f ∈ Sᶜ, X f * X f :=
        Finset.sum_nonneg fun f _ => mul_nonneg (hX f) (hX f)
      linarith
    rw [hE2N]
    exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
  -- combine
  have hchain : ((1 - θ) * expRecord M T X * N) ^ 2
      ≤ ((S.card : ℕ) : ℝ) * (expRecord M T (fun f => X f * X f) * N) :=
    le_trans hsq hSle
  rw [hPS, div_le_div_iff₀ hE2 hNpos]
  nlinarith [hchain, hNpos]

/-- Fourth falling-factorial moment by double counting over
pairwise-distinct position quadruples. -/
theorem sum_fall4 [_neZeroM : NeZero M] (i : Fin M) :
    ∑ f, ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
        * ((countAt M T f i : ℝ) - 2) * ((countAt M T f i : ℝ) - 3))
      = (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2) * ((T : ℝ) - 3) * (M : ℝ) ^ (T - 4) := by
  classical
  -- the flat indicator form of the falling factorial
  have hper : ∀ f : Fin T → Fin M,
      ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
          * ((countAt M T f i : ℝ) - 2) * ((countAt M T f i : ℝ) - 3))
        = ∑ a, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b,
            ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
              ((if f a = i then (1 : ℝ) else 0)
                * ((if f b = i then (1 : ℝ) else 0)
                  * ((if f c = i then (1 : ℝ) else 0)
                    * (if f d = i then (1 : ℝ) else 0)))) := by
    intro f
    set F : Finset (Fin T) := Finset.univ.filter (fun t => f t = i) with hF
    -- innermost value on the fiber
    have W4 : ∀ a ∈ F, ∀ b ∈ F.erase a, ∀ c ∈ (F.erase a).erase b,
        ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, (if f d = i then (1 : ℝ) else 0)
          = ((F.card : ℕ) : ℝ) - 3 := by
      intro a ha b hb c hc
      rw [← Finset.sum_filter (fun t => f t = i) (fun _ => (1 : ℝ))]
      rw [show (((Finset.univ.erase a).erase b).erase c).filter (fun t => f t = i)
          = ((F.erase a).erase b).erase c from by
        ext x
        simp [Finset.mem_filter, Finset.mem_erase, hF, and_assoc]]
      have h3F : 3 ≤ F.card := by
        have h1 : 0 < ((F.erase a).erase b).card := Finset.card_pos.mpr ⟨c, hc⟩
        rw [Finset.card_erase_of_mem hb] at h1
        rw [Finset.card_erase_of_mem ha] at h1
        omega
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hc,
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
        show ((F.card : ℕ) - 1 - 1 - 1) = F.card - 3 from by omega,
        Nat.cast_sub h3F]
      norm_num
    -- third level on the fiber
    have W3 : ∀ a ∈ F, ∀ b ∈ F.erase a,
        ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
          * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
              (if f d = i then (1 : ℝ) else 0))
        = (((F.card : ℕ) : ℝ) - 2) * (((F.card : ℕ) : ℝ) - 3) := by
      intro a ha b hb
      have wrap : ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
          * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
              (if f d = i then (1 : ℝ) else 0))
        = ∑ c ∈ (Finset.univ.erase a).erase b,
            (if f c = i then ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
              (if f d = i then (1 : ℝ) else 0) else 0) :=
        Finset.sum_congr rfl fun c _ => by
          by_cases hc : f c = i
          · rw [if_pos hc, if_pos hc, one_mul]
          · rw [if_neg hc, if_neg hc, zero_mul]
      rw [wrap, ← Finset.sum_filter (fun t => f t = i)
        (fun c => ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
          (if f d = i then (1 : ℝ) else 0))]
      rw [show ((Finset.univ.erase a).erase b).filter (fun t => f t = i)
          = (F.erase a).erase b from by
        ext x
        simp [Finset.mem_filter, Finset.mem_erase, hF, and_assoc]]
      rw [Finset.sum_congr rfl fun c hc => W4 a ha b hb c hc,
        Finset.sum_const, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha,
        nsmul_eq_mul,
        show ((F.card : ℕ) - 1 - 1) = F.card - 2 from by omega,
        Nat.cast_sub (by
          have h2 : 0 < (F.erase a).card := Finset.card_pos.mpr ⟨b, hb⟩
          rw [Finset.card_erase_of_mem ha] at h2
          omega : 2 ≤ F.card)]
      ring
    -- second level on the fiber
    have W2 : ∀ a ∈ F,
        ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
          * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
            * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                (if f d = i then (1 : ℝ) else 0)))
        = (((F.card : ℕ) : ℝ) - 1) * (((F.card : ℕ) : ℝ) - 2)
            * (((F.card : ℕ) : ℝ) - 3) := by
      intro a ha
      have wrap : ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
          * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
            * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                (if f d = i then (1 : ℝ) else 0)))
        = ∑ b ∈ Finset.univ.erase a,
            (if f b = i then ∑ c ∈ (Finset.univ.erase a).erase b,
              ((if f c = i then (1 : ℝ) else 0)
                * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                    (if f d = i then (1 : ℝ) else 0)) else 0) :=
        Finset.sum_congr rfl fun b _ => by
          by_cases hb : f b = i
          · rw [if_pos hb, if_pos hb, one_mul]
          · rw [if_neg hb, if_neg hb, zero_mul]
      rw [wrap, ← Finset.sum_filter (fun t => f t = i)
        (fun b => ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
            * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                (if f d = i then (1 : ℝ) else 0)))]
      rw [show (Finset.univ.erase a).filter (fun t => f t = i) = F.erase a from by
        ext x
        simp [Finset.mem_filter, Finset.mem_erase, hF, and_assoc]]
      rw [Finset.sum_congr rfl fun b hb => W3 a ha b hb,
        Finset.sum_const, Finset.card_erase_of_mem ha, nsmul_eq_mul,
        Nat.cast_sub (by
          have h1 : 0 < F.card := Finset.card_pos.mpr ⟨a, ha⟩
          omega : 1 ≤ F.card)]
      ring
    -- top conversion and evaluation
    have semi : ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
          * ((countAt M T f i : ℝ) - 2) * ((countAt M T f i : ℝ) - 3))
        = ∑ a, ((if f a = i then (1 : ℝ) else 0)
          * ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
            * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
              * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                  (if f d = i then (1 : ℝ) else 0)))) := by
      have hcF : (countAt M T f i : ℝ) = ((F.card : ℕ) : ℝ) := rfl
      have wrapA : ∑ a, ((if f a = i then (1 : ℝ) else 0)
          * ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
            * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
              * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                  (if f d = i then (1 : ℝ) else 0))))
        = ∑ a ∈ F, (((F.card : ℕ) : ℝ) - 1) * (((F.card : ℕ) : ℝ) - 2)
            * (((F.card : ℕ) : ℝ) - 3) := by
        have wrap0 : ∀ a : Fin T, ((if f a = i then (1 : ℝ) else 0)
            * ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
              * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
                * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                    (if f d = i then (1 : ℝ) else 0))))
          = if f a = i then
              ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
                * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
                  * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                      (if f d = i then (1 : ℝ) else 0)))
            else 0 := by
          intro a
          by_cases ha : f a = i
          · rw [if_pos ha, if_pos ha, one_mul]
          · rw [if_neg ha, if_neg ha, zero_mul]
        rw [Finset.sum_congr rfl fun a _ => wrap0 a,
          ← Finset.sum_filter (fun t => f t = i)
            (fun a => ∑ b ∈ Finset.univ.erase a, ((if f b = i then (1 : ℝ) else 0)
              * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
                * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                    (if f d = i then (1 : ℝ) else 0))))]
        rw [Finset.sum_congr rfl fun a ha => W2 a ha,
          Finset.sum_const, nsmul_eq_mul]
      rw [hcF, wrapA, Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    -- flatten the products into the innermost sum
    refine semi.trans ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show ((if f a = i then (1 : ℝ) else 0)
        * ((if f b = i then (1 : ℝ) else 0)
          * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
            * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
                (if f d = i then (1 : ℝ) else 0))))
      = ((if f a = i then (1 : ℝ) else 0) * (if f b = i then (1 : ℝ) else 0))
        * ∑ c ∈ (Finset.univ.erase a).erase b, ((if f c = i then (1 : ℝ) else 0)
          * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
              (if f d = i then (1 : ℝ) else 0)) from by ring] at *
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show (((if f a = i then (1 : ℝ) else 0) * (if f b = i then (1 : ℝ) else 0))
        * ((if f c = i then (1 : ℝ) else 0)
          * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
              (if f d = i then (1 : ℝ) else 0)))
      = ((if f a = i then (1 : ℝ) else 0) * ((if f b = i then (1 : ℝ) else 0)
        * (if f c = i then (1 : ℝ) else 0)))
        * ∑ d ∈ ((Finset.univ.erase a).erase b).erase c,
            (if f d = i then (1 : ℝ) else 0) from by ring] at *
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring

  -- swap the record sum to the innermost position
  rw [Finset.sum_congr rfl fun f _ => hper f, Finset.sum_comm,
    Finset.sum_congr rfl fun a _ => Finset.sum_comm,
    Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_comm,
    Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_comm]
  -- inner record sum over a fixed distinct quadruple
  have inner : ∀ (a b c d : Fin T), b ∈ Finset.univ.erase a →
      c ∈ (Finset.univ.erase a).erase b →
      d ∈ ((Finset.univ.erase a).erase b).erase c →
      ∑ f : Fin T → Fin M, ((if f a = i then (1 : ℝ) else 0)
        * ((if f b = i then (1 : ℝ) else 0)
          * ((if f c = i then (1 : ℝ) else 0)
            * (if f d = i then (1 : ℝ) else 0))))
      = (M : ℝ) ^ (T - 4) := by
    intro a b c d hba hcb hdc
    have hba' : b ≠ a := (Finset.mem_erase.mp hba).1
    have hcb' : c ≠ b := (Finset.mem_erase.mp hcb).1
    have hca' : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hcb).2).1
    have hdb' : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hdc).2).1
    have hda' : d ≠ a :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hdc).2).2).1
    have hdc' : d ≠ c := (Finset.mem_erase.mp hdc).1
    have hprod : ∀ f : Fin T → Fin M,
        ((if f a = i then (1 : ℝ) else 0)
          * ((if f b = i then (1 : ℝ) else 0)
            * ((if f c = i then (1 : ℝ) else 0)
              * (if f d = i then (1 : ℝ) else 0))))
        = if f a = i ∧ f b = i ∧ f c = i ∧ f d = i then (1 : ℝ) else 0 := by
      intro f
      by_cases h1 : f a = i <;> by_cases h2 : f b = i <;>
        by_cases h3 : f c = i <;> by_cases h4 : f d = i <;> simp [h1, h2, h3, h4]
    have hcard : (((Finset.univ.filter (fun f : Fin T → Fin M =>
          f a = i ∧ f b = i ∧ f c = i ∧ f d = i)).card : ℕ) : ℝ)
        = (M : ℝ) ^ (T - 4) := by
      rw [card_filter_eq_subtype,
        card_eq_at_four M T i (Ne.symm hba') (Ne.symm hca') (Ne.symm hda')
          (Ne.symm hcb') (Ne.symm hdb') (Ne.symm hdc'),
        Nat.cast_pow]
    rw [Finset.sum_congr rfl fun f _ => hprod f]
    rw [← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
  -- evaluate the outer nested sums over distinct quadruples
  have outd : ∀ (a b c : Fin T), b ∈ Finset.univ.erase a →
      c ∈ (Finset.univ.erase a).erase b →
      ∑ d ∈ ((Finset.univ.erase a).erase b).erase c, (M : ℝ) ^ (T - 4)
      = ((T : ℝ) - 3) * (M : ℝ) ^ (T - 4) := by
    intro a b c hb hc
    have h3T : 3 ≤ T := by
      have hv1 := a.isLt
      have hv2 := b.isLt
      have hv3 := c.isLt
      have hne1 := (Finset.mem_erase.mp hb).1
      have hne2 := (Finset.mem_erase.mp hc).1
      have hne3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      omega
    rw [Finset.sum_const, Finset.card_erase_of_mem hc,
      Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((T - 1 - 1 - 1 : ℕ)) = T - 3 from by omega,
      Nat.cast_sub h3T]
    norm_num
  have outc : ∀ (a b : Fin T), b ∈ Finset.univ.erase a →
      ∑ c ∈ (Finset.univ.erase a).erase b, ((T : ℝ) - 3) * (M : ℝ) ^ (T - 4)
      = ((T : ℝ) - 2) * ((T : ℝ) - 3) * (M : ℝ) ^ (T - 4) := by
    intro a b hb
    have h2T : 2 ≤ T := by
      have hv1 := a.isLt
      have hv2 := b.isLt
      have hne := (Finset.mem_erase.mp hb).1
      omega
    rw [Finset.sum_const, Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((T - 1 - 1 : ℕ)) = T - 2 from by omega,
      Nat.cast_sub h2T]
    ring
  have outb : ∀ a : Fin T,
      ∑ b ∈ Finset.univ.erase a, ((T : ℝ) - 2) * ((T : ℝ) - 3) * (M : ℝ) ^ (T - 4)
      = ((T : ℝ) - 1) * ((T : ℝ) - 2) * ((T : ℝ) - 3) * (M : ℝ) ^ (T - 4) := by
    intro a
    have h1T : 1 ≤ T := by
      have hv := a.isLt
      omega
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show ((T - 1 : ℕ)) = T - 1 from by omega,
      Nat.cast_sub h1T]
    ring
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
    Finset.sum_congr rfl fun c hc =>
      Finset.sum_congr rfl fun d hd => by rw [inner a b c d hb hc hd],
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
      Finset.sum_congr rfl fun c hc => outd a b c hb hc,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => outc a b hb,
    Finset.sum_congr rfl fun a _ => outb a]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Fourth raw moment via Stirling inversion:
`n⁴ = n(n-1)(n-2)(n-3) + 6n(n-1)(n-2) + 7n(n-1) + n`. -/
theorem sum_countAt_four [NeZero M] (i : Fin M) :
    ∑ f, (countAt M T f i : ℝ) ^ 4
      = (T : ℝ) * (M : ℝ) ^ (T - 1) + 7 * ((T : ℝ) * ((T : ℝ) - 1)
          * (M : ℝ) ^ (T - 2)) + 6 * ((T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2)
          * (M : ℝ) ^ (T - 3)) + (T : ℝ) * ((T : ℝ) - 1) * ((T : ℝ) - 2)
          * ((T : ℝ) - 3) * (M : ℝ) ^ (T - 4) := by
  classical
  have hfall2 : ∑ f, ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1))
      = (T : ℝ) * ((T : ℝ) - 1) * (M : ℝ) ^ (T - 2) := by
    have hper : ∀ f : Fin T → Fin M,
        ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1))
          = (countAt M T f i : ℝ) ^ 2 - (countAt M T f i : ℝ) := by
      intro f
      ring
    rw [Finset.sum_congr rfl fun f _ => hper f, Finset.sum_sub_distrib,
      sum_countAt_sq M T i, sum_countAt M T i]
    ring
  have hstir : ∀ f : Fin T → Fin M,
      (countAt M T f i : ℝ) ^ 4
        = ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
            * ((countAt M T f i : ℝ) - 2) * ((countAt M T f i : ℝ) - 3))
          + 6 * ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1)
            * ((countAt M T f i : ℝ) - 2))
          + 7 * ((countAt M T f i : ℝ) * ((countAt M T f i : ℝ) - 1))
          + (countAt M T f i : ℝ) := by
    intro f
    ring
  rw [Finset.sum_congr rfl fun f _ => hstir f, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fall4 (M := M) (T := T) i, sum_fall3 (M := M) (T := T) i, hfall2,
    sum_countAt M T i]
  ring

/-- Fourth central moment bound (frequency scale):
`E[(p̂_i - 1/M)^4] ≤ 4 · (E[(p̂_i - 1/M)^2])^2` for `2 ≤ M ≤ T`.
Together with `paley_zygmund_recordProb` this is the last analytic
input for the tightness theorem `exp_l1_ge`. -/
theorem exp_fourth_dev_le [NeZero M] [NeZero T] (i : Fin M)
    (hM2 : 2 ≤ M) (hTM : M ≤ T) :
    expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 4)
      ≤ 4 * (expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)) ^ 2 := by
  classical
  have hMn : (0 : ℕ) < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hTn : (0 : ℕ) < T := Nat.pos_of_ne_zero (NeZero.ne T)
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMn
  have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTn
  have hM2' : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hTM' : (M : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTM
  -- pointwise frequency/count scaling
  have hδ : ∀ f : Fin T → Fin M,
      (countAt M T f i / (T : ℝ) - 1 / (M : ℝ))
        = ((countAt M T f i : ℝ) - (T : ℝ) / (M : ℝ)) / (T : ℝ) := by
    intro f
    field_simp
  have hsum4 : ∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 4
      = (∑ f, ((countAt M T f i : ℝ) - (T : ℝ) / (M : ℝ)) ^ 4) / (T : ℝ) ^ 4 := by
    rw [Finset.sum_congr rfl fun f _ => by rw [hδ f, div_pow], ← Finset.sum_div]
  -- binomial expansion of the count-scale fourth central moment
  have hS4 : ∑ f, ((countAt M T f i : ℝ) - (T : ℝ) / (M : ℝ)) ^ 4
      = (∑ f, (countAt M T f i : ℝ) ^ 4)
        - 4 * ((T : ℝ) / (M : ℝ)) * (∑ f, (countAt M T f i : ℝ) ^ 3)
        + 6 * ((T : ℝ) / (M : ℝ)) ^ 2 * (∑ f, (countAt M T f i : ℝ) ^ 2)
        - 4 * ((T : ℝ) / (M : ℝ)) ^ 3 * (∑ f, (countAt M T f i : ℝ))
        + ((M : ℝ) ^ T) * ((T : ℝ) / (M : ℝ)) ^ 4 := by
    have hpt : ∀ f : Fin T → Fin M,
        ((countAt M T f i : ℝ) - (T : ℝ) / (M : ℝ)) ^ 4
          = (countAt M T f i : ℝ) ^ 4
            - 4 * ((T : ℝ) / (M : ℝ)) * (countAt M T f i : ℝ) ^ 3
            + 6 * ((T : ℝ) / (M : ℝ)) ^ 2 * (countAt M T f i : ℝ) ^ 2
            - 4 * ((T : ℝ) / (M : ℝ)) ^ 3 * (countAt M T f i : ℝ)
            + ((T : ℝ) / (M : ℝ)) ^ 4 := by
      intro f
      ring
    have hconst : ∑ f : Fin T → Fin M, ((T : ℝ) / (M : ℝ)) ^ 4
        = ((M : ℝ) ^ T) * ((T : ℝ) / (M : ℝ)) ^ 4 := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_recordSpace,
        Nat.cast_pow]
    rw [Finset.sum_congr rfl fun f _ => hpt f, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hconst]
  -- substitute the raw moments and the exact second moment
  rw [exp_sq_dev_eq M T i]
  unfold expRecord
  rw [hsum4, hS4, sum_countAt_four (M := M) (T := T) i,
    sum_countAt_three (M := M) (T := T) i, sum_countAt_sq M T i, sum_countAt M T i]
  rcases Nat.lt_or_ge T 4 with hT4 | hT4
  · -- T < 4 with 2 ≤ M ≤ T: only (M,T) ∈ {(2,2),(2,3),(3,3)} survive
    rcases Nat.lt_or_ge T 3 with hT3b | hT3b
    · -- T < 3, so T = 2 and M = 2
      have hTv : T = 2 := by omega
      subst hTv
      have hMv : M = 2 := by omega
      subst hMv
      norm_num
    · -- 3 ≤ T < 4, so T = 3 and M ∈ {2,3}
      have hTv : T = 3 := by omega
      subst hTv
      rcases Nat.lt_or_ge M 3 with hM3b | hM3b
      · have hMv : M = 2 := by omega
        subst hMv
        norm_num
      · have hMv : M = 3 := by omega
        subst hMv
        norm_num
  · -- T ≥ 4: shift powers to the common denominator
    have hp4 : (M : ℝ) ^ T = (M : ℝ) ^ (T - 4) * (M : ℝ) ^ 4 := by
      have hT4' : T = (T - 4) + 4 := by omega
      conv_lhs => rw [hT4']
      rw [pow_add]
    have q4 : (M : ℝ) ^ (T - 4) = (M : ℝ) ^ T / (M : ℝ) ^ 4 := by
      rw [hp4]; field_simp
    have hp3 : (M : ℝ) ^ T = (M : ℝ) ^ (T - 3) * (M : ℝ) ^ 3 := by
      have hT3' : T = (T - 3) + 3 := by omega
      conv_lhs => rw [hT3']
      rw [pow_add]
    have q3 : (M : ℝ) ^ (T - 3) = (M : ℝ) ^ T / (M : ℝ) ^ 3 := by
      rw [hp3]; field_simp
    have hp2 : (M : ℝ) ^ T = (M : ℝ) ^ (T - 2) * (M : ℝ) ^ 2 := by
      have hT2' : T = (T - 2) + 2 := by omega
      conv_lhs => rw [hT2']
      rw [pow_add, pow_two]
    have q2 : (M : ℝ) ^ (T - 2) = (M : ℝ) ^ T / (M : ℝ) ^ 2 := by
      rw [hp2]; field_simp
    have hp1 : (M : ℝ) ^ T = (M : ℝ) ^ (T - 1) * (M : ℝ) := by
      have hT1' : T = (T - 1) + 1 := by omega
      conv_lhs => rw [hT1']
      rw [pow_add, pow_one]
    have q1 : (M : ℝ) ^ (T - 1) = (M : ℝ) ^ T / (M : ℝ) := by
      rw [hp1]; field_simp
    have hcm : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : (1 : ℕ) ≤ M)
    rw [q1, q2, q3, q4, hcm]
    -- polynomial comparison
    have key : (M : ℝ) ^ 3 + (3 * (T : ℝ) - 7) * (M : ℝ) ^ 2
          - 6 * ((T : ℝ) - 2) * (M : ℝ) + 3 * ((T : ℝ) - 2)
        = 4 * (T : ℝ) * ((M : ℝ) - 1) ^ 2
          - ((T : ℝ) - (M : ℝ)) * ((M : ℝ) - 1) ^ 2
          - (5 * (M : ℝ) - 6) * ((M : ℝ) - 1) := by
      ring
    have ha : (0 : ℝ) ≤ ((T : ℝ) - (M : ℝ)) * ((M : ℝ) - 1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hb : (0 : ℝ) ≤ (5 * (M : ℝ) - 6) * ((M : ℝ) - 1) := by
      apply mul_nonneg _ (by linarith)
      linarith
    field_simp
    nlinarith [key, ha, hb, le_of_lt hT]
/-- **Matching lower bound (anti-concentration)**: for `2 ≤ M ≤ T` the
expected ℓ₁ error of the empirical estimator is at least
`(1 / (16 √2)) · √((M-1)/T)`. Combined with `exp_l1_le` (`≤ √((M-1)/T)`)
this shows the ℓ₁ scale of Theorem A is tight up to the absolute
constant `16 √2` — the quadratic-risk sample scale is not an artifact of
Cauchy–Schwarz. Route: fourth-moment bound + Paley–Zygmund. -/
theorem exp_l1_ge (hM2 : 2 ≤ M) (hTM : M ≤ T) :
    (1 / (16 * Real.sqrt 2)) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
      ≤ expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
  haveI : NeZero M := ⟨by omega⟩
  haveI : NeZero T := ⟨by omega⟩
  have hMn : (0 : ℕ) < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hTn : (0 : ℕ) < T := Nat.pos_of_ne_zero (NeZero.ne T)
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMn
  have hT : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTn
  have hN : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hM T
  have hnum : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (0 : ℕ) < M - 1)
  set D2 : ℝ := ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) with hD2def
  have hD2pos : 0 < D2 := by
    rw [hD2def]
    exact div_pos hnum (mul_pos (pow_pos hM 2) hT)
  -- per-coordinate lower bound via Paley–Zygmund
  have hcoord : ∀ i : Fin M,
      Real.sqrt (D2 / 2) / 16
        ≤ expRecord M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
    intro i
    have hX : ∀ f : Fin T → Fin M,
        0 ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := fun f => sq_nonneg _
    have hD2eq : expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)
        = D2 := exp_sq_dev_eq M T i
    -- E[X²] > 0 via Cauchy–Schwarz on the record space
    have hE4pos : 0 < expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
          * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) := by
      have hCS : D2 ^ 2 ≤ expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
          * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) := by
        rw [← hD2eq]
        unfold expRecord
        have hCS0 := sum_sq_card_le M T
          (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)
        rw [card_recordSpace, Nat.cast_pow] at hCS0
        have hN2 : (0 : ℝ) < ((M : ℝ) ^ T) ^ 2 := by nlinarith [hN]
        rw [div_pow, div_le_div_iff₀ hN2 hN]
        calc (∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) ^ 2 * (M : ℝ) ^ T
            ≤ ((M : ℝ) ^ T * ∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
                * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) * (M : ℝ) ^ T :=
              mul_le_mul_of_nonneg_right hCS0 (le_of_lt hN)
          _ = (∑ f, (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
                * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) * ((M : ℝ) ^ T) ^ 2 := by
              ring
      have hD2sq : (0 : ℝ) < D2 ^ 2 := sq_pos_of_ne_zero (ne_of_gt hD2pos)
      linarith [hCS, hD2sq]
    -- the fourth-moment bound turns the PZ denominator into a constant
    have hE4le : expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
          * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) ≤ 4 * D2 ^ 2 := by
      have heq : (fun f : Fin T → Fin M => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
          * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)
        = fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 4 :=
        funext fun f => by ring
      rw [heq]
      have h4 := exp_fourth_dev_le i hM2 hTM
      rw [hD2eq] at h4
      exact h4
    -- Paley–Zygmund at θ = 1/2
    have hPZ := paley_zygmund_recordProb hX (θ := 1 / 2)
      (by norm_num) (by norm_num) hE4pos
    rw [hD2eq] at hPZ
    have hP : (1 / 16 : ℝ) ≤ recordProb M T
        {f : Fin T → Fin M | (1 / 2) * D2
          ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2} := by
      have hPZ' : (1 / 4 : ℝ) * D2 ^ 2
          / expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
            * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)
        ≤ recordProb M T {f : Fin T → Fin M | (1 / 2) * D2
          ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2} := by
        have h := hPZ
        rw [show (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 from by norm_num] at h
        exact h
      have h4 : (1 / 16 : ℝ) ≤ (1 / 4 : ℝ) * D2 ^ 2
          / expRecord M T (fun f => (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
            * (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) := by
        rw [le_div_iff₀ hE4pos]
        linarith [hE4le]
      linarith [hPZ', h4]
    -- counting: E|δ| ≥ t · P(A) with t = √(D2/2)
    set SA : Finset (Fin T → Fin M) :=
      Finset.univ.filter (fun f => (1 / 2) * D2
        ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) with hSA
    have hPSA : recordProb M T {f : Fin T → Fin M | (1 / 2) * D2
        ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2}
        = ((SA.card : ℕ) : ℝ) / (M : ℝ) ^ T := by
      have hset : ({f : Fin T → Fin M | (1 / 2) * D2
          ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2} : Set (Fin T → Fin M))
          = (↑SA : Set (Fin T → Fin M)) := by
        ext f
        simp [hSA]
      rw [hset, recordProb_eq_card_finset SA]
    have hpt : ∀ f ∈ SA, Real.sqrt (D2 / 2)
        ≤ |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := by
      intro f hf
      have hmem : (1 / 2) * D2
          ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
        simpa [hSA] using hf
      have hconv : Real.sqrt ((countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)
          = |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| :=
        Real.sqrt_sq_eq_abs _
      have hmem' : D2 / 2
          ≤ (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
        rw [show D2 / 2 = (1 / 2) * D2 from by ring]
        exact hmem
      have hsq := Real.sqrt_le_sqrt hmem'
      rwa [hconv] at hsq
    have hcount : Real.sqrt (D2 / 2) * ((SA.card : ℕ) : ℝ)
        ≤ ∑ f ∈ SA, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := by
      calc Real.sqrt (D2 / 2) * ((SA.card : ℕ) : ℝ)
          = ∑ f ∈ SA, Real.sqrt (D2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ ∑ f ∈ SA, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| :=
            Finset.sum_le_sum fun f hf => hpt f hf
    have huniv : (∑ f ∈ SA, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
        ≤ ∑ f, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := by
      have hfull := Finset.sum_add_sum_compl SA
        (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      have hcnn : (0 : ℝ) ≤ ∑ f ∈ SAᶜ, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| :=
        Finset.sum_nonneg fun f _ => abs_nonneg _
      linarith
    rw [hPSA] at hP
    unfold expRecord
    rw [le_div_iff₀ hN]
    have hkey : (1 / 16 : ℝ) * (M : ℝ) ^ T ≤ ((SA.card : ℕ) : ℝ) := by
      rwa [le_div_iff₀ hN] at hP
    calc Real.sqrt (D2 / 2) / 16 * (M : ℝ) ^ T
        = Real.sqrt (D2 / 2) * ((1 / 16) * (M : ℝ) ^ T) := by ring
      _ ≤ Real.sqrt (D2 / 2) * ((SA.card : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hkey (Real.sqrt_nonneg _)
      _ ≤ ∑ f, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := by
          calc Real.sqrt (D2 / 2) * ((SA.card : ℕ) : ℝ)
              ≤ ∑ f ∈ SA, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := hcount
            _ ≤ ∑ f, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| := huniv
  -- linearize the coordinate sum
  have hlin : expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      = ∑ i, expRecord M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
    unfold expRecord
    rw [Finset.sum_comm, Finset.sum_div]
  -- the constant identity: M · (√(D2/2)/16) = √((M-1)/T)/(16√2)
  have hfin : (M : ℝ) * (Real.sqrt (D2 / 2) / 16)
      = (1 / (16 * Real.sqrt 2)) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
    have hL : (0 : ℝ) ≤ (M : ℝ) * (Real.sqrt (D2 / 2) / 16) :=
      mul_nonneg (le_of_lt hM) (div_nonneg (Real.sqrt_nonneg _) (by norm_num))
    have hRpos : (0 : ℝ) < (1 / (16 * Real.sqrt 2))
        * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
      apply mul_pos _ (Real.sqrt_pos.mpr (div_pos hnum hT))
      apply div_pos (by norm_num)
        (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    have e : ((M : ℝ) * (Real.sqrt (D2 / 2) / 16)) ^ 2
        = ((1 / (16 * Real.sqrt 2))
            * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))) ^ 2 := by
      have hL2 : ((M : ℝ) * (Real.sqrt (D2 / 2) / 16)) ^ 2
          = ((M - 1 : ℕ) : ℝ) / (512 * (T : ℝ)) := by
        rw [mul_pow, div_pow,
          Real.sq_sqrt (div_nonneg hD2pos.le (by norm_num)), hD2def]
        field_simp
        ring
      have hR2 : ((1 / (16 * Real.sqrt 2))
          * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))) ^ 2
          = ((M - 1 : ℕ) : ℝ) / (512 * (T : ℝ)) := by
        rw [mul_pow, div_pow, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (le_of_lt hT))]
        field_simp
        ring
      rw [hL2, hR2]
    have h4 : ((M : ℝ) * (Real.sqrt (D2 / 2) / 16)
          - (1 / (16 * Real.sqrt 2))
            * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)))
        * ((M : ℝ) * (Real.sqrt (D2 / 2) / 16)
          + (1 / (16 * Real.sqrt 2))
            * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))) = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp h4 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (ne_of_gt (by linarith [hL, hRpos]))
  calc (1 / (16 * Real.sqrt 2)) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
      = (M : ℝ) * (Real.sqrt (D2 / 2) / 16) := hfin.symm
    _ = ∑ i, Real.sqrt (D2 / 2) / 16 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i, expRecord M T (fun f => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) :=
        Finset.sum_le_sum fun i _ => hcoord i
    _ = expRecord M T (fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) :=
        hlin.symm

/-- **逐记录计数和**：每个记录的各结果计数之和恰为 T。 -/
theorem countAt_sum_record (f : Fin T → Fin M) :
    ∑ i, (countAt M T f i : ℝ) = (T : ℝ) := by
  classical
  have h1 : ∑ i, (countAt M T f i : ℝ)
      = ∑ i, ∑ t : Fin T, (if f t = i then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl (fun i _ => countAt_eq_sum M T f i)
  have h2 : ∑ i, ∑ t : Fin T, (if f t = i then (1 : ℝ) else 0)
      = ∑ t : Fin T, ∑ i, (if f t = i then (1 : ℝ) else 0) :=
    Finset.sum_comm
  have h3 : ∀ t : Fin T,
      ∑ i, (if f t = i then (1 : ℝ) else 0) = (1 : ℝ) := by
    intro t
    simp
  have h4 : ∑ t : Fin T, ∑ i, (if f t = i then (1 : ℝ) else 0)
      = ∑ t : Fin T, (1 : ℝ) :=
    Finset.sum_congr rfl (fun t _ => h3 t)
  have h5 : ∑ t : Fin T, (1 : ℝ) = (T : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [h1, h2, h4, h5]

/-- **经验 ℓ₁ 逐点上界**：任何记录下 ℓ₁ 偏差 ≤ 2（三角 + 计数和）。 -/
theorem l1_le_two [NeZero M] [NeZero T] (f : Fin T → Fin M) :
    ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| ≤ 2 := by
  have hposT : (0 : ℝ) < (T : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
  have hposM : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hnn : ∀ i : Fin M, 0 ≤ countAt M T f i / (T : ℝ)
      ∧ 0 ≤ 1 / (M : ℝ) := fun i =>
    ⟨by positivity, by positivity⟩
  have htri : ∀ i : Fin M,
      |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
        ≤ countAt M T f i / (T : ℝ) + 1 / (M : ℝ) := by
    intro i
    exact abs_le.2
      ⟨by linarith [(hnn i).1, (hnn i).2], by linarith [(hnn i).1, (hnn i).2]⟩
  have hsplit : ∑ i, (countAt M T f i / (T : ℝ) + 1 / (M : ℝ))
      = (∑ i, countAt M T f i / (T : ℝ)) + ∑ i, (1 / (M : ℝ)) :=
    Finset.sum_add_distrib
  have hleft : (∑ i, countAt M T f i / (T : ℝ)) = 1 := by
    have hT0 : ((T : ℝ)) ≠ 0 := by exact_mod_cast (NeZero.ne T)
    have hd : ∑ i : Fin M, countAt M T f i / (T : ℝ)
        = (∑ i : Fin M, (countAt M T f i : ℝ)) / (T : ℝ) :=
      (Finset.sum_div (Finset.univ : Finset (Fin M))
        (fun i => (countAt M T f i : ℝ)) (T : ℝ)).symm
    rw [hd, countAt_sum_record, div_self hT0]
  have hright : (∑ i : Fin M, (1 / (M : ℝ))) = 1 := by
    have hM0 : ((M : ℝ)) ≠ 0 := by exact_mod_cast (NeZero.ne M)
    have h1 : ∑ i : Fin M, (1 / (M : ℝ))
        = ((Finset.univ : Finset (Fin M)).card : ℕ) • (1 / (M : ℝ)) :=
      Finset.sum_const (1 / (M : ℝ))
    have h2 : ((Finset.univ : Finset (Fin M)).card : ℕ) = M := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [h1, h2, nsmul_eq_mul]
    field_simp
  calc ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
      ≤ ∑ i, (countAt M T f i / (T : ℝ) + 1 / (M : ℝ)) :=
          Finset.sum_le_sum (fun i _ => htri i)
    _ = 1 + 1 := by rw [hsplit, hleft, hright]
    _ = 2 := by ring

/-- **失败概率下界（反向 Markov，可变失败水平）**：ℓ₁ 逐点 ≤ 2 与
反集中期望下界（`exp_l1_ge`）给出：若
`(1/(16√2))·√((M−1)/T) ≥ ε + 2δ`，则 ε-精度失败概率 ≥ δ。
**解读边界（assess 2026-10-25 修正）**：前提等价于
`T ≤ (M−1)/(512·(ε+2δ)²)`——固定 δ、ε→0 时上界只到 O(M)，故本定理
**不**给出 `T = Θ((M−1)/ε²)` 的必要性；该量级的固定失败率必要性
由二阶矩尾界 `l1_tail_second_moment`（固定率 1/2048）给出。 -/
theorem l1_failure_lower [NeZero M] [NeZero T] (hM2 : 2 ≤ M) (hTM : M ≤ T)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hcond : ε + 2 * δ
      ≤ (1 / (16 * Real.sqrt 2)) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))) :
    δ ≤ recordProb M T {f : Fin T → Fin M |
      ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  classical
  have hE := exp_l1_ge hM2 hTM
  have hMn : (0 : ℝ) < (M : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hN : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hMn T
  -- 事件与拆分
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hXdef
  set S : Finset (Fin T → Fin M) :=
    Finset.univ.filter (fun f => ε < X f) with hSdef
  have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
      = (↑S : Set (Fin T → Fin M)) := by
    ext f
    simp [hSdef, hXdef]
  rw [hset, recordProb_eq_card_finset]
  -- 期望的记录空间形式
  have hEform : (1 / (16 * Real.sqrt 2))
      * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
      ≤ (∑ f : Fin T → Fin M, X f) / (M : ℝ) ^ T := hE
  -- 和拆分与逐项界
  have hsplit : (∑ f : Fin T → Fin M, X f)
      = (∑ f ∈ S, X f) + ∑ f ∈ Sᶜ, X f :=
    (Finset.sum_add_sum_compl S X).symm
  have hSb : (∑ f ∈ S, X f) ≤ 2 * ((Finset.card S : ℕ) : ℝ) := by
    have h1 : (∑ f ∈ S, X f) ≤ (∑ f ∈ S, (2 : ℝ)) :=
      Finset.sum_le_sum (fun f _ => l1_le_two f)
    have h2 : (∑ f ∈ S, (2 : ℝ))
        = ((Finset.card S : ℕ) : ℝ) * (2 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hScb : (∑ f ∈ Sᶜ, X f) ≤ ε * ((Finset.card Sᶜ : ℕ) : ℝ) := by
    have hcompl : ∀ f ∈ Sᶜ, X f ≤ ε := by
      intro f hf
      simp only [Finset.mem_compl, hSdef, Finset.mem_filter,
        Finset.mem_univ, true_and, not_lt] at hf
      exact hf
    have h1 : (∑ f ∈ Sᶜ, X f) ≤ (∑ f ∈ Sᶜ, ε) :=
      Finset.sum_le_sum (fun f hf => hcompl f hf)
    have h2 : (∑ f ∈ Sᶜ, ε)
        = ((Finset.card Sᶜ : ℕ) : ℝ) * ε := by
      rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- 基数代数
  have hcard : ((Finset.card Sᶜ : ℕ) : ℝ)
      = (M : ℝ) ^ T - ((Finset.card S : ℕ) : ℝ) := by
    have h1 : Finset.card Sᶜ
        = (Finset.univ : Finset (Fin T → Fin M)).card - Finset.card S :=
      Finset.card_compl S
    have h2 : (Finset.univ : Finset (Fin T → Fin M)).card = M ^ T := by
      rw [Finset.card_univ, card_recordSpace]
    have hsub : Finset.card S ≤ M ^ T := by
      rw [← h2]
      exact Finset.card_le_card (Finset.subset_univ S)
    have h1' : Finset.card Sᶜ = M ^ T - Finset.card S := by
      rw [h1, h2]
    rw [h1', Nat.cast_sub hsub, Nat.cast_pow]
  -- 组装：μ ≤ (2c + ε(N−c))/N
  have hER : (1 / (16 * Real.sqrt 2))
      * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
      ≤ (2 * ((Finset.card S : ℕ) : ℝ)
          + ε * ((M : ℝ) ^ T - ((Finset.card S : ℕ) : ℝ)))
        / (M : ℝ) ^ T := by
    have hdiv : ((∑ f ∈ S, X f) + ∑ f ∈ Sᶜ, X f) / (M : ℝ) ^ T
        ≤ (2 * ((Finset.card S : ℕ) : ℝ)
            + ε * ((Finset.card Sᶜ : ℕ) : ℝ)) / (M : ℝ) ^ T := by
      apply div_le_div_of_nonneg_right
      · linarith [hSb, hScb]
      · exact le_of_lt hN
    rw [hcard] at hdiv
    exact le_trans hEform (hsplit ▸ hdiv)
  -- 概率代数与终结
  have hN0 : ((M : ℝ) ^ T) ≠ 0 := ne_of_gt hN
  have halg : (2 * ((Finset.card S : ℕ) : ℝ)
      + ε * ((M : ℝ) ^ T - ((Finset.card S : ℕ) : ℝ)))
      / (M : ℝ) ^ T
      = ε + (2 - ε) * (((Finset.card S : ℕ) : ℝ) / (M : ℝ) ^ T) := by
    field_simp
    ring
  rw [halg] at hER
  have hP : (0 : ℝ) ≤ ((Finset.card S : ℕ) : ℝ) / (M : ℝ) ^ T := by
    apply div_nonneg <;> positivity
  have hfinal : δ ≤ ((Finset.card S : ℕ) : ℝ) / (M : ℝ) ^ T := by
    have hμsmall : (1 / (16 * Real.sqrt 2))
        * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ 1 / 2 := by
      have hTpos : (0 : ℝ) < (T : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne T))
      have hle : ((M - 1 : ℕ) : ℝ) / (T : ℝ) ≤ 1 := by
        apply (div_le_one hTpos).mpr
        exact_mod_cast (by omega : (M - 1 : ℕ) ≤ T)
      have hsq : Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ 1 :=
        Real.sqrt_le_one.mpr hle
      have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
        have h1 : Real.sqrt (1 : ℝ) ≤ Real.sqrt 2 :=
          Real.sqrt_le_sqrt (by norm_num)
        simpa using h1
      have h2 : (2 : ℝ) ≤ 16 * Real.sqrt 2 := by nlinarith [hsqrt]
      have hc16 : (1 : ℝ) / (16 * Real.sqrt 2) ≤ 1 / 2 :=
        (one_div_le_one_div (by norm_num : (0 : ℝ) < 16 * Real.sqrt 2)
          (by norm_num : (0 : ℝ) < 2)).mpr h2
      have hAnn : (0 : ℝ) ≤ 1 / (16 * Real.sqrt 2) := by positivity
      have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hmul : (1 / (16 * Real.sqrt 2))
          * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ (1 / 2) * 1 :=
        mul_le_mul hc16 hsq (Real.sqrt_nonneg _) hhalf
      simpa using hmul
    have hεhalf : ε ≤ 1 / 2 := by linarith [hcond, hμsmall]
    have key : ε + (2 - ε) * (((Finset.card S : ℕ) : ℝ) / (M : ℝ) ^ T)
        ≤ ε + 2 * (((Finset.card S : ℕ) : ℝ) / (M : ℝ) ^ T) := by
      have hnn : (0 : ℝ) ≤ 2 - ε := by linarith
      have hmul : ε * (((Finset.card S : ℕ) : ℝ) / (M : ℝ) ^ T) ≥ 0 :=
        mul_nonneg hε hP
      nlinarith [hP, hnn, hmul]
    linarith [hcond, hER, key]
  exact hfinal

/-- **二阶矩尾界（固定失败率 1/2048，assess 2026-10-25 回流）**：
对 2 ≤ M ≤ T 的均匀记录空间，若 `ε ≥ 0` 且
`ε ≤ (1/(16√2))·√((M−1)/T)/2`，则 `P[ℓ₁ > ε] ≥ 1/2048`。
覆盖范围（如实）：固定失败率 δ < 1/2048 的同阶必要性
（充分域 `M ≤ T ≤ (M−1)/(2048ε²)`）；
**不**主张 δ = 1/3、任意固定 δ 或 log(1/δ) 下界。 -/
theorem l1_tail_second_moment [NeZero M] [NeZero T] (hM2 : 2 ≤ M) (hTM : M ≤ T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hthr : ε ≤ (1 / (16 * Real.sqrt 2))
      * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) / 2) :
    (1 / 2048) ≤ recordProb M T {f : Fin T → Fin M |
      ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  classical
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hX
  set S : Finset (Fin T → Fin M) := Finset.univ.filter (fun f => ε < X f)
    with hS
  set N : ℝ := (M : ℝ) ^ T with hN
  set v : ℝ := ((M - 1 : ℕ) : ℝ) / (T : ℝ) with hv
  set r : ℝ := (1 / (16 * Real.sqrt 2)) * Real.sqrt v with hr

  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTn : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact pow_pos hMn T
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hvpos : (0 : ℝ) < v := by
    rw [hv]; apply div_pos <;> [exact_mod_cast (by omega : (0:ℕ) < M - 1); exact hTn]

  have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
      = (↑S : Set (Fin T → Fin M)) := by
    ext f; simp [hS, hX]
  rw [hset, recordProb_eq_card_finset]

  -- ===== PART A: ∑ X² ≤ N·v =====
  have hsum2 : ∑ f : Fin T → Fin M, (X f) ^ 2 ≤ N * v := by
    have hper : ∀ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      intro f
      have hcs := ExplicitLaw.sum_sq_le_card_sum_sq
        (fun i : Fin M => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      rw [Finset.sum_congr rfl (fun i _ => sq_abs _)] at hcs
      exact hcs
    have hDi : ∀ i : Fin M, ∑ f : Fin T → Fin M,
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      intro i
      have hE := exp_sq_dev_eq (M := M) (T := T) i
      unfold expRecord at hE
      have h2 := (div_eq_iff hN0).mp hE
      rw [mul_comm] at h2
      exact h2
    have hstep1 : ∑ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      refine le_trans (Finset.sum_le_sum (fun f _ => hper f)) ?_
      rw [← Finset.mul_sum]
    have hstep2 : (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = (M : ℝ) * ∑ i : Fin M,
            N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      rw [Finset.sum_comm]
      exact congrArg ((M : ℝ) * ·) (Finset.sum_congr rfl (fun i _ => hDi i))
    refine le_trans hstep1 ?_
    rw [hstep2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_two, hv]
    field_simp
    exact le_rfl

  -- ===== PART B: 事件分拆 =====
  have hcsS : (∑ f ∈ S, X f) ^ 2
      ≤ ((Finset.card S : ℕ) : ℝ) * ∑ f ∈ S, X f * X f :=
    sum_sq_finset_le S X
  have hS2le : ∑ f ∈ S, X f * X f ≤ N * v := by
    have heq : ∑ f ∈ S, X f * X f = ∑ f ∈ S, (X f) ^ 2 :=
      Finset.sum_congr rfl (fun f _ => (pow_two (X f)).symm)
    rw [heq]
    have hsplit2 := Finset.sum_add_sum_compl S (fun f => (X f) ^ 2)
    have hcomplnn : (0 : ℝ) ≤ ∑ f ∈ Sᶜ, (X f) ^ 2 :=
      Finset.sum_nonneg (fun f _ => sq_nonneg _)
    have hS_le_all : ∑ f ∈ S, (X f) ^ 2
        ≤ ∑ f : Fin T → Fin M, (X f) ^ 2 := by
      linarith [hsplit2, hcomplnn]
    exact le_trans hS_le_all hsum2
  have hcardSnn : (0 : ℝ) ≤ ((Finset.card S : ℕ) : ℝ) := by positivity
  have hcsS' : (∑ f ∈ S, X f) ^ 2 ≤ ((Finset.card S : ℕ) : ℝ) * (N * v) :=
    le_trans hcsS (mul_le_mul_of_nonneg_left hS2le hcardSnn)
  have hXnn : (0 : ℝ) ≤ ∑ f ∈ S, X f :=
    Finset.sum_nonneg (fun f _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hsqS : ((∑ f ∈ S, X f) / N) ^ 2
      ≤ v * (((Finset.card S : ℕ) : ℝ) / N) := by
    field_simp
    nlinarith [hcsS', hNpos, hvpos, hcardSnn]
  have hcompl : ∀ f ∈ Sᶜ, X f ≤ ε := by
    intro f hf
    simp only [Finset.mem_compl, hS, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt] at hf
    exact hf
  have hScN : (∑ f ∈ Sᶜ, X f) / N ≤ ε := by
    have h1 : (∑ f ∈ Sᶜ, X f) ≤ ((Finset.card Sᶜ : ℕ) : ℝ) * ε := by
      calc (∑ f ∈ Sᶜ, X f) ≤ (∑ f ∈ Sᶜ, ε) :=
            Finset.sum_le_sum (fun f hf => hcompl f hf)
        _ = ((Finset.card Sᶜ : ℕ) : ℝ) * ε := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.card Sᶜ : ℕ) : ℝ) ≤ N := by
      have hc := Finset.card_le_card (Finset.subset_univ Sᶜ)
      rw [Finset.card_univ, card_recordSpace] at hc
      rw [hN]
      exact_mod_cast hc
    rw [div_le_iff₀ hNpos]
    nlinarith [h1, hcard, hNpos, hε]
  have hsplit : ∑ f : Fin T → Fin M, X f = (∑ f ∈ S, X f) + ∑ f ∈ Sᶜ, X f :=
    (Finset.sum_add_sum_compl S X).symm

  -- ===== PART C: 联立 =====
  have hEXle : (∑ f : Fin T → Fin M, X f) / N
      ≤ ε + (∑ f ∈ S, X f) / N := by
    rw [hsplit, add_div]
    linarith [hScN, hNpos]
  have hEX' := exp_l1_ge hM2 hTM
  unfold expRecord at hEX'
  have hwnn : (0 : ℝ) ≤ (∑ f ∈ S, X f) / N := by
    apply div_nonneg hXnn (le_of_lt hNpos)
  have hrnn : (0 : ℝ) ≤ r := by
    rw [hr]; positivity
  have hw : (∑ f ∈ S, X f) / N ≥ r / 2 := by
    linarith [hEX', hEXle, hthr]

  -- ===== PART D: 平方展开 =====
  have hsq1 : (r / 2) ^ 2 ≤ v * (((Finset.card S : ℕ) : ℝ) / N) := by
    nlinarith [hw, hwnn, hrnn, hsqS]
  have hvsq : Real.sqrt v * Real.sqrt v = v :=
    Real.mul_self_sqrt (le_of_lt hvpos)
  have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
    Real.mul_self_sqrt (by norm_num)
  have hr2 : r * r = v / 512 := by
    rw [hr]
    field_simp
    nlinarith [hvsq, h2sq]
  have h2048 : (r / 2) ^ 2 = v / 2048 := by
    rw [pow_two]
    have hstep : r / 2 * (r / 2) = (r * r) / 4 := by
      field_simp
      ring
    rw [hstep, hr2]
    field_simp
    norm_num
  rw [h2048] at hsq1
  have hfin : (1 / 2048) ≤ ((Finset.card S : ℕ) : ℝ) / N := by
    by_contra h
    push_neg at h
    nlinarith [hsq1, h, hvpos]
  exact hfin

/-- **一般阈值二阶矩尾界（-06 轮，G5 统计层辅助引理）**：
对 2 ≤ M ≤ T 的均匀记录空间与 0 ≤ ε ≤ (1/(16√2))·√((M−1)/T)（整个阈值域，
`l1_tail_second_moment` 只取其一半），有
`P[ℓ₁ > ε] ≥ ((1/(16√2))·√((M−1)/T) − ε)² / ((M−1)/T)`。
这是保留的较弱未平移二阶矩提取界；ε > 0 时不声称最优或两点取等。
给定 `E[X] ≥ μ`、`E[X²] ≤ v` 与 `0 ≤ ε < μ`，平移后可将分母改为
`v - 2με + ε²`，见 `ShiftedTail.lean` 中的
`recordProb_ge_shifted_second_moment`（仍在同一 namespace）。本声明在 ε = 0 时给 `1/512`
（见 `l1_tail_zero`），不解决任意失败概率或 log(1/δ) 必要预算。 -/
theorem l1_tail_threshold [NeZero M] [NeZero T] (hM2 : 2 ≤ M) (hTM : M ≤ T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hthr : ε ≤ (1 / (16 * Real.sqrt 2)) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))) :
    ((1 / (16 * Real.sqrt 2)) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) - ε) ^ 2
      / (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ recordProb M T {f : Fin T → Fin M |
      ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  classical
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hX
  set S : Finset (Fin T → Fin M) := Finset.univ.filter (fun f => ε < X f)
    with hS
  set N : ℝ := (M : ℝ) ^ T with hN
  set v : ℝ := ((M - 1 : ℕ) : ℝ) / (T : ℝ) with hv
  set r : ℝ := (1 / (16 * Real.sqrt 2)) * Real.sqrt v with hr

  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTn : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact pow_pos hMn T
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hvpos : (0 : ℝ) < v := by
    rw [hv]; apply div_pos <;> [exact_mod_cast (by omega : (0:ℕ) < M - 1); exact hTn]

  have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
      = (↑S : Set (Fin T → Fin M)) := by
    ext f; simp [hS, hX]
  rw [hset, recordProb_eq_card_finset]

  -- ===== PART A: ∑ X² ≤ N·v（同 l1_tail_second_moment）=====
  have hsum2 : ∑ f : Fin T → Fin M, (X f) ^ 2 ≤ N * v := by
    have hper : ∀ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      intro f
      have hcs := ExplicitLaw.sum_sq_le_card_sum_sq
        (fun i : Fin M => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      rw [Finset.sum_congr rfl (fun i _ => sq_abs _)] at hcs
      exact hcs
    have hDi : ∀ i : Fin M, ∑ f : Fin T → Fin M,
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      intro i
      have hE := exp_sq_dev_eq (M := M) (T := T) i
      unfold expRecord at hE
      have h2 := (div_eq_iff hN0).mp hE
      rw [mul_comm] at h2
      exact h2
    have hstep1 : ∑ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      refine le_trans (Finset.sum_le_sum (fun f _ => hper f)) ?_
      rw [← Finset.mul_sum]
    have hstep2 : (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = (M : ℝ) * ∑ i : Fin M,
            N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      rw [Finset.sum_comm]
      exact congrArg ((M : ℝ) * ·) (Finset.sum_congr rfl (fun i _ => hDi i))
    refine le_trans hstep1 ?_
    rw [hstep2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_two, hv]
    field_simp
    exact le_rfl

  -- ===== PART B: 事件分拆（S 上 Cauchy + 二阶矩 + 补集 ε 界）=====
  have hcsS : (∑ f ∈ S, X f) ^ 2
      ≤ ((Finset.card S : ℕ) : ℝ) * ∑ f ∈ S, X f * X f :=
    sum_sq_finset_le S X
  have hS2le : ∑ f ∈ S, X f * X f ≤ N * v := by
    have heq : ∑ f ∈ S, X f * X f = ∑ f ∈ S, (X f) ^ 2 :=
      Finset.sum_congr rfl (fun f _ => (pow_two (X f)).symm)
    rw [heq]
    have hsplit2 := Finset.sum_add_sum_compl S (fun f => (X f) ^ 2)
    have hcomplnn : (0 : ℝ) ≤ ∑ f ∈ Sᶜ, (X f) ^ 2 :=
      Finset.sum_nonneg (fun f _ => sq_nonneg _)
    have hS_le_all : ∑ f ∈ S, (X f) ^ 2
        ≤ ∑ f : Fin T → Fin M, (X f) ^ 2 := by
      linarith [hsplit2, hcomplnn]
    exact le_trans hS_le_all hsum2
  have hcardSnn : (0 : ℝ) ≤ ((Finset.card S : ℕ) : ℝ) := by positivity
  have hcsS' : (∑ f ∈ S, X f) ^ 2 ≤ ((Finset.card S : ℕ) : ℝ) * (N * v) :=
    le_trans hcsS (mul_le_mul_of_nonneg_left hS2le hcardSnn)
  have hXnn : (0 : ℝ) ≤ ∑ f ∈ S, X f :=
    Finset.sum_nonneg (fun f _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hsqS : ((∑ f ∈ S, X f) / N) ^ 2
      ≤ v * (((Finset.card S : ℕ) : ℝ) / N) := by
    field_simp
    nlinarith [hcsS', hNpos, hvpos, hcardSnn]
  have hsplit : ∑ f : Fin T → Fin M, X f = (∑ f ∈ S, X f) + ∑ f ∈ Sᶜ, X f :=
    (Finset.sum_add_sum_compl S X).symm

  -- ===== PART C: 联立（一般 ε：w ≥ r − ε）=====
  have hEXle : (∑ f : Fin T → Fin M, X f) / N
      ≤ ε + (∑ f ∈ S, X f) / N := by
    rw [hsplit, add_div]
    have hcompl : ∀ f ∈ Sᶜ, X f ≤ ε := by
      intro f hf
      simp only [Finset.mem_compl, hS, Finset.mem_filter, Finset.mem_univ,
        true_and, not_lt] at hf
      exact hf
    have hScN : (∑ f ∈ Sᶜ, X f) / N ≤ ε := by
      have h1 : (∑ f ∈ Sᶜ, X f) ≤ ((Finset.card Sᶜ : ℕ) : ℝ) * ε := by
        calc (∑ f ∈ Sᶜ, X f) ≤ (∑ f ∈ Sᶜ, ε) :=
              Finset.sum_le_sum (fun f hf => hcompl f hf)
          _ = ((Finset.card Sᶜ : ℕ) : ℝ) * ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.card Sᶜ : ℕ) : ℝ) ≤ N := by
        have hc := Finset.card_le_card (Finset.subset_univ Sᶜ)
        rw [Finset.card_univ, card_recordSpace] at hc
        rw [hN]
        exact_mod_cast hc
      rw [div_le_iff₀ hNpos]
      nlinarith [h1, hcard, hNpos, hε]
    linarith [hScN, hNpos]
  have hEX' := exp_l1_ge hM2 hTM
  unfold expRecord at hEX'
  have hwnn : (0 : ℝ) ≤ (∑ f ∈ S, X f) / N := by
    apply div_nonneg hXnn (le_of_lt hNpos)
  have hrnn : (0 : ℝ) ≤ r := by
    rw [hr]; positivity
  have hw : r - ε ≤ (∑ f ∈ S, X f) / N := by
    linarith [hEX', hEXle]
  have hre : (0 : ℝ) ≤ r - ε := by linarith

  -- ===== PART D: 平方展开（(r−ε)² ≤ w² ≤ v·p）=====
  have hw2 : (r - ε) ^ 2 ≤ ((∑ f ∈ S, X f) / N) ^ 2 :=
    sq_le_sq' (by linarith : -((∑ f ∈ S, X f) / N) ≤ r - ε) hw
  have hsq1 : (r - ε) ^ 2 ≤ v * (((Finset.card S : ℕ) : ℝ) / N) :=
    le_trans hw2 hsqS
  rw [div_le_iff₀ hvpos, mul_comm]
  exact hsq1

/-- **ε = 0 的二阶矩顶点（-06 轮，G5 统计层辅助引理）**：
对 2 ≤ M ≤ T，`P[ℓ₁ > 0] ≥ 1/512`。这是 `l1_tail_threshold` 在 ε = 0 的
特化，也是二阶矩方法在当前反集中常数 `1/(16√2)` 下可提取的最大常数
（比 `l1_tail_second_moment` 的 1/2048 强 4×）。
覆盖范围（如实）：δ ∈ (0, 1/512]；更大的 δ 属方法边界，见
`l1_tail_threshold` 的 docstring。 -/
theorem l1_tail_zero [NeZero M] [NeZero T] (hM2 : 2 ≤ M) (hTM : M ≤ T) :
    (1 / 512) ≤ recordProb M T {f : Fin T → Fin M |
      0 < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  have h := l1_tail_threshold hM2 hTM (ε := 0) (by norm_num)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  simp only [sub_zero] at h
  set v : ℝ := ((M - 1 : ℕ) : ℝ) / (T : ℝ) with hv
  have hvpos : (0 : ℝ) < v := by
    rw [hv]; apply div_pos <;>
      [exact_mod_cast (by omega : (0:ℕ) < M - 1);
       exact Nat.cast_pos.mpr (by omega)]
  have hvn : v ≠ 0 := ne_of_gt hvpos
  have hsq : ((1 / (16 * Real.sqrt 2)) * Real.sqrt v) ^ 2 = v / 512 := by
    have hvsq : Real.sqrt v * Real.sqrt v = v :=
      Real.mul_self_sqrt (le_of_lt hvpos)
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num)
    rw [pow_two]
    field_simp
    nlinarith [hvsq, h2sq]
  rw [show (1 : ℝ) / 512 = ((1 / (16 * Real.sqrt 2)) * Real.sqrt v) ^ 2 / v by
      rw [hsq]; field_simp]
  exact h

/-- **ℓ₁ 高概率上界（二阶矩，-06 轮 G5 EP1 步骤 1）**：
对 2 ≤ M 的均匀记录空间与 ε > 0，经验频率估计器的 ℓ₁ 误差满足
`P[ℓ₁ > ε] ≤ (M−1)/(T·ε²)`；预算形式 `T ≥ (M−1)/(δ·ε²)` ⟹ `P[ℓ₁ > ε] ≤ δ`。
这把正文原 prose Markov 充分预算（`E[X]/ε`，δ⁻² 依赖）升级为形式化的
δ⁻¹ 依赖（对 `X²` 的单边 Markov），二阶矩 `E[X²] ≤ (M−1)/T` 来自与
`l1_tail_second_moment`/`l1_tail_threshold` 相同的 PART A 机制。
本二阶矩结果的 δ 依赖仍是 δ⁻¹；独立的对数预算见
`UpstreamConcentration.uniform_l1_accuracy_budget`，它直接消费已入库的
有限积有界差分与经验 L1 集中接口，并连接同一原始记录模型。 -/
theorem l1_upper_second_moment [NeZero M] [NeZero T] (hM2 : 2 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    recordProb M T {f : Fin T → Fin M |
      ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|}
      ≤ ((M - 1 : ℕ) : ℝ) / ((T : ℝ) * ε ^ 2) := by
  classical
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hX
  set S : Finset (Fin T → Fin M) := Finset.univ.filter (fun f => ε < X f)
    with hS
  set N : ℝ := (M : ℝ) ^ T with hN

  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hTn : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact pow_pos hMn T
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hvpos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) / (T : ℝ) := by
    apply div_pos <;>
      [exact_mod_cast Nat.sub_pos_iff_lt.mpr (Nat.lt_of_succ_le hM2); exact hTn]
  have hε2pos : (0 : ℝ) < ε ^ 2 := by positivity

  have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
      = (↑S : Set (Fin T → Fin M)) := by
    ext f; simp [hS, hX]
  rw [hset, recordProb_eq_card_finset]

  -- ===== PART A: ∑ X² ≤ N·((M−1)/T)（同 l1_tail_threshold）=====
  have hsum2 : ∑ f : Fin T → Fin M, (X f) ^ 2
      ≤ N * (((M - 1 : ℕ) : ℝ) / (T : ℝ)) := by
    have hper : ∀ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      intro f
      have hcs := ExplicitLaw.sum_sq_le_card_sum_sq
        (fun i : Fin M => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      rw [Finset.sum_congr rfl (fun i _ => sq_abs _)] at hcs
      exact hcs
    have hDi : ∀ i : Fin M, ∑ f : Fin T → Fin M,
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      intro i
      have hE := exp_sq_dev_eq (M := M) (T := T) i
      unfold expRecord at hE
      have h2 := (div_eq_iff hN0).mp hE
      rw [mul_comm] at h2
      exact h2
    have hstep1 : ∑ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      refine le_trans (Finset.sum_le_sum (fun f _ => hper f)) ?_
      rw [← Finset.mul_sum]
    have hstep2 : (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = (M : ℝ) * ∑ i : Fin M,
            N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      rw [Finset.sum_comm]
      exact congrArg ((M : ℝ) * ·) (Finset.sum_congr rfl (fun i _ => hDi i))
    refine le_trans hstep1 ?_
    rw [hstep2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hN]
    field_simp
    exact le_rfl

  -- ===== S 侧：card_S·ε² ≤ ∑_S X² ≤ ∑_all X² ≤ N·((M−1)/T) =====
  have hSε : ∀ f ∈ S, ε ^ 2 ≤ (X f) ^ 2 := by
    intro f hf
    have hlt := (Finset.mem_filter.mp hf).2
    nlinarith [hlt, hε]
  have h1 : ((Finset.card S : ℕ) : ℝ) * ε ^ 2 ≤ ∑ f ∈ S, (X f) ^ 2 := by
    calc ((Finset.card S : ℕ) : ℝ) * ε ^ 2 = ∑ f ∈ S, ε ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ S, (X f) ^ 2 := Finset.sum_le_sum (fun f hf => hSε f hf)
  have h2 : ∑ f ∈ S, (X f) ^ 2
      ≤ ∑ f : Fin T → Fin M, (X f) ^ 2 := by
    have hsplit2 := Finset.sum_add_sum_compl S (fun f => (X f) ^ 2)
    have hcomplnn : (0 : ℝ) ≤ ∑ f ∈ Sᶜ, (X f) ^ 2 :=
      Finset.sum_nonneg (fun f _ => sq_nonneg _)
    linarith [hsplit2, hcomplnn]
  have key : ((Finset.card S : ℕ) : ℝ) * ε ^ 2
      ≤ N * (((M - 1 : ℕ) : ℝ) / (T : ℝ)) :=
    le_trans h1 (le_trans h2 hsum2)

  -- ===== 终结：card_S/N ≤ (M−1)/(T·ε²) =====
  have hvT : (((M - 1 : ℕ) : ℝ) / (T : ℝ)) * (T : ℝ) = ((M - 1 : ℕ) : ℝ) :=
    div_mul_cancel₀ _ (ne_of_gt hTn)
  have hEq : (N * (((M - 1 : ℕ) : ℝ) / (T : ℝ))) * (T : ℝ)
      = N * ((M - 1 : ℕ) : ℝ) := by
    rw [mul_assoc, hvT]
  have keyT : ((Finset.card S : ℕ) : ℝ) * ε ^ 2 * (T : ℝ)
      ≤ N * ((M - 1 : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_right key (le_of_lt hTn)).trans (le_of_eq hEq)
  rw [div_le_iff₀ hNpos, div_mul_eq_mul_div,
    le_div_iff₀ (mul_pos hTn hε2pos)]
  nlinarith [keyT]

/-- **二阶矩充分预算（-07 轮 G5 EP2）**：
`T ≥ (M−1)/(δ·ε²)` ⟹ 经验频率估计器的 ℓ₁ 误差超过 ε 的概率 ≤ δ——
`PipelineCost.risk_budget_sufficient`（Markov，δ⁻² 口径）的二阶矩升级，
`l1_upper_second_moment` 的预算读法。 -/
theorem risk_budget_second_moment {M T : ℕ} [NeZero M] [NeZero T] {ε δ : ℝ}
    (hM2 : 2 ≤ M) (hε : 0 < ε) (hδ : 0 < δ)
    (hT : ((M - 1 : ℕ) : ℝ) / (δ * ε ^ 2) ≤ (T : ℝ)) :
    recordProb M T {f | ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} ≤ δ := by
  have hTn : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have h1 := l1_upper_second_moment (M := M) (T := T) hM2 hε
  refine le_trans h1 ?_
  rw [div_le_iff₀ (mul_pos hTn (pow_pos hε 2))]
  have h2 := (div_le_iff₀ (mul_pos hδ (pow_pos hε 2))).mp hT
  nlinarith [h2]

/-- **同次执行费用合同（δ⁻¹ 口径，-07 轮 G5 EP2）**：
一次参数生成运行：`T ≥ (M−1)/(δ·ε²)` 次 shot（状态制备+测量，
`risk_budget_second_moment` 统计充分）+ 每坐标一次 mapper 评估（M 次，模型
常数）+ `k` 次写出物化全部 M 坐标（`write_cost_lower_bound` 必要），总费用
至少 `(M−1)/(δ·ε²) + 2M` 单位——`PipelineCost.pipeline_cost_contract`
（δ⁻²）的 δ⁻¹ 耦合版。放在本文件以避免 PipelineCost→Anticoncentration
import 环（PipelineCost ← ClassicalSim ← 本文件）。 -/
theorem pipeline_cost_contract_second_moment {M T : ℕ} [_neZeroM : NeZero M] [_neZeroT : NeZero T]
    {ε δ : ℝ} (_hM2 : 2 ≤ M) (_hε : 0 < ε) (_hδ : 0 < δ)
    (hT : ((M - 1 : ℕ) : ℝ) / (δ * ε ^ 2) ≤ (T : ℝ))
    {k : ℕ} (w : Fin k → Fin M) (hcover : ∀ i : Fin M, ∃ t : Fin k, w t = i) :
    ((M - 1 : ℕ) : ℝ) / (δ * ε ^ 2) + 2 * (M : ℝ)
      ≤ (T : ℝ) + (k : ℝ) + (M : ℝ) := by
  have hw : ((M : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by
    exact_mod_cast write_cost_lower_bound w hcover
  linarith [hT]

/-- **指数 Markov（Chernoff 入口，-09 轮 G5 EP2）**：
对任意记录泛函 X 与 λ > 0：`e^{λt}·P[{X ≥ t}] ≤ expRecord(e^{λX})`——
log(1/δ) 型上界的标准第一步（对 `exp(λX)` 的单边 Markov）。A 上逐点
`e^{λt} ≤ e^{λX}` + 补集非负。有限积 McDiarmid 现由正式上游提供；
原始记录模型的直接消费者见 `UpstreamConcentration`。 -/
theorem chernoff_exp_markov {M T : ℕ} [NeZero M] [_neZeroT : NeZero T]
    {X : (Fin T → Fin M) → ℝ} {t lam : ℝ} (hlam : 0 < lam) :
    Real.exp (lam * t) * recordProb M T {f : Fin T → Fin M | t ≤ X f}
      ≤ expRecord M T (fun f => Real.exp (lam * X f)) := by
  classical
  set A : Finset (Fin T → Fin M) := Finset.univ.filter (fun f => t ≤ X f)
    with hA
  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hNpos : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hMn T
  have hset : ({f : Fin T → Fin M | t ≤ X f} : Set (Fin T → Fin M))
      = (↑A : Set (Fin T → Fin M)) := by
    ext f; simp [hA]
  rw [hset, recordProb_eq_card_finset]
  have hpt : ∀ f ∈ A, Real.exp (lam * t) ≤ Real.exp (lam * X f) := by
    intro f hf
    have hx := (Finset.mem_filter.mp hf).2
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam.le)
  have h1 : Real.exp (lam * t) * ((A.card : ℕ) : ℝ)
      ≤ ∑ f ∈ A, Real.exp (lam * X f) := by
    calc Real.exp (lam * t) * ((A.card : ℕ) : ℝ)
        = ∑ f ∈ A, Real.exp (lam * t) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_comm _ _
      _ ≤ ∑ f ∈ A, Real.exp (lam * X f) :=
          Finset.sum_le_sum (fun f hf => hpt f hf)
  have h2 : ∑ f ∈ A, Real.exp (lam * X f)
      ≤ ∑ f : Fin T → Fin M, Real.exp (lam * X f) := by
    have hfull := Finset.sum_add_sum_compl A
      (fun f => Real.exp (lam * X f))
    have hcnn : (0 : ℝ) ≤ ∑ f ∈ Aᶜ, Real.exp (lam * X f) :=
      Finset.sum_nonneg (fun f _ => Real.exp_nonneg _)
    linarith [hfull, hcnn]
  rw [expRecord, ← mul_div_assoc, div_le_iff₀ hNpos,
    div_mul_cancel₀ _ (ne_of_gt hNpos)]
  exact h1.trans h2

/-- **n 阶单边矩提取（-10 轮 G5 EP2）**：
`X ∈ [0, B]`、`ε ≥ 0` ⟹ `E[Xⁿ] ≤ εⁿ + Bⁿ·P[X > ε]`，即
`P[X > ε] ≥ (E[Xⁿ] − εⁿ)/Bⁿ`。`l1_failure_lower` 的机制在 n 阶的推广
（n=1、B=2 即较弱的 reverse-Markov 形式）。这里仅保留有效的弱界。
在 `0 ≤ ε < B`、`1 ≤ n` 时，单矩提取的尖锐分母是 `Bⁿ - εⁿ`；
本声明的 `Bⁿ` 分母在一般两点分布上不取等。单个矩的弱界失效不能推出
共享前 n 阶矩的全部方法失效，也不证明 log(1/δ) 路线必须提高矩阶。
具体更正、阈值原子与矩信息边界见研究稿 `moment-tail-correction.tex`。 -/
theorem moment_tail_extract {M T : ℕ} [NeZero M] [_neZeroT : NeZero T]
    {X : (Fin T → Fin M) → ℝ} {B ε : ℝ} (_hB : 0 < B) (hε : 0 ≤ ε)
    (n : ℕ) (hXnn : ∀ f, 0 ≤ X f) (hXle : ∀ f, X f ≤ B) :
    expRecord M T (fun f => (X f) ^ n)
      ≤ ε ^ n + B ^ n * recordProb M T {f : Fin T → Fin M | ε < X f} := by
  classical
  set A : Finset (Fin T → Fin M) := Finset.univ.filter (fun f => ε < X f)
    with hA
  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hNpos : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hMn T
  have hpt : ∀ f : Fin T → Fin M, (X f) ^ n
      ≤ ε ^ n + B ^ n * (if ε < X f then (1 : ℝ) else 0) := by
    intro f
    by_cases hf : ε < X f
    · have hle : (X f) ^ n ≤ B ^ n :=
        pow_le_pow_left₀ (hXnn f) (hXle f) n
      rw [if_pos hf, mul_one]
      linarith [hle, pow_nonneg hε n]
    · have hle : (X f) ^ n ≤ ε ^ n :=
        pow_le_pow_left₀ (hXnn f) (not_lt.mp hf) n
      rw [if_neg hf, mul_zero, add_zero]
      exact hle
  have hcard : ((A.card : ℕ) : ℝ)
      = ∑ f : Fin T → Fin M, (if ε < X f then (1 : ℝ) else 0) := by
    calc ((A.card : ℕ) : ℝ)
        = ∑ f ∈ A, (1 : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp
      _ = ∑ f ∈ (Finset.univ.filter (fun f => ε < X f)), (1 : ℝ) := by
          rw [hA]
      _ = ∑ f : Fin T → Fin M, (if ε < X f then (1 : ℝ) else 0) :=
          Finset.sum_filter (fun f => ε < X f) (fun _ => (1 : ℝ))
  have hsum : ∑ f : Fin T → Fin M, (X f) ^ n
      ≤ ((M : ℝ) ^ T) * ε ^ n + B ^ n * ((A.card : ℕ) : ℝ) := by
    calc ∑ f : Fin T → Fin M, (X f) ^ n
        ≤ ∑ f : Fin T → Fin M,
            (ε ^ n + B ^ n * (if ε < X f then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun f _ => hpt f)
      _ = ((M : ℝ) ^ T) * ε ^ n
          + B ^ n * ∑ f : Fin T → Fin M,
              (if ε < X f then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
            nsmul_eq_mul, Finset.card_univ, card_recordSpace]
          push_cast
          rfl
      _ = ((M : ℝ) ^ T) * ε ^ n + B ^ n * ((A.card : ℕ) : ℝ) := by
          rw [hcard]
  have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
      = (↑A : Set (Fin T → Fin M)) := by
    ext f; simp [hA]
  rw [hset, recordProb_eq_card_finset, expRecord,
    div_le_iff₀ hNpos, add_mul, mul_assoc,
    div_mul_cancel₀ _ (ne_of_gt hNpos)]
  linarith [hsum]

/-- **ℓ₁ 二阶矩下界（-11 轮 G5 EP2）**：
`(M−1)/(MT) ≤ E[X²]`——点线 `(∑|D_i|)² ≥ ∑D_i²` + 逐坐标方差
`exp_sq_dev_eq` 求和。与上界（`l1_tail_threshold` 等的 PART A：
`E[X²] ≤ (M−1)/T`）合成三明治 **v/M ≤ E[X²] ≤ v**：上下界差 M 因子，
本声明记录这两个已证粗界的差距，不把它当作全部矩方法的最优性障碍。
均值常数、二阶矩估计以及共享高阶矩信息都可能影响后续界；弱二阶下界
不能单独关闭四阶矩路线。原完整统计与费用终点继续保留。 -/
theorem l1_second_moment_lower {M T : ℕ} [NeZero M] [NeZero T]
    (hM2 : 2 ≤ M) :
    ((M - 1 : ℕ) : ℝ) / ((M : ℝ) * (T : ℝ))
      ≤ expRecord M T (fun f =>
        (∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) ^ 2) := by
  classical
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hX
  set N : ℝ := (M : ℝ) ^ T with hN
  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hTn : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact pow_pos hMn T
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hper : ∀ f : Fin T → Fin M, ∑ i,
      (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 ≤ (X f) ^ 2 := by
    intro f
    have h1 : (X f) ^ 2 = ∑ i, ((X f) * |countAt M T f i / (T : ℝ)
        - 1 / (M : ℝ)|) := by
      rw [hX, sq, Finset.mul_sum]
    rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    have hnn : (0 : ℝ) ≤ X f :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    have hsingle : |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| ≤ X f := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j => |countAt M T f j / (T : ℝ) - 1 / (M : ℝ)|)
        (Finset.mem_univ i)
      have hrestnn : (0 : ℝ) ≤ ∑ j ∈ Finset.univ.erase i,
          |countAt M T f j / (T : ℝ) - 1 / (M : ℝ)| :=
        Finset.sum_nonneg fun j _ => abs_nonneg _
      rw [hX]
      linarith [hsplit, hrestnn]
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_right hsingle (abs_nonneg _)
  have hEi : ∀ i : Fin M, expRecord M T (fun f =>
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2)
      = ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) := by
    intro i
    have hE := exp_sq_dev_eq (M := M) (T := T) i
    unfold expRecord at hE ⊢
    have h2 := (div_eq_iff hN0).mp hE
    exact (div_eq_iff hN0).mpr h2
  have hsplit : (∑ i : Fin M, expRecord M T (fun f =>
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2))
      = expRecord M T (fun f => ∑ i,
          (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) := by
    unfold expRecord
    rw [Finset.sum_comm]
    first
    | rfl
    | rw [Finset.sum_div]
  calc ((M - 1 : ℕ) : ℝ) / ((M : ℝ) * (T : ℝ))
      = ∑ i : Fin M, ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        field_simp
    _ = ∑ i, expRecord M T (fun f =>
          (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) :=
        Finset.sum_congr rfl fun i _ => (hEi i).symm
    _ = expRecord M T (fun f => ∑ i,
          (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2) := hsplit
    _ ≤ expRecord M T (fun f => (X f) ^ 2) := by
        unfold expRecord
        rw [div_le_iff₀ hNpos, div_mul_cancel₀ _ (ne_of_gt hNpos)]
        exact Finset.sum_le_sum fun f _ => hper f

/-- **事件界尾下界（-12 轮 G5 EP2：首个显式 log(1/δ) 型下界）**：
固定大小 s 的子集 A：全部 T 条记录落入 A 的事件概率恰 (s/M)^T，
该事件上每个 i ∉ A 的计数为 0，故 ℓ₁ ≥ (M−s)/M。因此对 ε < 1−s/M：
**P[ℓ₁ > ε] ≥ (s/M)^T**。预算读法：P ≤ δ ⟹ T ≥ log(1/δ)/log(M/s)
（在 ε < 1−s/M 处）——T-线性衰减，G5 必要性侧的第一个显式 log(1/δ) 型
下界（绕开矩机制；round 11 矩边界预言「需要矩之外信息」的最便宜实例）。
与上界对比（ε=1/2、s=M/2）：下界 e^{−(4ln2)·Tε²} vs McDiarmid
e^{−Tε²/2}——常数差如实；与固定 δ 的 M-缩放界（l1_tail_threshold）
互补（不同 ε-域）。 -/
theorem l1_tail_event_lower {M T : ℕ} [NeZero M] [_neZeroT : NeZero T]
    (A : Finset (Fin M)) {ε : ℝ}
    (hε : ε < 1 - ((A.card : ℕ) : ℝ) / (M : ℝ)) :
    (((A.card : ℕ) : ℝ) / (M : ℝ)) ^ T ≤ recordProb M T {f : Fin T → Fin M |
      ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  classical
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hX
  set E : Finset (Fin T → Fin M) :=
    Finset.univ.filter (fun f => ∀ t, f t ∈ A) with hE
  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hNpos : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hMn T
  have hcardle : A.card ≤ M := by
    have h1 : A.card ≤ (Finset.univ : Finset (Fin M)).card :=
      Finset.card_le_card (Finset.subset_univ A)
    rwa [Finset.card_univ, Fintype.card_fin] at h1
  have hlow : ∀ f ∈ E, 1 - ((A.card : ℕ) : ℝ) / (M : ℝ) ≤ X f := by
    intro f hf
    have hmem : ∀ t, f t ∈ A := (Finset.mem_filter.mp hf).2
    have hzero : ∀ i ∈ Aᶜ, countAt M T f i = 0 := by
      intro i hi
      unfold countAt
      rw [Finset.card_eq_zero]
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
        true_and, iff_false]
      by_contra hfi
      exact (Finset.mem_compl.mp hi) (hfi ▸ hmem t)
    have hEq : ∑ i ∈ Aᶜ,
        |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
        = ((M - A.card : ℕ) : ℝ) / (M : ℝ) := by
      have hterm : ∀ i ∈ Aᶜ,
          |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| = (1 : ℝ) / (M : ℝ) := by
        intro i hi
        rw [hzero i hi, Nat.cast_zero, zero_div, zero_sub, abs_neg,
          abs_of_pos (one_div_pos.mpr hMn)]
      calc ∑ i ∈ Aᶜ, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|
          = ∑ i ∈ Aᶜ, (1 : ℝ) / (M : ℝ) := Finset.sum_congr rfl hterm
        _ = (((Aᶜ).card : ℕ) : ℝ) * ((1 : ℝ) / (M : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((M - A.card : ℕ) : ℝ) / (M : ℝ) := by
            rw [Finset.card_compl, Fintype.card_fin,
              Nat.cast_sub hcardle, mul_one_div]
    have hsplit := Finset.sum_add_sum_compl A
      (fun i => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
    have hAnn : (0 : ℝ) ≤ ∑ i ∈ A,
        |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have hconv : ((M - A.card : ℕ) : ℝ) / (M : ℝ)
        = 1 - ((A.card : ℕ) : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sub hcardle]
      field_simp
    simp only [hX, hEq, hconv]
    linarith
  have hcardE : E.card = A.card ^ T := by
    have e : {f : Fin T → Fin M // ∀ t, f t ∈ A} ≃ (Fin T → (A : Finset (Fin M))) := {
      toFun := fun f t => ⟨f.1 t, f.2 t⟩
      invFun := fun g => ⟨fun t => (g t : Fin M), fun t => (g t).2⟩
      left_inv := by intro f; simp
      right_inv := by intro g; simp }
    calc E.card = Fintype.card {f : Fin T → Fin M // ∀ t, f t ∈ A} := by
          rw [hE]
          exact card_filter_eq_subtype (p := fun f => ∀ t, f t ∈ A)
      _ = Fintype.card (Fin T → (A : Finset (Fin M))) := Fintype.card_congr e
      _ = A.card ^ T := by
          rw [Fintype.card_pi, Fintype.card_coe, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
  have hsub : E ⊆ Finset.univ.filter (fun f => ε < X f) := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_of_lt_of_le hε (hlow f hf)
  have hmono : (A.card ^ T : ℕ)
      ≤ (Finset.univ.filter (fun f => ε < X f)).card :=
    hcardE ▸ Finset.card_le_card hsub
  have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
      = (↑(Finset.univ.filter (fun f => ε < X f)) :
          Set (Fin T → Fin M)) := by
    ext f; simp [hX]
  rw [hset, recordProb_eq_card_finset, div_pow, div_le_iff₀ hNpos,
    div_mul_cancel₀ _ (ne_of_gt hNpos)]
  exact_mod_cast hmono

/-- **Lyapunov 型绝对值下界（双 Cauchy–Schwarz，-13 轮 G5 EP2）**：
`(E Y²)³ ≤ (E|Y|)²·(E Y⁴)`（等价 `E|Y| ≥ (E Y²)^{3/2}/(E Y⁴)^{1/2}`）。
证明：CS-1 `(∑Y²)² ≤ (∑|Y|)(∑|Y|³)`（√-拆分）+ CS-2
`(∑|Y|³)² ≤ (∑Y⁴)(∑Y²)`，合成除 `∑Y²`。expRecord 上的通用引理。 -/
theorem lyapunov_abs_lower {M T : ℕ} [NeZero M] [_neZeroT : NeZero T]
    (Y : (Fin T → Fin M) → ℝ) :
    (expRecord M T (fun f => (Y f) ^ 2)) ^ 3
      ≤ (expRecord M T (fun f => |Y f|)) ^ 2
        * expRecord M T (fun f => (Y f) ^ 4) := by
  classical
  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hNpos : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hMn T
  have hprod : ∀ x : Fin T → Fin M, Real.sqrt |Y x| * (|Y x| * Real.sqrt |Y x|)
      = (Y x) ^ 2 := by
    intro x
    calc Real.sqrt |Y x| * (|Y x| * Real.sqrt |Y x|)
        = |Y x| * (Real.sqrt |Y x| * Real.sqrt |Y x|) := by ring
      _ = |Y x| * |Y x| := by rw [Real.mul_self_sqrt (abs_nonneg _)]
      _ = (Y x) ^ 2 := by rw [← sq_abs, sq]
  have hs2 : ∀ x : Fin T → Fin M, (Real.sqrt |Y x|) ^ 2 = |Y x| :=
    fun x => Real.sq_sqrt (abs_nonneg _)
  have hs3 : ∀ x : Fin T → Fin M, (|Y x| * Real.sqrt |Y x|) ^ 2 = |Y x| ^ 3 := by
    intro x
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), ← pow_succ]
  have habs3 : ∀ x : Fin T → Fin M, |Y x| ^ 3 = (Y x) ^ 2 * |Y x| := by
    intro x
    rw [← sq_abs, ← pow_succ]
  have hcs1 : (∑ f, (Y f) ^ 2) ^ 2
      ≤ (∑ f, |Y f|) * (∑ f, |Y f| ^ 3) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Fin M))
      (fun x => Real.sqrt |Y x|) (fun x => |Y x| * Real.sqrt |Y x|)
    have e1 : (∑ x : Fin T → Fin M, Real.sqrt |Y x| * (|Y x| * Real.sqrt |Y x|))
        = ∑ f, (Y f) ^ 2 := Finset.sum_congr rfl (fun x _ => hprod x)
    have e2 : (∑ x : Fin T → Fin M, (Real.sqrt |Y x|) ^ 2)
        = ∑ f, |Y f| := Finset.sum_congr rfl (fun x _ => hs2 x)
    have e3 : (∑ x : Fin T → Fin M, (|Y x| * Real.sqrt |Y x|) ^ 2)
        = ∑ f, |Y f| ^ 3 := Finset.sum_congr rfl (fun x _ => hs3 x)
    rw [e1, e2, e3] at h
    exact h
  have hcs2 : (∑ f, |Y f| ^ 3) ^ 2
      ≤ (∑ f, (Y f) ^ 4) * (∑ f, (Y f) ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T → Fin M))
      (fun x => (Y x) ^ 2) (fun x => |Y x|)
    have e4 : (∑ x : Fin T → Fin M, (Y x) ^ 2 * |Y x|)
        = ∑ f, |Y f| ^ 3 := Finset.sum_congr rfl (fun x _ => (habs3 x).symm)
    have e5 : (∑ x : Fin T → Fin M, ((Y x) ^ 2) ^ 2)
        = ∑ f, (Y f) ^ 4 := Finset.sum_congr rfl (fun x _ => by ring)
    have e6 : (∑ x : Fin T → Fin M, |Y x| ^ 2)
        = ∑ f, (Y f) ^ 2 := Finset.sum_congr rfl (fun x _ => by rw [sq_abs])
    rw [e4, e5, e6] at h
    exact h
  have hS1nn : (0 : ℝ) ≤ ∑ f, |Y f| :=
    Finset.sum_nonneg (fun f _ => abs_nonneg _)
  have hS2nn : (0 : ℝ) ≤ ∑ f, (Y f) ^ 2 :=
    Finset.sum_nonneg (fun f _ => sq_nonneg _)
  have hcomb : (∑ f, (Y f) ^ 2) ^ 3
      ≤ (∑ f, |Y f|) ^ 2 * (∑ f, (Y f) ^ 4) := by
    have h4 : (∑ f, (Y f) ^ 2) ^ 4
        ≤ (∑ f, |Y f|) ^ 2 * ((∑ f, (Y f) ^ 4) * (∑ f, (Y f) ^ 2)) := by
      calc (∑ f, (Y f) ^ 2) ^ 4
          = ((∑ f, (Y f) ^ 2) ^ 2) ^ 2 := by ring
        _ ≤ ((∑ f, |Y f|) * (∑ f, |Y f| ^ 3)) ^ 2 := by
            refine sq_le_sq' ?_ hcs1
            have hS3nn : (0 : ℝ) ≤ ∑ f, |Y f| ^ 3 :=
              Finset.sum_nonneg (fun f _ => pow_nonneg (abs_nonneg _) 3)
            have hS1S3nn : (0 : ℝ) ≤ (∑ f, |Y f|) * (∑ f, |Y f| ^ 3) :=
              mul_nonneg hS1nn hS3nn
            have hS2sqnn : (0 : ℝ) ≤ (∑ f, (Y f) ^ 2) ^ 2 := sq_nonneg _
            linarith
        _ = (∑ f, |Y f|) ^ 2 * (∑ f, |Y f| ^ 3) ^ 2 := by ring
        _ ≤ (∑ f, |Y f|) ^ 2 * ((∑ f, (Y f) ^ 4) * (∑ f, (Y f) ^ 2)) := by
            have hc : (0 : ℝ) ≤ (∑ f, |Y f|) ^ 2 := sq_nonneg _
            nlinarith [hcs2, hc]
    by_cases hS2 : (∑ f, (Y f) ^ 2) = 0
    · have h0 : (∑ f, (Y f) ^ 2) ^ 3 = 0 := by rw [hS2]; ring
      rw [h0]
      positivity
    · have hS2pos : (0 : ℝ) < ∑ f, (Y f) ^ 2 := by
        rcases lt_or_eq_of_le hS2nn with hlt | heq
        · exact hlt
        · exact absurd heq.symm hS2
      nlinarith [h4, hS2pos]
  unfold expRecord
  simp only
  rw [div_pow, div_pow]
  field_simp [hNpos.ne']
  linarith [hcomb]

/-- **反集中均值下界的锐化（-13 轮 G5 EP2）**：
`E[X] ≥ (1/2)·√((M−1)/T)`——把 `exp_l1_ge` 的常数 1/(16√2) ≈ 0.044
在同一 `2 ≤ M ≤ T` 范围内改进 `8√2` 倍（约 11.3×）。证明：`lyapunov_abs_lower`（Y := 单坐标偏差 D_i）×
既有 `exp_fourth_dev_le`（μ₄ ≤ 4σ⁴，round 2 已证）× `exp_sq_dev_eq`
⟹ E|D_i| ≥ σ/2；线性求和 M 项。与上界 `exp_l1_le`（≤ √v）合成：
均值紧到 **2× 因子**（原 22.6×）。对 necessity 侧的意义：二阶矩方法的
顶点随 c² 走（1/512 → **1/4**，同 `l1_tail_zero` 的提取模式），阈值域
（`l1_tail_threshold` 的 c√v 半径）扩大 `8√2` 倍。 -/
theorem exp_l1_ge_sharp {M T : ℕ} [NeZero M] [NeZero T] (hM2 : 2 ≤ M)
    (hTM : M ≤ T) :
    (1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
      ≤ expRecord M T (fun f =>
          ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
  classical
  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hTn : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (NeZero.pos T)
  have hNpos : (0 : ℝ) < (M : ℝ) ^ T := pow_pos hMn T
  have hper : ∀ i : Fin M,
      (1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)))
        ≤ expRecord M T (fun f =>
            |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
    intro i
    have hl := lyapunov_abs_lower (Y := fun f =>
      countAt M T f i / (T : ℝ) - 1 / (M : ℝ))
    have h4 := exp_fourth_dev_le (M := M) (T := T) i hM2 hTM
    have h2 := exp_sq_dev_eq (M := M) (T := T) i
    rw [h2] at h4 hl
    have hσpos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) := by
      apply div_pos
      · exact_mod_cast (by omega : (0 : ℕ) < M - 1)
      · exact mul_pos (pow_pos hMn 2) hTn
    have hwnn : (0 : ℝ) ≤ expRecord M T (fun f =>
        |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
      unfold expRecord
      apply div_nonneg
      · exact Finset.sum_nonneg (fun f _ => abs_nonneg _)
      · exact hNpos.le
    have hle : (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) ^ 3
        ≤ (expRecord M T (fun f =>
            |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)) ^ 2
          * (4 * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) ^ 2) :=
      hl.trans (by nlinarith [h4, hwnn])
    have hkey : (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) / 4
        ≤ (expRecord M T (fun f =>
            |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)) ^ 2 := by
      set a : ℝ := ((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)) with hadef
      set w : ℝ := expRecord M T (fun f =>
        |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) with hwdef
      have ha2 : (0 : ℝ) < a ^ 2 := pow_pos hσpos 2
      have key2 : a ≤ 4 * w ^ 2 := by nlinarith [hle, ha2]
      linarith [key2]
    have hfin : (1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ)
          / ((M : ℝ) ^ 2 * (T : ℝ)))
        ≤ expRecord M T (fun f =>
            |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
      have hsqhalf : ((1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ)
            / ((M : ℝ) ^ 2 * (T : ℝ)))) ^ 2
          = (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hσpos.le]
        norm_num
        ring
      nlinarith [hkey, hwnn, sq_nonneg (Real.sqrt (((M - 1 : ℕ) : ℝ)
        / ((M : ℝ) ^ 2 * (T : ℝ)))),
        Real.sqrt_nonneg (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ)))]
    exact hfin
  have hsplit : expRecord M T (fun f =>
        ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      = ∑ i, expRecord M T (fun f =>
          |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := by
    unfold expRecord
    rw [Finset.sum_comm]
    first
    | rfl
    | rw [Finset.sum_div]
  calc (1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
      = ∑ i : Fin M, (1 / 2) * Real.sqrt
          (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        have hEq : ((M - 1 : ℕ) : ℝ) / (T : ℝ)
            = (M : ℝ) ^ 2 * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
          field_simp
        rw [hEq, Real.sqrt_mul (pow_nonneg hMn.le 2),
          Real.sqrt_sq hMn.le]
        ring
    _ ≤ ∑ i, expRecord M T (fun f =>
          |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) :=
        Finset.sum_le_sum (fun i _ => hper i)
    _ = expRecord M T (fun f =>
          ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) := hsplit.symm

/-- **一般阈值二阶矩尾界·锐化版（-14 轮，G5 necessity 重放）**：
对 2 ≤ M ≤ T 的均匀记录空间与 0 ≤ ε ≤ (1/2)·√((M−1)/T)（阈值域为
`l1_tail_threshold` 的 `8√2` 倍），有
`P[ℓ₁ > ε] ≥ ((1/2)·√((M−1)/T) − ε)² / ((M−1)/T)`。
证明与 `l1_tail_threshold` 同骨架（PART A ∑X² ≤ Nv 与 PART B 的
S-Cauchy 均常数无关），常数仅经 `r := (1/2)·√v` 与
`exp_l1_ge_sharp` 进入 PART C。在 ε = 0 时本界给 **1/4**
（`l1_tail_zero_sharp`）；正阈值处它仍是较弱的未平移提取。
`ShiftedTail.lean` 保留阈值对二阶矩的修正，半均值尺度可将 `1/16`
提升到 `1/13`。本声明不认证最优总体尾概率或完整必要采样预算。 -/
theorem l1_tail_threshold_sharp [NeZero M] [NeZero T] (hM2 : 2 ≤ M) (hTM : M ≤ T)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hthr : ε ≤ (1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))) :
    ((1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)) - ε) ^ 2
      / (((M - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ recordProb M T {f : Fin T → Fin M |
      ε < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  classical
  set X : (Fin T → Fin M) → ℝ :=
    fun f => ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)| with hX
  set S : Finset (Fin T → Fin M) := Finset.univ.filter (fun f => ε < X f)
    with hS
  set N : ℝ := (M : ℝ) ^ T with hN
  set v : ℝ := ((M - 1 : ℕ) : ℝ) / (T : ℝ) with hv
  set r : ℝ := (1 / 2) * Real.sqrt v with hr

  have hMn : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hTn : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := by rw [hN]; exact pow_pos hMn T
  have hN0 : N ≠ 0 := ne_of_gt hNpos
  have hvpos : (0 : ℝ) < v := by
    rw [hv]; apply div_pos <;> [exact_mod_cast (by omega : (0:ℕ) < M - 1); exact hTn]

  have hset : ({f : Fin T → Fin M | ε < X f} : Set (Fin T → Fin M))
      = (↑S : Set (Fin T → Fin M)) := by
    ext f; simp [hS, hX]
  rw [hset, recordProb_eq_card_finset]

  -- ===== PART A: ∑ X² ≤ N·v（同 l1_tail_second_moment）=====
  have hsum2 : ∑ f : Fin T → Fin M, (X f) ^ 2 ≤ N * v := by
    have hper : ∀ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      intro f
      have hcs := ExplicitLaw.sum_sq_le_card_sum_sq
        (fun i : Fin M => |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|)
      rw [Finset.sum_congr rfl (fun i _ => sq_abs _)] at hcs
      exact hcs
    have hDi : ∀ i : Fin M, ∑ f : Fin T → Fin M,
        (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      intro i
      have hE := exp_sq_dev_eq (M := M) (T := T) i
      unfold expRecord at hE
      have h2 := (div_eq_iff hN0).mp hE
      rw [mul_comm] at h2
      exact h2
    have hstep1 : ∑ f : Fin T → Fin M, (X f) ^ 2
        ≤ (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2 := by
      refine le_trans (Finset.sum_le_sum (fun f _ => hper f)) ?_
      rw [← Finset.mul_sum]
    have hstep2 : (M : ℝ) * ∑ f : Fin T → Fin M, ∑ i : Fin M,
            (countAt M T f i / (T : ℝ) - 1 / (M : ℝ)) ^ 2
        = (M : ℝ) * ∑ i : Fin M,
            N * (((M - 1 : ℕ) : ℝ) / ((M : ℝ) ^ 2 * (T : ℝ))) := by
      rw [Finset.sum_comm]
      exact congrArg ((M : ℝ) * ·) (Finset.sum_congr rfl (fun i _ => hDi i))
    refine le_trans hstep1 ?_
    rw [hstep2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_two, hv]
    field_simp
    exact le_rfl

  -- ===== PART B: 事件分拆（S 上 Cauchy + 二阶矩 + 补集 ε 界）=====
  have hcsS : (∑ f ∈ S, X f) ^ 2
      ≤ ((Finset.card S : ℕ) : ℝ) * ∑ f ∈ S, X f * X f :=
    sum_sq_finset_le S X
  have hS2le : ∑ f ∈ S, X f * X f ≤ N * v := by
    have heq : ∑ f ∈ S, X f * X f = ∑ f ∈ S, (X f) ^ 2 :=
      Finset.sum_congr rfl (fun f _ => (pow_two (X f)).symm)
    rw [heq]
    have hsplit2 := Finset.sum_add_sum_compl S (fun f => (X f) ^ 2)
    have hcomplnn : (0 : ℝ) ≤ ∑ f ∈ Sᶜ, (X f) ^ 2 :=
      Finset.sum_nonneg (fun f _ => sq_nonneg _)
    have hS_le_all : ∑ f ∈ S, (X f) ^ 2
        ≤ ∑ f : Fin T → Fin M, (X f) ^ 2 := by
      linarith [hsplit2, hcomplnn]
    exact le_trans hS_le_all hsum2
  have hcardSnn : (0 : ℝ) ≤ ((Finset.card S : ℕ) : ℝ) := by positivity
  have hcsS' : (∑ f ∈ S, X f) ^ 2 ≤ ((Finset.card S : ℕ) : ℝ) * (N * v) :=
    le_trans hcsS (mul_le_mul_of_nonneg_left hS2le hcardSnn)
  have hXnn : (0 : ℝ) ≤ ∑ f ∈ S, X f :=
    Finset.sum_nonneg (fun f _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hsqS : ((∑ f ∈ S, X f) / N) ^ 2
      ≤ v * (((Finset.card S : ℕ) : ℝ) / N) := by
    field_simp
    nlinarith [hcsS', hNpos, hvpos, hcardSnn]
  have hsplit : ∑ f : Fin T → Fin M, X f = (∑ f ∈ S, X f) + ∑ f ∈ Sᶜ, X f :=
    (Finset.sum_add_sum_compl S X).symm

  -- ===== PART C: 联立（一般 ε：w ≥ r − ε）=====
  have hEXle : (∑ f : Fin T → Fin M, X f) / N
      ≤ ε + (∑ f ∈ S, X f) / N := by
    rw [hsplit, add_div]
    have hcompl : ∀ f ∈ Sᶜ, X f ≤ ε := by
      intro f hf
      simp only [Finset.mem_compl, hS, Finset.mem_filter, Finset.mem_univ,
        true_and, not_lt] at hf
      exact hf
    have hScN : (∑ f ∈ Sᶜ, X f) / N ≤ ε := by
      have h1 : (∑ f ∈ Sᶜ, X f) ≤ ((Finset.card Sᶜ : ℕ) : ℝ) * ε := by
        calc (∑ f ∈ Sᶜ, X f) ≤ (∑ f ∈ Sᶜ, ε) :=
              Finset.sum_le_sum (fun f hf => hcompl f hf)
          _ = ((Finset.card Sᶜ : ℕ) : ℝ) * ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.card Sᶜ : ℕ) : ℝ) ≤ N := by
        have hc := Finset.card_le_card (Finset.subset_univ Sᶜ)
        rw [Finset.card_univ, card_recordSpace] at hc
        rw [hN]
        exact_mod_cast hc
      rw [div_le_iff₀ hNpos]
      nlinarith [h1, hcard, hNpos, hε]
    linarith [hScN, hNpos]
  have hEX' := exp_l1_ge_sharp hM2 hTM
  unfold expRecord at hEX'
  have hwnn : (0 : ℝ) ≤ (∑ f ∈ S, X f) / N := by
    apply div_nonneg hXnn (le_of_lt hNpos)
  have hrnn : (0 : ℝ) ≤ r := by
    rw [hr]; positivity
  have hw : r - ε ≤ (∑ f ∈ S, X f) / N := by
    linarith [hEX', hEXle]
  have hre : (0 : ℝ) ≤ r - ε := by linarith

  -- ===== PART D: 平方展开（(r−ε)² ≤ w² ≤ v·p）=====
  have hw2 : (r - ε) ^ 2 ≤ ((∑ f ∈ S, X f) / N) ^ 2 :=
    sq_le_sq' (by linarith : -((∑ f ∈ S, X f) / N) ≤ r - ε) hw
  have hsq1 : (r - ε) ^ 2 ≤ v * (((Finset.card S : ℕ) : ℝ) / N) :=
    le_trans hw2 hsqS
  rw [div_le_iff₀ hvpos, mul_comm]
  exact hsq1


/-- **ε = 0 的二阶矩顶点·锐化版（-14 轮）**：对 2 ≤ M ≤ T，
`P[ℓ₁ > 0] ≥ 1/4`——`l1_tail_threshold_sharp` 在 ε = 0 的特化，
较 `l1_tail_zero` 的 1/512 提升 128×。覆盖范围（如实）：
δ ∈ (0, 1/4]；方法边界与依赖见 `l1_tail_threshold_sharp`。 -/
theorem l1_tail_zero_sharp [NeZero M] [NeZero T] (hM2 : 2 ≤ M) (hTM : M ≤ T) :
    (1 / 4) ≤ recordProb M T {f : Fin T → Fin M |
      0 < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} := by
  have h := l1_tail_threshold_sharp hM2 hTM (ε := 0) (by norm_num)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  simp only [sub_zero] at h
  set v : ℝ := ((M - 1 : ℕ) : ℝ) / (T : ℝ) with hv
  have hvpos : (0 : ℝ) < v := by
    rw [hv]; apply div_pos <;>
      [exact_mod_cast (by omega : (0:ℕ) < M - 1);
       exact Nat.cast_pos.mpr (by omega)]
  have hvn : v ≠ 0 := ne_of_gt hvpos
  have hsq : ((1 / 2) * Real.sqrt v) ^ 2 = v / 4 := by
    have hvsq : Real.sqrt v * Real.sqrt v = v :=
      Real.mul_self_sqrt (le_of_lt hvpos)
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
      Real.mul_self_sqrt (by norm_num)
    rw [pow_two]
    field_simp
    nlinarith [hvsq, h2sq]
  rw [show (1 : ℝ) / 4 = ((1 / 2) * Real.sqrt v) ^ 2 / v by
      rw [hsq]; field_simp]
  exact h


end Anticoncentration

end Qatlib.QuantumParameterGeneration
