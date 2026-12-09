module

public import QuantumMachineLearning.ExtremalForrelationStream.Recovery
import all QuantumMachineLearning.ExtremalForrelationStream.Characters
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.Ring.RingNF

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section
open scoped BigOperators

/-- Uniform sum over the frozen seed type, with rational codomain. -/
def total {m : ℕ} (f : Seed m → ℚ) : ℚ := ∑ s, f s

def signQ (b : Bool) : ℚ := if b then -1 else 1

/-- Xor of bits becomes multiplication of their rational signs. -/
theorem signQ_xor (a b : Bool) : signQ (Bool.xor a b) = signQ a * signQ b := by
  cases a <;> cases b <;> norm_num [signQ]

/-- Complementing a bit negates its rational sign. -/
theorem signQ_not (a : Bool) : signQ (!a) = -signQ a := by cases a <;> norm_num [signQ]

/-- Each rational sign has absolute value one. -/
theorem abs_signQ (a : Bool) : |signQ a| = 1 := by cases a <;> norm_num [signQ]

def parity {ι : Type*} (f : ι → Bool) (l : List ι) : Bool :=
  l.foldr (fun i b => Bool.xor (f i) b) false

/-- The parity of a pointwise xor is the xor of the two parities. -/
theorem parity_xor {ι : Type*} (f g : ι → Bool) (l : List ι) :
    parity (fun i => Bool.xor (f i) (g i)) l = Bool.xor (parity f l) (parity g l) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [parity, List.foldr_cons] at ih ⊢
    rw [ih]
    cases f i <;> cases g i <;>
      cases l.foldr (fun i b => Bool.xor (f i) b) false <;>
      cases l.foldr (fun i b => Bool.xor (g i) b) false <;> rfl

/-- A constant false input has false parity on every list. -/
theorem parity_false {ι : Type*} (l : List ι) : parity (fun _ => false) l = false := by
  induction l with
  | nil => rfl
  | cons i l ih => simpa only [parity, List.foldr_cons, Bool.false_xor] using ih

def seedEquiv (m : ℕ) :
    Seed m ≃ DualPair m × Address m × (Word m → Bool) × Bool where
  toFun s := (s.dual, s.shift, s.phase, s.sign)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance dualFintype (m : ℕ) : Fintype (DualPair m) := Fintype.ofFinite _

/-- A seed sum expands into sums over the dual pair, shift, phase, and sign. -/
theorem total_seed {m : ℕ} (f : Seed m → ℚ) :
    total f = ∑ d : DualPair m, ∑ a : Address m, ∑ h : Word m → Bool, ∑ b : Bool,
      f ⟨d, a, h, b⟩ := by
  unfold total
  rw [← (seedEquiv m).symm.sum_comp f]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  rfl

/-- For a second-table key, the shift changes the phase coordinate by the shifted first word. -/
theorem phaseCoord_eq {m : ℕ} (d : DualPair m) (a : Address m) (k : Key m) :
    (if k.1 then (d.val.2 (add k.2 a)).1 else (d.val.1 k.2).2) =
      wx (if k.1 then (d.val.2 k.2).1 else (d.val.1 k.2).2)
        (if k.1 then (d.val.2 a).1 else wz m) := by
  cases k.1
  · simp
    funext i
    simp [wx, wz]
  · simp only [↓reduceIte, dual_add_right]
    rfl

def phaseCoord {m : ℕ} (d : DualPair m) (a : Address m) (k : Key m) : Word m :=
  if k.1 then (d.val.2 (add k.2 a)).1 else (d.val.1 k.2).2

def baseCoord {m : ℕ} (d : DualPair m) (k : Key m) : Word m :=
  if k.1 then (d.val.2 k.2).1 else (d.val.1 k.2).2

def coordSum {m : ℕ} (f : Key m → Word m) (l : List (Key m)) : Word m :=
  fun i => parity (fun k => f k i) l

/-- An odd number of second-table keys leaves one copy of the shift in the coordinate sum. -/
theorem coordSum_shift {m : ℕ} (d : DualPair m) (a : Address m) (l : List (Key m))
    (hl : parity Prod.fst l = true) :
    coordSum (phaseCoord d a) l = wx (coordSum (baseCoord d) l) (d.val.2 a).1 := by
  funext i
  have eq : (fun k : Key m => phaseCoord d a k i) =
      fun k => Bool.xor (baseCoord d k i) (k.1 && (d.val.2 a).1 i) := by
    funext k
    rw [phaseCoord, phaseCoord_eq]
    cases hk : k.1 <;> simp [hk, wx, wz, baseCoord]
  unfold coordSum wx
  rw [eq, parity_xor]
  cases (d.val.2 a).1 i
  · simp [parity_false]
  · simp [hl]

/-- Changing the phase function xors the record bit by its value at the phase coordinate. -/
theorem value_flip_phase {m : ℕ} (d : DualPair m) (a : Address m) (h g : Word m → Bool)
    (b : Bool) (k : Key m) :
    value ⟨d, a, fun u => Bool.xor (h u) (g u), b⟩ k =
      Bool.xor (value ⟨d, a, h, b⟩ k) (g (phaseCoord d a k)) := by
  rcases k with ⟨j, x⟩
  cases j
  · simp only [value, phaseCoord, ↓reduceIte, Bool.false_eq_true]
    exact (Bool.xor_assoc _ _ _).symm
  · simp only [value, phaseCoord, ↓reduceIte]
    generalize wordDot (d.val.2 (add x a)).1 (d.val.2 (add x a)).2 = p
    generalize h (d.val.2 (add x a)).1 = q
    generalize g (d.val.2 (add x a)).1 = r
    cases p <;> cases q <;> cases r <;> cases b <;> rfl

/-- Flipping the label flips exactly the second-table records. -/
theorem value_flip_sign {m : ℕ} (d : DualPair m) (a : Address m) (h : Word m → Bool)
    (b : Bool) (k : Key m) :
    value ⟨d, a, h, !b⟩ k = Bool.xor (value ⟨d, a, h, b⟩ k) k.1 := by
  rcases k with ⟨j, x⟩
  cases j
  · simp only [value, ↓reduceIte, Bool.false_eq_true, Bool.xor_false]
  · simp only [value, ↓reduceIte, Bool.xor_true]
    generalize wordDot (d.val.2 (add x a)).1 (d.val.2 (add x a)).2 = p
    generalize h (d.val.2 (add x a)).1 = q
    cases p <;> cases q <;> cases b <;> rfl

def phaseFlip {m : ℕ} (g : Word m → Bool) : (Word m → Bool) ≃ (Word m → Bool) where
  toFun h := fun u => Bool.xor (h u) (g u)
  invFun h := fun u => Bool.xor (h u) (g u)
  left_inv h := by
    funext u
    change Bool.xor (Bool.xor (h u) (g u)) (g u) = h u
    cases h u <;> cases g u <;> rfl
  right_inv h := by
    funext u
    change Bool.xor (Bool.xor (h u) (g u)) (g u) = h u
    cases h u <;> cases g u <;> rfl

/-- A phase tilt with odd parity pairs the summands with their negatives. -/
private theorem phase_sum_cancel {m : ℕ} (d : DualPair m) (a : Address m) (b : Bool)
    (l : List (Key m)) (g : Word m → Bool)
    (hg : parity (fun k => g (phaseCoord d a k)) l = true) :
    (∑ h : Word m → Bool, signQ b * signQ (parity (value ⟨d, a, h, b⟩) l)) = 0 := by
  have he := (phaseFlip g).sum_comp
    (fun h => signQ b * signQ (parity (value ⟨d, a, h, b⟩) l))
  change (∑ h : Word m → Bool, signQ b *
    signQ (parity (value ⟨d, a, fun u => Bool.xor (h u) (g u), b⟩) l)) = _ at he
  have hv (h : Word m → Bool) : value ⟨d,a,fun u => Bool.xor (h u) (g u),b⟩ =
      (fun k => Bool.xor (value ⟨d,a,h,b⟩ k) (g (phaseCoord d a k))) :=
    funext (value_flip_phase d a h g b)
  simp only [hv, parity_xor, hg, signQ_xor] at he
  change (∑ h : Word m → Bool, signQ b * (signQ (parity (value ⟨d, a, h, b⟩) l) * (-1))) = _ at he
  simp only [mul_neg, mul_one, Finset.sum_neg_distrib] at he
  linarith

def corr {m : ℕ} (l : List (Key m)) : ℚ :=
  total fun s => signQ s.sign * signQ (parity (value s) l)

/-- An even second-table parity makes the signed correlation vanish by label reversal. -/
theorem corr_zero_even_second {m : ℕ} (l : List (Key m)) (hl : parity Prod.fst l = false) :
    corr l = 0 := by
  unfold corr
  rw [total_seed]
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro h _
  rw [Fintype.sum_bool]
  have he : parity (value ⟨d, a, h, true⟩) l = parity (value ⟨d, a, h, false⟩) l := by
    change parity (value ⟨d, a, h, !false⟩) l = _
    rw [show value ⟨d,a,h,!false⟩ = (fun k => Bool.xor (value ⟨d,a,h,false⟩ k) k.1)
      from funext (value_flip_sign d a h false), parity_xor, hl, Bool.xor_false]
  rw [he]
  norm_num [signQ]
  split <;> norm_num

/-- An odd total parity makes the signed correlation vanish by flipping all phase bits. -/
theorem corr_zero_odd_length {m : ℕ} (l : List (Key m))
    (hl : parity (fun _ => true) l = true) : corr l = 0 := by
  unfold corr
  rw [total_seed]
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ => phase_sum_cancel d a b l (fun _ => true) hl

/-- The rational seed count factors into the counts of its four components. -/
theorem cardSeedQ (m : ℕ) :
    (Fintype.card (Seed m) : ℚ) =
      (Fintype.card (DualPair m) : ℚ) * (2 : ℚ)^m * (2 : ℚ)^m *
        (Fintype.card (Word m → Bool) : ℚ) * 2 := by
  rw [Fintype.card_congr (seedEquiv m)]
  simp [Address, Fintype.card_prod, Nat.cast_pow]
  ring

/-- A phase tilt by a coordinate forces a unique admissible shift first half. -/
theorem corr_abs_le {m : ℕ} (l : List (Key m)) :
    |corr l| ≤ (Fintype.card (Seed m) : ℚ) / (2 : ℚ)^m := by
  cases hl : parity Prod.fst l
  · rw [corr_zero_even_second l hl, abs_zero]
    exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by decide : (0 : ℚ) ≤ 2) _)
  · unfold corr
    rw [total_seed]
    have hd (d : DualPair m) :
        |∑ a : Address m, ∑ h : Word m → Bool, ∑ b : Bool,
          signQ b * signQ (parity (value ⟨d, a, h, b⟩) l)| ≤
          (2 : ℚ)^m * (Fintype.card (Word m → Bool) : ℚ) * 2 := by
      let f (a : Address m) := ∑ h : Word m → Bool, ∑ b : Bool,
        signQ b * signQ (parity (value ⟨d, a, h, b⟩) l)
      change |∑ a : Address m, f a| ≤ _
      rw [← d.val.2.symm.sum_comp f, Fintype.sum_prod_type]
      have hz (u v : Word m) (hu : u ≠ coordSum (baseCoord d) l) :
          f (d.val.2.symm (u, v)) = 0 := by
        let a := d.val.2.symm (u, v)
        have ha : (d.val.2 a).1 = u := by simp [a]
        have ne : coordSum (phaseCoord d a) l ≠ wz m := by
          rw [coordSum_shift d a l hl, ha]
          intro hh
          apply hu
          funext i
          have hi := congrFun hh i
          change Bool.xor (coordSum (baseCoord d) l i) (u i) = false at hi
          have hx (a b : Bool) : Bool.xor a b = false → b = a := by
            cases a <;> cases b <;> decide
          exact hx _ _ hi
        obtain ⟨i, hi⟩ : ∃ i, coordSum (phaseCoord d a) l i = true := by
          by_contra! h
          apply ne
          funext i
          cases hh : coordSum (phaseCoord d a) l i <;> simp_all [wz]
        unfold f
        change (∑ h : Word m → Bool, ∑ b : Bool,
          signQ b * signQ (parity (value ⟨d, a, h, b⟩) l)) = 0
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun b _ => phase_sum_cancel d a b l (fun z => z i) hi
      rw [Finset.sum_eq_single (coordSum (baseCoord d) l)]
      · calc
          _ ≤ ∑ _ : Word m, (Fintype.card (Word m → Bool) : ℚ) * 2 := by
            apply (Finset.abs_sum_le_sum_abs _ _).trans
            apply Finset.sum_le_sum
            intro v _
            unfold f
            apply (Finset.abs_sum_le_sum_abs _ _).trans
            have hb (h : Word m → Bool) :
                |∑ b : Bool, signQ b * signQ (parity (value ⟨d, d.val.2.symm
                  (coordSum (baseCoord d) l, v), h, b⟩) l)| ≤ (2 : ℚ) := by
              apply (Finset.abs_sum_le_sum_abs _ _).trans
              simp [abs_mul, abs_signQ]
            refine (Finset.sum_le_sum fun h _ => hb h).trans_eq ?_
            simp
          _ = _ := by simp [Nat.cast_pow]; ring
      · intro u _ hu
        simp [hz u _ hu]
      · simp
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine (Finset.sum_le_sum fun d _ => hd d).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cardSeedQ]
    apply le_of_eq
    apply (eq_div_iff (pow_ne_zero m (by decide : (2 : ℚ) ≠ 0))).2
    ring

end

end ExtremalForrelationStream
