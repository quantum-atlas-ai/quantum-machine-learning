module

public import QuantumMachineLearning.ExtremalForrelationStream.Model
import all QuantumMachineLearning.ExtremalForrelationStream.Model
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section

open scoped BigOperators

/-- The sign represented by a bit. -/
def pm (b : Bool) : ℤ := if b then -1 else 1

/-- Xor of bits becomes multiplication of their integer signs. -/
theorem pm_xor (a b : Bool) : pm (Bool.xor a b) = pm a * pm b := by
  cases a <;> cases b <;> decide

/-- Complementing a bit negates its integer sign. -/
theorem pm_not (a : Bool) : pm (!a) = -pm a := by cases a <;> decide

/-- Each integer sign squares to one. -/
theorem pm_sq (a : Bool) : pm a * pm a = 1 := by cases a <;> decide

def wz (m : ℕ) : Word m := fun _ => false

def wx {m : ℕ} (x y : Word m) : Word m := fun i => Bool.xor (x i) (y i)

def basis {m : ℕ} (i : Fin m) : Word m := fun j => decide (i = j)

/-- Factoring out the initial bit leaves the xor fold from zero. -/
private theorem fold_xor {ι : Type*} (l : List ι) (f : ι → Bool) (a : Bool) :
    l.foldl (fun b i => Bool.xor b (f i)) a =
      Bool.xor a (l.foldl (fun b i => Bool.xor b (f i)) false) := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [ih (Bool.xor a (f i)), ih (Bool.xor false (f i))]
    cases a <;> cases f i <;> cases l.foldl (fun b j => Bool.xor b (f j)) false <;> rfl

/-- The xor fold distributes over pointwise xor of its inputs. -/
private theorem fold_pair {ι : Type*} (l : List ι) (f g : ι → Bool) :
    l.foldl (fun b i => Bool.xor b (Bool.xor (f i) (g i))) false =
      Bool.xor (l.foldl (fun b i => Bool.xor b (f i)) false)
        (l.foldl (fun b i => Bool.xor b (g i)) false) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [fold_xor _ _ (Bool.xor (f i) (g i)), fold_xor _ _ (f i), fold_xor _ _ (g i), ih]
    cases f i <;> cases g i <;>
      cases l.foldl (fun b j => Bool.xor b (f j)) false <;>
      cases l.foldl (fun b j => Bool.xor b (g j)) false <;> rfl

/-- The binary dot product of words is symmetric. -/
theorem wordDot_comm {m : ℕ} (x y : Word m) : wordDot x y = wordDot y x := by
  unfold wordDot
  simp only [Bool.and_comm (x _) (y _)]

/-- The word dot product is additive in its first argument. -/
theorem wordDot_add {m : ℕ} (x y z : Word m) :
    wordDot (wx x y) z = Bool.xor (wordDot x z) (wordDot y z) := by
  unfold wordDot
  calc
    _ = (List.finRange m).foldl
          (fun b i => Bool.xor b (Bool.xor (x i && z i) (y i && z i))) false := by
      congr 1
      funext b i
      unfold wx
      cases x i <;> cases y i <;> cases z i <;> rfl
    _ = _ := fold_pair ..

/-- Pairing any word with the zero word gives zero. -/
theorem wordDot_zero {m : ℕ} (x : Word m) : wordDot x (wz m) = false := by
  unfold wordDot wz
  simp only [Bool.and_false, Bool.xor_false]
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

/-- On a list without repetitions, the basis fold selects the matching coordinate. -/
private theorem fold_basis {m : ℕ} (i : Fin m) (x : Word m) (l : List (Fin m))
    (h : l.Nodup) :
    l.foldl (fun b j => Bool.xor b (basis i j && x j)) false =
      if i ∈ l then x i else false := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.nodup_cons] at h
    simp only [List.foldl_cons, Bool.false_xor]
    rw [fold_xor _ _ (basis i j && x j), ih h.2]
    by_cases e : i = j
    · subst j
      simp [basis, h.1]
    · simp [basis, e]

/-- Pairing with a basis word reads the corresponding coordinate. -/
theorem wordDot_basis {m : ℕ} (i : Fin m) (x : Word m) :
    wordDot (basis i) x = x i := by
  unfold wordDot
  rw [fold_basis i x _ (List.nodup_finRange m)]
  simp

/-- There are `2^m` Boolean words of length `m`. -/
theorem cardWord (m : ℕ) : Fintype.card (Word m) = 2^m := by
  simp [Word]

def shiftWord {m : ℕ} (a : Word m) : Word m ≃ Word m where
  toFun x := wx x a
  invFun x := wx x a
  left_inv x := by
    funext i
    change Bool.xor (Bool.xor (x i) (a i)) (a i) = x i
    cases x i <;> cases a i <;> rfl
  right_inv x := by
    funext i
    change Bool.xor (Bool.xor (x i) (a i)) (a i) = x i
    cases x i <;> cases a i <;> rfl

def shiftAddress {m : ℕ} (a : Address m) : Address m ≃ Address m :=
  Equiv.prodCongr (shiftWord a.1) (shiftWord a.2)

/-- The address pairing is symmetric. -/
theorem dot_comm {m : ℕ} (x y : Address m) : dot x y = dot y x := by
  simp only [dot, wordDot_comm x.1 y.1, wordDot_comm x.2 y.2]

/-- The address pairing is additive in its first argument. -/
theorem dot_add {m : ℕ} (x y z : Address m) :
    dot (add x y) z = Bool.xor (dot x z) (dot y z) := by
  change Bool.xor (wordDot (wx x.1 y.1) z.1) (wordDot (wx x.2 y.2) z.2) = _
  simp only [dot, wordDot_add]
  generalize wordDot x.1 z.1 = p, wordDot y.1 z.1 = q
  generalize wordDot x.2 z.2 = r, wordDot y.2 z.2 = s
  cases p <;> cases q <;> cases r <;> cases s <;> rfl

/-- Two addresses with zero xor are equal. -/
theorem add_cancel {m : ℕ} {x y : Address m} (h : add x y = zeroAddress m) : x = y := by
  have cancel (a b : Bool) : Bool.xor a b = false → a = b := by
    cases a <;> cases b <;> decide
  apply Prod.ext
  · funext i
    have e := congrArg (fun a : Address m => a.1 i) h
    change Bool.xor (x.1 i) (y.1 i) = false at e
    exact cancel _ _ e
  · funext i
    have e := congrArg (fun a : Address m => a.2 i) h
    change Bool.xor (x.2 i) (y.2 i) = false at e
    exact cancel _ _ e

/-- Pairing any address with the zero address gives zero. -/
theorem dot_zero {m : ℕ} (x : Address m) : dot x (zeroAddress m) = false := by
  change Bool.xor (wordDot x.1 (wz m)) (wordDot x.2 (wz m)) = false
  simp [wordDot_zero]

/-- The integer character sum over words vanishes except at zero. -/
theorem sum_word_character {m : ℕ} (x : Word m) :
    (∑ y : Word m, pm (wordDot x y)) = if x = wz m then (2 : ℤ)^m else 0 := by
  by_cases h : x = wz m
  · subst x
    simp [wordDot_comm (wz m), wordDot_zero, pm]
  · have hi : ∃ i, x i = true := by
      by_contra! hn
      apply h
      funext i
      cases hx : x i <;> simp_all [wz]
    obtain ⟨i, hi⟩ := hi
    rw [ite_eq_right h]
    have he := (shiftWord (basis i)).sum_comp (fun y => pm (wordDot x y))
    change (∑ y : Word m, pm (wordDot x (wx y (basis i)))) = _ at he
    simp only [wordDot_comm x, wordDot_add, wordDot_basis, hi, pm_xor] at he
    change (∑ y : Word m, pm (wordDot y x) * (-1)) = _ at he
    rw [← Finset.sum_mul] at he
    rw [show (∑ y : Word m, pm (wordDot y x)) = ∑ y : Word m, pm (wordDot x y) by
      exact Finset.sum_congr rfl fun y _ => congrArg pm (wordDot_comm y x)] at he
    omega

/-- The first table at the origin reads the phase at the zero word. -/
theorem zero_value {m : ℕ} (s : Seed m) :
    value s (false, zeroAddress m) = s.phase (wz m) := by
  unfold value
  simp only [Bool.false_eq_true, ↓reduceIte, s.dual.property.1]
  change Bool.xor (Bool.xor (wordDot (wz m) (wz m))
    (Bool.xor (wordDot (wz m) s.shift.1) (wordDot (wz m) s.shift.2)))
    (s.phase (wz m)) = _
  simp [wordDot_comm (wz m), wordDot_zero]

/-- The address character sum is the product of the two word character sums. -/
theorem sum_address_character {m : ℕ} (x : Address m) :
    (∑ y : Address m, pm (dot x y)) = if x = zeroAddress m then (2 : ℤ)^m * 2^m else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [dot, pm_xor]
  rw [show (∑ u : Word m, ∑ v : Word m, pm (wordDot x.1 u) * pm (wordDot x.2 v)) =
    (∑ u : Word m, pm (wordDot x.1 u)) * (∑ v : Word m, pm (wordDot x.2 v)) by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => (Finset.mul_sum ..).symm)]
  simp only [sum_word_character]
  have h : x = zeroAddress m ↔ x.1 = wz m ∧ x.2 = wz m := Prod.ext_iff
  by_cases h₁ : x.1 = wz m <;> by_cases h₂ : x.2 = wz m <;> simp [h, h₁, h₂]

/-- An address orthogonal to every address is zero. -/
theorem dot_nondegenerate {m : ℕ} {x : Address m}
    (h : ∀ y, dot x y = false) : x = zeroAddress m := by
  apply Prod.ext
  · funext i
    simpa [dot, zeroAddress, wordDot_zero, wordDot_comm x.1, wordDot_basis] using
      h (basis i, wz m)
  · funext i
    simpa [dot, zeroAddress, wordDot_zero, wordDot_comm x.2, wordDot_basis] using
      h (wz m, basis i)

/-- The second permutation of a dual pair preserves address addition. -/
theorem dual_add_right {m : ℕ} (d : DualPair m) (x y : Address m) :
    d.val.2 (add x y) = add (d.val.2 x) (d.val.2 y) := by
  apply add_cancel
  apply dot_nondegenerate
  intro z
  obtain ⟨w, rfl⟩ := d.val.1.surjective z
  rw [dot_add, dot_comm (d.val.2 (add x y)), dot_comm (add (d.val.2 x) (d.val.2 y)),
    dot_comm (d.val.1 w) (add (d.val.2 x) (d.val.2 y)), dot_add,
    dot_comm (d.val.2 x), dot_comm (d.val.2 y), d.property.2, d.property.2, d.property.2,
    dot_comm w (add x y), dot_add, dot_comm x w, dot_comm y w]
  simp

/-- The sum of the second table, in the exact seed model from the question. -/
theorem sum_second_value {m : ℕ} (s : Seed m) :
    (∑ y : Address m, pm (value s (true, y))) =
      (2 : ℤ)^m * pm (s.phase (wz m)) * pm s.sign := by
  let e := (shiftAddress s.shift).trans s.dual.val.2
  have he := e.sum_comp (fun q : Address m =>
    pm (Bool.xor (Bool.xor (wordDot q.1 q.2) (s.phase q.1)) s.sign))
  change (∑ y : Address m, pm (value s (true, y))) = _ at he
  rw [he, Fintype.sum_prod_type]
  simp only [pm_xor, ← Finset.sum_mul, sum_word_character]
  rw [Finset.sum_eq_single (wz m)]
  · simp
  · intro u _ hu
    simp [hu]
  · simp

end

end ExtremalForrelationStream
