module

public import QuantumMachineLearning.ExtremalForrelationStream.Cylinders
import all QuantumMachineLearning.ExtremalForrelationStream.Cylinders
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section
open scoped BigOperators

/-- The first-table value expands into the pairing, shift, and phase bits. -/
theorem value_first {m : ℕ} (d : DualPair m) (a : Address m) (h : Word m → Bool)
    (b : Bool) (x : Address m) :
    value ⟨d,a,h,b⟩ (false,x) =
      Bool.xor (Bool.xor (wordDot (d.val.1 x).1 (d.val.1 x).2) (dot x a)) (h (d.val.1 x).2) := by
  simp [value]

/-- The second-table value expands into the shifted pairing, phase, and label bits. -/
theorem value_second {m : ℕ} (d : DualPair m) (a : Address m) (h : Word m → Bool)
    (b : Bool) (x : Address m) :
    value ⟨d,a,h,b⟩ (true,x) =
      Bool.xor (Bool.xor (wordDot (d.val.2 (add x a)).1 (d.val.2 (add x a)).2)
        (h (d.val.2 (add x a)).1)) b := by
  simp [value]

def moment {m : ℕ} (l : List (Key m)) : ℚ := total (fun s => signQ (parity (value s) l))

/-- A finite sum is zero when a permutation negates its summands. -/
private theorem zero_of_negates {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℚ)
    (h : ∀ x, f (e x) = -f x) : (∑ x, f x) = 0 := by
  have he := e.sum_comp f
  simp only [h, Finset.sum_neg_distrib] at he
  linarith

/-- An odd record product has zero sum by flipping all phase bits. -/
theorem moment_odd {m : ℕ} (l : List (Key m))
    (hl : parity (fun _ => true) l = true) : moment l = 0 := by
  unfold moment
  rw [total_seed]
  apply Finset.sum_eq_zero
  intro d _
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro b _
  apply zero_of_negates (phaseFlip (fun _ => true))
  intro h
  change signQ (parity (value ⟨d,a,fun u => Bool.xor (h u) true,b⟩) l) = _
  rw [show value ⟨d,a,fun u => Bool.xor (h u) true,b⟩ =
    (fun k => Bool.xor (value ⟨d,a,h,b⟩ k) true) from
      funext (value_flip_phase d a h (fun _ => true) b), parity_xor, hl, Bool.xor_true, signQ_not]

/-- A record product with odd second-table parity has zero sum by flipping the label. -/
theorem moment_mixed {m : ℕ} (l : List (Key m))
    (hl : parity Prod.fst l = true) : moment l = 0 := by
  unfold moment
  rw [total_seed]
  refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun h _ => ?_
  apply zero_of_negates Equiv.boolNot
  intro b
  change signQ (parity (value ⟨d,a,h,!b⟩) l) = _
  rw [show value ⟨d,a,h,!b⟩ = (fun k => Bool.xor (value ⟨d,a,h,b⟩ k) k.1)
    from funext (value_flip_sign d a h b), parity_xor, hl, Bool.xor_true, signQ_not]

/-- Common phase and label bits cancel in the xor of two values. -/
private theorem sxor_cancel (a b c d : Bool) :
    Bool.xor (Bool.xor (Bool.xor a c) b) (Bool.xor (Bool.xor d c) b) = Bool.xor a d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The rational sign is the cast of the corresponding integer sign. -/
theorem signQ_cast (a : Bool) : signQ a = (pm a : ℚ) := by cases a <;> decide

/-- Two distinct first-table keys have zero signed product sum. -/
private theorem moment_ff {m : ℕ} (x y : Address m) (hne : x ≠ y) :
    moment [(false,x),(false,y)] = 0 := by
  unfold moment
  rw [total_seed]
  apply Finset.sum_eq_zero
  intro d _
  let c (h : Word m → Bool) :=
    signQ (Bool.xor (wordDot (d.val.1 x).1 (d.val.1 x).2) (h (d.val.1 x).2)) *
      signQ (Bool.xor (wordDot (d.val.1 y).1 (d.val.1 y).2) (h (d.val.1 y).2))
  have hterm (a : Address m) (h : Word m → Bool) (b : Bool) :
      signQ (parity (value ⟨d,a,h,b⟩) [(false,x),(false,y)]) =
        c h * signQ (dot (add x y) a) := by
    simp only [parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, value_first,
      dot_add, signQ_xor, c]
    ring
  simp only [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro h _
  simp only [Fintype.sum_bool, ← two_mul]
  have hzero : (∑ a : Address m, signQ (dot (add x y) a)) = 0 := by
    have hn : add x y ≠ zeroAddress m := fun hxy => hne (add_cancel hxy)
    simp only [signQ_cast, ← Int.cast_sum, sum_address_character, hn, ↓reduceIte, Int.cast_zero]
  rw [show (∑ a : Address m, 2 * (c h * signQ (dot (add x y) a))) =
      2 * c h * (∑ a : Address m, signQ (dot (add x y) a)) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring, hzero, mul_zero]

/-- Two distinct second-table keys have zero signed product sum. -/
private theorem moment_gg {m : ℕ} (x y : Address m) (hne : x ≠ y) :
    moment [(true,x),(true,y)] = 0 := by
  unfold moment
  rw [total_seed]
  apply Finset.sum_eq_zero
  intro d _
  let dx := d.val.2 x
  let dy := d.val.2 y
  have hx (a : Address m) : d.val.2 (add x a) = add dx (d.val.2 a) := dual_add_right d x a
  have hy (a : Address m) : d.val.2 (add y a) = add dy (d.val.2 a) := dual_add_right d y a
  by_cases he : dx.1 = dy.1
  · have hn : wx dx.2 dy.2 ≠ wz m := by
      intro h
      apply hne
      apply d.val.2.injective
      apply add_cancel
      exact Prod.ext (by
        funext i
        change Bool.xor (dx.1 i) (dy.1 i) = false
        rw [he]
        simp) h
    have hterm (a : Address m) (h : Word m → Bool) (b : Bool) :
        signQ (parity (value ⟨d,a,h,b⟩) [(true,x),(true,y)]) =
          signQ (wordDot (wx dx.2 dy.2) (wx dx.1 (d.val.2 a).1)) := by
      simp only [parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, value_second, hx, hy]
      change signQ (Bool.xor
        (Bool.xor (Bool.xor (wordDot (wx dx.1 (d.val.2 a).1) (wx dx.2 (d.val.2 a).2))
          (h (wx dx.1 (d.val.2 a).1))) b)
        (Bool.xor (Bool.xor (wordDot (wx dy.1 (d.val.2 a).1) (wx dy.2 (d.val.2 a).2))
          (h (wx dy.1 (d.val.2 a).1))) b)) = _
      rw [← he, sxor_cancel, wordDot_comm (wx dx.1 _), wordDot_comm (wx dx.1 _),
        wordDot_add, wordDot_add, wordDot_add]
      generalize wordDot dx.2 (wx dx.1 (d.val.2 a).1) = p
      generalize wordDot dy.2 (wx dx.1 (d.val.2 a).1) = q
      generalize wordDot (d.val.2 a).2 (wx dx.1 (d.val.2 a).1) = r
      cases p <;> cases q <;> cases r <;> rfl
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
    let f (a : Address m) := signQ (wordDot (wx dx.2 dy.2) (wx dx.1 (d.val.2 a).1))
    change (∑ a : Address m, (Fintype.card (Word m → Bool) : ℚ) * (2 * f a)) = 0
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hh : (∑ a, f a) = 0 := by
      rw [← d.val.2.symm.sum_comp f, Fintype.sum_prod_type]
      have hs : (∑ u : Word m, signQ (wordDot (wx dx.2 dy.2) (wx dx.1 u))) = 0 := by
        have hs' := (shiftWord dx.1).sum_comp (fun u => signQ (wordDot (wx dx.2 dy.2) u))
        have hw (u : Word m) : wx u dx.1 = wx dx.1 u := by
          funext i
          exact Bool.xor_comm _ _
        change (∑ u, signQ (wordDot (wx dx.2 dy.2) (wx u dx.1))) = _ at hs'
        rw [show (∑ u : Word m, signQ (wordDot (wx dx.2 dy.2) u)) = 0 by
          simp only [signQ_cast, ← Int.cast_sum, sum_word_character, hn, ↓reduceIte, Int.cast_zero]] at hs'
        simpa only [hw] using hs'
      simp only [f, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, hs, mul_zero]
    rw [hh, mul_zero, mul_zero]
  · apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    let p := (d.val.2 (add x a)).1
    let q := (d.val.2 (add y a)).1
    have hpq : p ≠ q := by
      intro hh
      apply he
      change (d.val.2 (add x a)).1 = (d.val.2 (add y a)).1 at hh
      rw [hx, hy] at hh
      exact (shiftWord (d.val.2 a).1).injective hh
    let g (u : Word m) := decide (u = p)
    apply zero_of_negates (phaseFlip g)
    intro h
    change signQ (parity (value ⟨d,a,fun u => Bool.xor (h u) (g u),b⟩) _) = _
    simp [value_flip_phase, parity, phaseCoord, g, p, q, Ne.symm hpq, signQ_not]

/-- Two distinct keys have zero signed product sum regardless of their table tags. -/
theorem moment_pair {m : ℕ} (k j : Key m) (hne : k ≠ j) : moment [k,j] = 0 := by
  rcases k with ⟨b,x⟩
  rcases j with ⟨c,y⟩
  cases b <;> cases c
  · exact moment_ff x y (fun h => hne (by rw [h]))
  · exact moment_mixed _ rfl
  · exact moment_mixed _ rfl
  · exact moment_gg x y (fun h => hne (by rw [h]))

/-- Each prescribed bit pattern on three distinct keys occurs on one eighth of the seeds. -/
theorem three_gate_total {m : ℕ} (k j i : Key m) (b c d : Bool)
    (hkj : k ≠ j) (hki : k ≠ i) (hji : j ≠ i) :
    total (fun s => gate k b s * gate j c s * gate i d s) = (Fintype.card (Seed m) : ℚ) / 8 := by
  have he (s : Seed m) :
      8 * (gate k b s * gate j c s * gate i d s) =
        1 + signQ b * signQ (parity (value s) [k]) +
        signQ c * signQ (parity (value s) [j]) +
        signQ d * signQ (parity (value s) [i]) +
        (signQ b * signQ c) * signQ (parity (value s) [k,j]) +
        (signQ b * signQ d) * signQ (parity (value s) [k,i]) +
        (signQ c * signQ d) * signQ (parity (value s) [j,i]) +
        (signQ b * signQ c * signQ d) * signQ (parity (value s) [k,j,i]) := by
    simp only [gate_sign, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, signQ_xor]
    ring
  have hh := Finset.sum_congr (s₁ := (Finset.univ : Finset (Seed m))) rfl (fun s _ => he s)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hh
  change 8 * total _ = (Fintype.card (Seed m) : ℚ) +
    signQ b * moment [k] + signQ c * moment [j] + signQ d * moment [i] +
    (signQ b * signQ c) * moment [k,j] + (signQ b * signQ d) * moment [k,i] +
    (signQ c * signQ d) * moment [j,i] + (signQ b * signQ c * signQ d) * moment [k,j,i] at hh
  rw [moment_odd [k] rfl, moment_odd [j] rfl, moment_odd [i] rfl, moment_pair k j hkj,
    moment_pair k i hki, moment_pair j i hji, moment_odd [k,j,i] rfl] at hh
  linarith

end

end ExtremalForrelationStream
