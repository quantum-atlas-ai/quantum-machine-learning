module

public import QuantumMachineLearning.ExtremalForrelationStream.Moments
import all QuantumMachineLearning.ExtremalForrelationStream.Moments
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section
open scoped BigOperators

/-- Integer Walsh identity, with the two tables and the label from the frozen seed. -/
theorem walsh_first {m : ℕ} (s : Seed m) (y : Address m) :
    (∑ x : Address m, pm (value s (false,x)) * pm (dot x y)) =
      (2 : ℤ)^m * pm s.sign * pm (value s (true,y)) := by
  rcases s with ⟨d,a,h,b⟩
  let w := d.val.2 (add y a)
  have combine (p q r t : Bool) :
      Bool.xor (Bool.xor (Bool.xor p q) r) t = Bool.xor (Bool.xor p (Bool.xor t q)) r := by
    cases p <;> cases q <;> cases r <;> cases t <;> rfl
  have hterm (x : Address m) :
      pm (value ⟨d,a,h,b⟩ (false,x)) * pm (dot x y) =
        pm (wordDot (d.val.1 x).1 (wx (d.val.1 x).2 w.1)) *
        (pm (wordDot (d.val.1 x).2 w.2) * pm (h (d.val.1 x).2)) := by
    have hd : dot x (add y a) = Bool.xor (dot x y) (dot x a) := by
      rw [dot_comm x, dot_add, dot_comm y x, dot_comm a x]
    rw [value_first, ← pm_xor, combine, ← hd, ← d.property.2 x (add y a)]
    change pm (Bool.xor (Bool.xor (wordDot (d.val.1 x).1 (d.val.1 x).2)
      (Bool.xor (wordDot (d.val.1 x).1 w.1) (wordDot (d.val.1 x).2 w.2)))
      (h (d.val.1 x).2)) = _
    rw [wordDot_comm (d.val.1 x).1 (wx _ _), wordDot_add,
      wordDot_comm (d.val.1 x).2 (d.val.1 x).1, wordDot_comm w.1 (d.val.1 x).1]
    simp only [pm_xor]
    ring
  simp only [hterm]
  have he := d.val.1.sum_comp (fun z : Address m =>
    pm (wordDot z.1 (wx z.2 w.1)) * (pm (wordDot z.2 w.2) * pm (h z.2)))
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_mul]
  have hc (v : Word m) :
      (∑ u : Word m, pm (wordDot u (wx v w.1))) = if v = w.1 then (2 : ℤ)^m else 0 := by
    have hn : wx v w.1 = wz m ↔ v = w.1 := by
      constructor
      · intro h0
        exact congrArg Prod.fst (add_cancel (x := (v,wz m)) (y := (w.1,wz m)) (by
          apply Prod.ext h0
          rfl))
      · rintro rfl
        funext i
        simp [wx, wz]
    have hh := sum_word_character (wx v w.1)
    simpa only [wordDot_comm _ (wx v w.1), hn] using hh
  simp only [hc]
  rw [Finset.sum_eq_single w.1]
  · rw [value_second]
    change (if w.1 = w.1 then (2 : ℤ)^m else 0) *
      (pm (wordDot w.1 w.2) * pm (h w.1)) =
      (2 : ℤ)^m * pm b * pm (Bool.xor (Bool.xor (wordDot w.1 w.2) (h w.1)) b)
    simp only [ite_true, pm_xor]
    have hb := pm_sq b
    calc
      _ = ((2 : ℤ)^m * (pm (wordDot w.1 w.2) * pm (h w.1))) * 1 := by ring
      _ = _ := by rw [← hb]; ring
  · intro v _ hv
    simp [hv]
  · simp

/-- A first-table key and a second-table key have the signed correlation given by their binary pairing. -/
theorem cross_corr {m : ℕ} (x y : Address m) :
    corr [(false,x),(true,y)] = (Fintype.card (Seed m) : ℚ) * signQ (dot x y) / 2^m := by
  have hw (s : Seed m) :
      (∑ z : Address m, signQ (value s (false,z)) * signQ (dot z y)) =
        (2 : ℚ)^m * signQ s.sign * signQ (value s (true,y)) := by
    simpa only [signQ_cast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum] using
      congrArg (fun z : ℤ => (z : ℚ)) (walsh_first s y)
  have ht : (2 : ℚ)^m * corr [(false,x),(true,y)] =
      ∑ z : Address m, signQ (dot z y) * moment [(false,x),(false,z)] := by
    unfold corr moment total
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    simp only [parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, signQ_xor]
    rw [show (∑ z : Address m, signQ (dot z y) *
      (signQ (value s (false,x)) * signQ (value s (false,z)))) =
      signQ (value s (false,x)) * (∑ z : Address m, signQ (value s (false,z)) * signQ (dot z y)) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring, hw]
    ring
  rw [Finset.sum_eq_single x] at ht
  · have he : moment [(false,x),(false,x)] = Fintype.card (Seed m) := by
      unfold moment total
      simp [parity, signQ]
    rw [he] at ht
    apply (eq_div_iff (pow_ne_zero m (by decide : (2 : ℚ) ≠ 0))).2
    nlinarith
  · intro z _ hz
    rw [moment_pair _ _ (fun e => hz (congrArg Prod.snd e).symm), mul_zero]
  · simp

end

end ExtremalForrelationStream
