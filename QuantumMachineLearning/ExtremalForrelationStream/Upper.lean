module

public import QuantumMachineLearning.ExtremalForrelationStream.Moments
public import QuantumMachineLearning.ExtremalForrelationStream.WidthTwo
import all QuantumMachineLearning.ExtremalForrelationStream.Cylinders
import all QuantumMachineLearning.ExtremalForrelationStream.WidthTwo
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF

/-!
# The one-bit success bound for extremal forrelation

-/

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section
open scoped BigOperators

def decisionCorr {m : ℕ} (C : List (Key m × Bool)) (d : Decision (Key m)) : ℚ :=
  total (gated C (fun s => signQ s.sign * signQ (d.eval (value s))))

/-- A test splits the correlation into its two disjoint branches. -/
theorem decisionCorr_test {m : ℕ} (C : List (Key m × Bool)) (k : Key m) (b : Bool)
    (p : Leaf (Key m)) (d : Decision (Key m)) :
    decisionCorr C (.test k b p d) =
      decisionCorr ((k,b) :: C) (.leaf p) + decisionCorr ((k,!b) :: C) d := by
  unfold decisionCorr total
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have he : value s k = b ∨ value s k = !b := by
    cases b <;> cases value s k <;> simp
  rcases he with he | he <;> simp [gated, gate, he, Decision.eval]

/-- A parity leaf contributes its conditional parity sum times its constant sign. -/
theorem decisionCorr_leaf {m : ℕ} (C : List (Key m × Bool)) (p : Leaf (Key m)) :
    decisionCorr C (.leaf p) = signQ p.bit * leafCorr C p.inputs := by
  unfold decisionCorr leafCorr total
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Decision.eval, Leaf.eval, signQ_xor, gated]
  ring

/-- A leaf with at least one condition satisfies the single-leaf upper bound. -/
theorem decisionCorr_leaf_le {m : ℕ} (C : List (Key m × Bool)) (k : Key m) (b : Bool)
    (p : Leaf (Key m)) :
    decisionCorr ((k,b) :: C) (.leaf p) ≤ (Fintype.card (Seed m) : ℚ) / (2 * (2 : ℚ)^m) := by
  calc
    _ ≤ |decisionCorr ((k,b) :: C) (.leaf p)| := le_abs_self _
    _ = |leafCorr ((k,b) :: C) p.inputs| := by
      rw [decisionCorr_leaf, abs_mul, abs_signQ, one_mul]
    _ ≤ _ := leafCorr_nonempty k b C p.inputs

/-- Three distinct tested keys restrict the contribution to at most one eighth of the seeds. -/
theorem decisionCorr_three_le {m : ℕ} (d : Decision (Key m)) (k j i : Key m)
    (b c e : Bool) (hkj : k ≠ j) (hki : k ≠ i) (hji : j ≠ i) :
    decisionCorr [(k,b),(j,c),(i,e)] d ≤ (Fintype.card (Seed m) : ℚ) / 8 := by
  unfold decisionCorr total
  have h : ∀ s : Seed m,
      gated [(k,b),(j,c),(i,e)] (fun s => signQ s.sign * signQ (d.eval (value s))) s ≤
        gate k b s * gate j c s * gate i e s := by
    intro s
    have hs : signQ s.sign * signQ (d.eval (value s)) ≤ 1 := by
      cases s.sign <;> cases d.eval (value s) <;> norm_num [signQ]
    have hgate (l : Key m) (a : Bool) : 0 ≤ gate l a s := by unfold gate; split <;> norm_num
    simpa only [gated, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_assoc] using
      mul_le_mul_of_nonneg_left hs
        (mul_nonneg (hgate k b) (mul_nonneg (hgate j c) (hgate i e)))
  exact (Finset.sum_le_sum fun s _ => h s).trans_eq (three_gate_total k j i b c e hkj hki hji)

/-- Three initial leaves and the remaining branch bound any list with distinct tests. -/
theorem decisionCorr_bound {m : ℕ} (d : Decision (Key m)) (hn : d.keys.Nodup) :
    decisionCorr [] d ≤
      3 * ((Fintype.card (Seed m) : ℚ) / (2 * (2 : ℚ)^m)) +
      (Fintype.card (Seed m) : ℚ) / 8 := by
  let B := (Fintype.card (Seed m) : ℚ) / (2 * (2 : ℚ)^m)
  let R := (Fintype.card (Seed m) : ℚ) / 8
  have hB : 0 ≤ B :=
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by decide) (pow_nonneg (by decide) _))
  have hR : 0 ≤ R := div_nonneg (Nat.cast_nonneg _) (by decide)
  change _ ≤ 3 * B + R
  cases d with
  | leaf p =>
    calc
      _ ≤ |decisionCorr [] (.leaf p)| := le_abs_self _
      _ = |corr p.inputs| := by rw [decisionCorr_leaf, abs_mul, abs_signQ, one_mul, leafCorr_nil]
      _ ≤ 2 * B := (corr_abs_le p.inputs).trans_eq (by dsimp [B]; ring)
      _ ≤ _ := by linarith
  | test i b p d =>
    rw [decisionCorr_test]
    have hi : decisionCorr [(i,b)] (.leaf p) ≤ B := decisionCorr_leaf_le [] i b p
    cases d with
    | leaf q =>
      have h := decisionCorr_leaf_le [] i (!b) q
      change _ ≤ B at h
      linarith
    | test j c q d =>
      rw [decisionCorr_test]
      have hj : decisionCorr [(j,c),(i,!b)] (.leaf q) ≤ B :=
        decisionCorr_leaf_le [(i,!b)] j c q
      cases d with
      | leaf r =>
        have h := decisionCorr_leaf_le [(i,!b)] j (!c) r
        change _ ≤ B at h
        linarith
      | test k e r d =>
        rw [decisionCorr_test]
        have hk : decisionCorr [(k,e),(j,!c),(i,!b)] (.leaf r) ≤ B :=
          decisionCorr_leaf_le [(j,!c),(i,!b)] k e r
        simp only [Decision.keys, List.nodup_cons, List.mem_cons] at hn
        have hkj : k ≠ j := fun h => hn.2.1 (Or.inl h.symm)
        have hki : k ≠ i := fun h => hn.1 (Or.inr (Or.inl h.symm))
        have hji : j ≠ i := fun h => hn.1 (Or.inl h.symm)
        have ht : decisionCorr [(k,!e),(j,!c),(i,!b)] d ≤ R :=
          decisionCorr_three_le d k j i (!e) (!c) (!b) hkj hki hji
        linarith

/-- Transport through `finTwoEquiv` commutes with the machine's state fold. -/
private theorem fold_state {m : ℕ} (machine : Machine m 1) (x : Key m → Bool)
    (e : Fin (Fintype.card (Key m)) ≃ Key m) (l : List (Fin (Fintype.card (Key m))))
    (start : Fin (2^1)) :
    l.foldl (fun q i => finTwoEquiv (machine.step i.val (finTwoEquiv.symm q) (e i) (x (e i))))
      (finTwoEquiv start) =
      finTwoEquiv (l.foldl (fun q i => machine.step i.val q (e i) (x (e i))) start) := by
  induction l generalizing start with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, Equiv.symm_apply_apply, ih]

/-- A fixed order turns the one-bit machine into a decision list with distinct tested keys. -/
theorem machine_decision {m : ℕ} (machine : Machine m 1) (order : Equiv.Perm (Key m)) :
    ∃ d : Decision (Key m), d.keys.Nodup ∧
      ∀ s : Seed m, d.eval (value s) = predictSign machine (s,order) := by
  let e := (Fintype.equivFin (Key m)).symm.trans order
  let I := List.finRange (Fintype.card (Key m))
  let step (i : Fin (Fintype.card (Key m))) (q v : Bool) :=
    finTwoEquiv (machine.step i.val (finTwoEquiv.symm q) (e i) v)
  let schedule := (I.map fun i => (e i, step i)).reverse
  let d := compile (finTwoEquiv machine.initial) schedule
  let ans (q : Bool) := machine.answer (finTwoEquiv.symm q)
  let f (p : Leaf (Key m)) : Leaf (Key m) :=
    if ans false = ans true then ⟨ans false, []⟩ else ⟨Bool.xor (ans false) p.bit, p.inputs⟩
  refine ⟨d.mapLeaves f, ?_, ?_⟩
  · rw [Decision.keys_mapLeaves]
    apply (compile_keys _ _).nodup
    simp only [schedule, List.map_reverse, List.map_map]
    apply List.nodup_reverse.mpr
    exact (List.nodup_finRange _).map e.injective
  · intro s
    have he (p : Leaf (Key m)) : (f p).eval (value s) = ans (p.eval (value s)) := by
      by_cases h : ans false = ans true
      · rw [show f p = ⟨ans false, []⟩ by simp [f, h]]
        have hconst (q : Bool) : ans false = ans q := by
          cases q
          · rfl
          · exact h
        simpa only [Leaf.eval, parity, List.foldr_nil, Bool.xor_false] using
          hconst (p.eval (value s))
      · have hstep (q : Bool) : ans q = Bool.xor (ans false) q := by
          cases q
          · simp
          · generalize e₀ : ans false = b
            generalize e₁ : ans true = c
            rw [e₀, e₁] at h
            cases b <;> cases c <;> simp_all
        rw [show f p = ⟨Bool.xor (ans false) p.bit, p.inputs⟩ by simp [f, h]]
        change Bool.xor (Bool.xor (ans false) p.bit) (parity (value s) p.inputs) =
          ans (Bool.xor p.bit (parity (value s) p.inputs))
        rw [hstep (Bool.xor p.bit (parity (value s) p.inputs)), Bool.xor_assoc]
    rw [Decision.eval_mapLeaves (value s) f ans he]
    unfold d
    rw [compile_eval]
    simp only [schedule, List.foldr_reverse, List.foldl_map, step, fold_state, ans, Equiv.symm_apply_apply]
    rfl

/-- Every fixed permutation satisfies the same signed-correlation bound. -/
theorem fixed_order_correlation {m : ℕ} (hm : 3 ≤ m) (machine : Machine m 1)
    (order : Equiv.Perm (Key m)) :
    total (fun s => signQ s.sign * signQ (predictSign machine (s,order))) ≤
      5 * (Fintype.card (Seed m) : ℚ) / 16 := by
  obtain ⟨d, hn, hd⟩ := machine_decision machine order
  have h := decisionCorr_bound d hn
  simp only [decisionCorr, gated_nil, hd] at h
  have hK : (8 : ℚ) ≤ 2^m := by
    have hh := pow_le_pow_right₀ (show (1 : ℚ) ≤ 2 by norm_num) hm
    norm_num at hh ⊢
    exact hh
  have hN : 0 ≤ (Fintype.card (Seed m) : ℚ) := Nat.cast_nonneg _
  have hD : (Fintype.card (Seed m) : ℚ) / (2 * (2 : ℚ)^m) ≤
      (Fintype.card (Seed m) : ℚ) / 16 :=
    div_le_div_of_nonneg_left hN (by norm_num) (by linarith)
  linarith

/-- A signed prediction product equals twice the success indicator minus one. -/
theorem sign_product_eq {p b : Bool} :
    signQ b * signQ p = 2 * (if p = b then (1 : ℚ) else 0) - 1 := by
  cases p <;> cases b <;> norm_num [signQ]

/-- The frozen win count equals the sum of its indicators in the rationals. -/
theorem trial_wins_eq_sum {m bits : ℕ} (machine : Machine m bits) :
    (wins machine : ℚ) =
      ∑ t : Trial m, (if predictSign machine t = t.1.sign then (1 : ℚ) else 0) := by
  unfold wins
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The requested random-order 21/32 bound in integer cross-multiplied form. -/
theorem oneBitRandomOrderBound {m : ℕ} (hm : 3 ≤ m) (machine : Machine m 1) :
    32 * wins machine ≤ 21 * Fintype.card (Trial m) := by
  have h (order : Equiv.Perm (Key m)) :
      32 * (∑ s : Seed m, if predictSign machine (s,order) = s.sign then (1 : ℚ) else 0) ≤
        21 * (Fintype.card (Seed m) : ℚ) := by
    have hc := fixed_order_correlation hm machine order
    simp only [total, sign_product_eq, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
    linarith
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset (Equiv.Perm (Key m))))
    (fun order _ => h order)
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hf : (32 : ℚ) * wins machine ≤ 21 * Fintype.card (Trial m) := by
    rw [trial_wins_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fintype.card_prod, Nat.cast_mul]
    nlinarith
  exact_mod_cast hf

private def identityDual (m : ℕ) : DualPair m :=
  ⟨(Equiv.refl _, Equiv.refl _), rfl, fun _ _ => rfl⟩

/-- The frozen strict `2/3` conjecture holds with starting dimension three. -/
theorem oneBitRandomOrder : OneBitRandomOrderConjecture := by
  refine ⟨3, by decide, ?_⟩
  intro m hm machine
  let t : Trial m := (⟨identityDual m, zeroAddress m, fun _ => false, false⟩, Equiv.refl _)
  let _ : Nonempty (Trial m) := ⟨t⟩
  have hp : 0 < Fintype.card (Trial m) := Fintype.card_pos
  have h := oneBitRandomOrderBound hm machine
  omega

/-- The strict one-bit upper bound in the unfolded form of the frozen predicate. -/
theorem oneBitRandomOrder_lt_two_thirds :
    ∃ start : ℕ, 0 < start ∧ ∀ m ≥ start, ∀ machine : Machine m 1,
      3 * wins machine < 2 * Fintype.card (Trial m) :=
  oneBitRandomOrder

end

end ExtremalForrelationStream
