module

public import QuantumMachineLearning.ExtremalForrelationStream.Upper
public import QuantumMachineLearning.ExtremalForrelationStream.Walsh
import all QuantumMachineLearning.ExtremalForrelationStream.Upper
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF

/-!
# A five-pass one-bit witness in dimension two

-/

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section
open scoped BigOperators

def e2 : Address 2 := (basis 0, wz 2)

/-- The dimension-two basis address has a nonzero first coordinate. -/
private theorem e2_ne_zero : e2 ≠ zeroAddress 2 := by
  intro h
  have he := congrArg (fun x : Address 2 => x.1 0) h
  simp [e2, basis, zeroAddress] at he

/-- The dimension-two basis address has self-pairing one. -/
private theorem dot_e2 : dot e2 e2 = true := by
  simp [dot, e2, wordDot_basis, basis, wordDot_zero]

def firstZero : Key 2 := (false,zeroAddress 2)
def firstBasis : Key 2 := (false,e2)
def secondZero : Key 2 := (true,zeroAddress 2)
def secondBasis : Key 2 := (true,e2)

def fivePassDecision : Decision (Key 2) :=
  .test firstZero false ⟨false,[secondZero]⟩
    (.test firstBasis false ⟨true,[secondBasis]⟩ (.leaf ⟨true,[secondZero]⟩))

private def orderKeys (order : Equiv.Perm (Key 2)) : List (Key 2) :=
  (List.finRange _).map ((Fintype.equivFin (Key 2)).symm.trans order)

/-- A permutation lists the dimension-two keys without repetition. -/
private theorem orderKeys_nodup (order : Equiv.Perm (Key 2)) : (orderKeys order).Nodup :=
  (List.nodup_finRange _).map ((Fintype.equivFin (Key 2)).symm.trans order).injective

/-- Every key appears in the list given by a permutation. -/
private theorem mem_orderKeys (order : Equiv.Perm (Key 2)) (k : Key 2) : k ∈ orderKeys order := by
  unfold orderKeys
  let e := (Fintype.equivFin (Key 2)).symm.trans order
  exact List.mem_map.mpr ⟨e.symm k, List.mem_finRange _, e.apply_symm_apply k⟩

/-- An xor pass combines the initial state with the parity of its inputs. -/
private theorem fold_par {κ : Type*} (f : κ → Bool) (l : List κ) (q : Bool) :
    l.foldl (fun q k => Bool.xor q (f k)) q = Bool.xor q (parity f l) := by
  induction l generalizing q with
  | nil => simp [parity]
  | cons k l ih => simp only [List.foldl_cons, ih, parity, List.foldr_cons, Bool.xor_assoc]

/-- On a list without repetitions, a singleton mask contributes at most one selected bit. -/
private theorem parity_at {κ : Type*} [DecidableEq κ] (target : κ) (f : κ → Bool)
    (l : List κ) (hn : l.Nodup) :
    parity (fun k => if k = target then f k else false) l =
      if target ∈ l then f target else false := by
  induction l with
  | nil => simp [parity]
  | cons k l ih =>
    rw [List.nodup_cons] at hn
    have hi := ih hn.2
    change Bool.xor (if k = target then f k else false)
      (parity (fun a => if a = target then f a else false) l) = _
    rw [hi]
    by_cases he : k = target
    · subst k
      simp [hn.1]
    · simp [he, Ne.symm he]

private def xorPass (s : Seed 2) (order : Equiv.Perm (Key 2)) (targets : List (Key 2))
    (q : Bool) : Bool :=
  (orderKeys order).foldl (fun q k => Bool.xor q (if k ∈ targets then value s k else false)) q

private def resetPass (s : Seed 2) (order : Equiv.Perm (Key 2)) (target : Key 2)
    (b q : Bool) : Bool :=
  (orderKeys order).foldl (fun q k => if k = target ∧ value s k = false then b else q) q

/-- A reset changes the final state exactly when the selected false record is present. -/
private theorem reset_fold {κ : Type*} [DecidableEq κ] (x : κ → Bool) (target : κ)
    (l : List κ) (b q : Bool) :
    l.foldl (fun q k => if k = target ∧ x k = false then b else q) q =
      if target ∈ l ∧ x target = false then b else q := by
  induction l generalizing q with
  | nil => simp
  | cons k l ih =>
    simp only [List.foldl_cons, ih]
    by_cases h : k = target
    · subst k
      cases x target <;> simp
    · simp [h, Ne.symm h]

/-- A complete reset pass implements the test at the selected key. -/
private theorem reset_end (s : Seed 2) (order : Equiv.Perm (Key 2)) (target : Key 2)
    (b q : Bool) :
    resetPass s order target b q = if value s target = false then b else q := by
  rw [resetPass, reset_fold]
  simp [mem_orderKeys order target]

/-- A complete pass with a singleton mask xors in the selected record. -/
private theorem xor_single (s : Seed 2) (order : Equiv.Perm (Key 2)) (target : Key 2) (q : Bool) :
    xorPass s order [target] q = Bool.xor q (value s target) := by
  unfold xorPass
  rw [fold_par]
  simp only [List.mem_singleton]
  rw [parity_at _ _ _ (orderKeys_nodup order), ite_eq_left (mem_orderKeys order target)]

/-- A complete pass with a two-key mask xors in both distinct records. -/
private theorem xor_pair (s : Seed 2) (order : Equiv.Perm (Key 2)) (u v : Key 2)
    (h : u ≠ v) (q : Bool) :
    xorPass s order [u,v] q = Bool.xor q (Bool.xor (value s u) (value s v)) := by
  unfold xorPass
  rw [fold_par]
  rw [show (fun k => if k ∈ [u,v] then value s k else false) =
    (fun k => Bool.xor (if k = u then value s k else false) (if k = v then value s k else false)) by
      funext k
      by_cases hu : k = u <;> by_cases hv : k = v <;> simp_all]
  rw [parity_xor, parity_at _ _ _ (orderKeys_nodup order), parity_at _ _ _ (orderKeys_nodup order),
    ite_eq_left (mem_orderKeys order u), ite_eq_left (mem_orderKeys order v)]

/-- The five full passes, each with an arbitrary permutation. The sole state is a bit. -/
def fivePassPredict (s : Seed 2) (order : Fin 5 → Equiv.Perm (Key 2)) : Bool :=
  xorPass s (order 4) [secondZero]
    (resetPass s (order 3) firstZero false
      (xorPass s (order 2) [secondZero,secondBasis]
        (resetPass s (order 1) firstBasis true
          (xorPass s (order 0) [secondZero,secondBasis] true))))

/-- For any five stream orders, the five passes implement the given decision list. -/
theorem fivePass_eval (s : Seed 2) (order : Fin 5 → Equiv.Perm (Key 2)) :
    fivePassPredict s order = fivePassDecision.eval (value s) := by
  have hne : secondZero ≠ secondBasis := fun h => e2_ne_zero (congrArg Prod.snd h).symm
  simp only [fivePassPredict, xor_single, xor_pair _ _ _ _ hne, reset_end, fivePassDecision,
    Decision.eval, Leaf.eval, parity, List.foldr_cons, List.foldr_nil]
  cases value s firstZero <;> cases value s firstBasis <;>
    cases value s secondZero <;> cases value s secondBasis <;> rfl

/-- The dimension-two decision list has signed correlation `3/8` times the seed count. -/
private theorem fivePassCorr :
    decisionCorr [] fivePassDecision = 3 * (Fintype.card (Seed 2) : ℚ) / 8 := by
  simp only [fivePassDecision, decisionCorr_test, decisionCorr_leaf]
  simp only [leaf_expand, leafCorr_nil]
  change signQ false * ((corr [secondZero] + signQ false * corr [firstZero,secondZero]) / 2) +
    (signQ true * (((corr [secondBasis] + signQ true * corr [firstZero,secondBasis]) / 2 +
      signQ false * ((corr [firstBasis,secondBasis] + signQ true *
        corr [firstZero,firstBasis,secondBasis]) / 2)) / 2) +
    signQ true * (((corr [secondZero] + signQ true * corr [firstZero,secondZero]) / 2 +
      signQ true * ((corr [firstBasis,secondZero] + signQ true *
        corr [firstZero,firstBasis,secondZero]) / 2)) / 2)) = _
  rw [corr_zero_odd_length [secondZero] rfl, corr_zero_odd_length [secondBasis] rfl,
    corr_zero_odd_length [firstZero,firstBasis,secondBasis] rfl,
    corr_zero_odd_length [firstZero,firstBasis,secondZero] rfl]
  simp [firstZero, firstBasis, secondZero, secondBasis, cross_corr, dot_zero,
    dot_comm (zeroAddress 2), dot_e2, signQ]
  ring

/-- The five-pass one-bit witness wins on exactly 11/16 of the frozen seeds in dimension 2. -/
theorem fivePass_m2 (order : Fin 5 → Equiv.Perm (Key 2)) :
    16 * (∑ s : Seed 2, if fivePassPredict s order = s.sign then (1 : ℚ) else 0) =
      11 * (Fintype.card (Seed 2) : ℚ) := by
  have h := fivePassCorr
  simp only [decisionCorr, gated_nil, ← fivePass_eval _ order,
    sign_product_eq, total, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] at h
  linarith

end

end ExtremalForrelationStream
