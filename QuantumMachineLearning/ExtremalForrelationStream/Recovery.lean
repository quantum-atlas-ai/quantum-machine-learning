module

public import QuantumMachineLearning.ExtremalForrelationStream.Characters
import all QuantumMachineLearning.ExtremalForrelationStream.Characters
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact two-bit recovery from the classical forrelation stream

-/

set_option autoImplicit false

namespace ExtremalForrelationStream

public noncomputable section

open scoped BigOperators

/-- Encode a residue in the four-state finite register. -/
def encode (r : ZMod 3) : Fin 4 := ⟨r.val, lt_trans (ZMod.val_lt r) (by decide)⟩

/-- Casting the encoded register index back to `ZMod 3` recovers the residue. -/
@[simp] theorem decode_encode (r : ZMod 3) : ((encode r).val : ZMod 3) = r :=
  ZMod.natCast_zmod_val r

/-- The register fold adds all listed record contributions to its initial residue. -/
private theorem fold_contributions {m : ℕ} {ι : Type*} (l : List ι) (key : ι → Key m)
    (s : Seed m) (r : ZMod 3) :
    l.foldl (fun state i => encode ((state.val : ZMod 3) +
      contribution (key i) (value s (key i)))) (encode r) =
    encode (r + (l.map fun i => contribution (key i) (value s (key i))).sum) := by
  induction l generalizing r with
  | nil => simp
  | cons i l ih => simp only [List.foldl_cons, decode_encode, ih, List.map_cons,
      List.sum_cons, add_assoc]

/-- Summing the list of finite indices equals summing over the finite type. -/
private theorem sum_finRange {n : ℕ} (f : Fin n → ZMod 3) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]

/-- The residue computed by one complete scan, before the answer map. -/
def residue {m : ℕ} (s : Seed m) : ZMod 3 :=
  (2 : ZMod 3)^m * (pm (s.phase (wz m)) : ZMod 3) * (pm s.sign : ZMod 3) +
    if s.phase (wz m) then 2 * (2 : ZMod 3)^m else 0

/-- The contributions of all frozen keys sum to the predicted residue. -/
private theorem sum_contributions {m : ℕ} (s : Seed m) :
    (∑ key : Key m, contribution key (value s key)) = residue s := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h0 : (∑ x : Address m, contribution (false, x) (value s (false, x))) =
      if s.phase (wz m) then 2 * (2 : ZMod 3)^m else 0 := by
    rw [Finset.sum_eq_single (zeroAddress m)]
    · simp [contribution, zero_value]
    · intro x _ hx
      simp [contribution, hx]
    · simp
  have h1 : (∑ x : Address m, contribution (true, x) (value s (true, x))) =
      ((∑ x : Address m, pm (value s (true, x))) : ZMod 3) := by
    apply Finset.sum_congr rfl
    intro x _
    cases value s (true, x) <;> simp [contribution, pm]
  rw [h0, h1]
  rw [← Int.cast_sum, sum_second_value]
  push_cast
  unfold residue
  ac_rfl

/-- The frozen fold, with any initial residue. The state is valid at each step. -/
theorem fold_residue {m : ℕ} (trial : Trial m) (r : ZMod 3) :
    (List.finRange (Fintype.card (Key m))).foldl (fun state i =>
      let k := trial.2 ((Fintype.equivFin (Key m)).symm i)
      (modThreeMachine m).step i.val state k (value trial.1 k)) (encode r) =
    encode (r + residue trial.1) := by
  let key := (Fintype.equivFin (Key m)).symm.trans trial.2
  change (List.finRange (Fintype.card (Key m))).foldl
    (fun state i => encode ((state.val : ZMod 3) +
      contribution (key i) (value trial.1 (key i)))) (encode r) = _
  rw [fold_contributions, sum_finRange]
  rw [key.sum_comp (fun k => contribution k (value trial.1 k)), sum_contributions]

/-- A power of two modulo three is either one or two. -/
theorem pow_two_cases (m : ℕ) :
    (2 : ZMod 3)^m = 1 ∨ (2 : ZMod 3)^m = 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases ih with h | h <;> rw [pow_succ, h] <;> decide

/-- The frozen two-bit machine recovers the seed sign for every stream permutation. -/
theorem exactTwoBitRecovery : ExactTwoBitRecovery := by
  intro m trial
  unfold predictSign
  change (modThreeMachine m).answer
    ((List.finRange (Fintype.card (Key m))).foldl _ (encode 0)) = trial.1.sign
  rw [fold_residue, zero_add]
  change decide (((encode (residue trial.1)).val : ZMod 3) ≠ (2 : ZMod 3)^m) = _
  rw [decode_encode]
  unfold residue
  rcases pow_two_cases m with h | h <;> rw [h] <;>
    cases trial.1.phase (wz m) <;> cases trial.1.sign <;> decide

/-- The exact recovery theorem at a given trial, with the frozen predicate unfolded. -/
theorem exactTwoBitRecovery_at (m : ℕ) (trial : Trial m) :
    predictSign (modThreeMachine m) trial = trial.1.sign :=
  exactTwoBitRecovery m trial

end

end ExtremalForrelationStream
