module

public import QuantumMachineLearning.Papers.LearningExperiments21.TwoQubitProcessCircuit

/-!
# Parity fan-in on the replacement bank

Each gate uses one Pauli support site as a control and the common pivot
as target. The environment bits provide records of the original
configurations.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (permMatrix CNOT cnotFlip cnot_unitary)
open Qatlib.Concepts.CircuitLang.WirePerm (permId permComp permBijAct)

noncomputable section
@[expose] public section

/-- The ordered CNOT on two actual process wires. -/
def cnotProcessGate {Wire : Type*} (u v : Wire) (huv : u ≠ v) : TwoQubitProcessGate Wire :=
  ⟨u, v, huv, ⟨CNOT, cnot_unitary⟩⟩

/-- An embedded CNOT toggles just the target bit when the control bit is set. -/
theorem cnotProcessGate_matrix {Wire : Type*} [Fintype Wire] [DecidableEq Wire]
    (u v : Wire) (huv : u ≠ v) :
    (cnotProcessGate u v huv).matrix =
      permMatrix (fun y : Wire → Bool => Function.update y v (y v ^^ y u)) := by
  ext x y
  rw [TwoQubitProcessGate.matrix_apply]
  have h : x = Function.update y v (y v ^^ y u) ↔
      (∀ w, w ≠ u → w ≠ v → x w = y w) ∧
        (x u, x v) = (y u, y v ^^ y u) := by
    constructor
    · intro he
      subst x
      exact ⟨fun w _ hw => Function.update_of_ne hw _ _,
        Prod.ext (Function.update_of_ne huv _ _) (Function.update_self _ _ _)⟩
    · rintro ⟨hrest, hpair⟩
      funext w
      by_cases hwv : w = v
      · subst w
        rw [Function.update_self]
        exact congrArg Prod.snd hpair
      · rw [Function.update_of_ne hwv]
        by_cases hwu : w = u
        · subst w
          exact congrArg Prod.fst hpair
        · exact hrest w hwu hwv
  change (if ∀ w, w ≠ u → w ≠ v → x w = y w then (1 : ℂ) else 0) *
      (if (x u, x v) = (y u, y v ^^ y u) then 1 else 0) =
    (if x = Function.update y v (y v ^^ y u) then 1 else 0)
  rw [if_congr h rfl rfl]
  by_cases hrest : ∀ w, w ≠ u → w ≠ v → x w = y w
  · rw [ite_eq_left hrest, one_mul]
    rw [if_congr (show (_ ∧ _) ↔ _ from ⟨And.right, fun hp => ⟨hrest, hp⟩⟩) rfl rfl]
  · rw [ite_eq_right hrest, zero_mul, ite_eq_right (fun hp => hrest hp.1)]

/-- The list of CNOTs from all indicated controls into a distinct common target. -/
def parityFanInWord {Wire : Type*} (pivot : Wire) (controls : List {u : Wire // u ≠ pivot}) :
    List (TwoQubitProcessGate Wire) :=
  controls.map fun u => cnotProcessGate u.val pivot u.property

/-- The XOR of the Boolean control values in the indicated list. -/
def parityFanInValue {Wire : Type*} {pivot : Wire} (x : Wire → Bool) :
    List {u : Wire // u ≠ pivot} → Bool
  | [] => false
  | u :: us => x u.val ^^ parityFanInValue x us

/-- The word contains exactly one two-qubit gate per listed control. -/
@[simp] theorem parityFanInWord_length {Wire : Type*} (pivot : Wire)
    (controls : List {u : Wire // u ≠ pivot}) :
    (parityFanInWord pivot controls).length = controls.length := by
  simp [parityFanInWord]

private theorem parityFanInValue_update {Wire : Type*} [DecidableEq Wire]
    (pivot : Wire) (controls : List {u : Wire // u ≠ pivot}) (x : Wire → Bool) (b : Bool) :
    parityFanInValue (Function.update x pivot b) controls = parityFanInValue x controls := by
  induction controls with
  | nil => rfl
  | cons u us ih =>
    simp only [parityFanInValue, Function.update_of_ne u.property, ih]

/-- The actual ordered CNOT word toggles the pivot by the XOR of the indicated controls. -/
theorem parityFanInWord_matrix {Wire : Type*} [Fintype Wire] [DecidableEq Wire]
    (pivot : Wire) (controls : List {u : Wire // u ≠ pivot}) :
    twoQubitProcessWord (parityFanInWord pivot controls) =
      permMatrix (fun x => Function.update x pivot (x pivot ^^ parityFanInValue x controls)) := by
  induction controls with
  | nil => simp [parityFanInWord, twoQubitProcessWord, parityFanInValue, permId]
  | cons u us ih =>
    change twoQubitProcessWord (parityFanInWord pivot us) *
      (cnotProcessGate u.val pivot u.property).matrix = _
    rw [ih, cnotProcessGate_matrix, permComp]
    congr 1
    funext x
    simp only [Function.comp_apply, parityFanInValue_update, parityFanInValue,
      Function.update_self, Function.update_idem, Bool.xor_assoc]

/-- The corresponding global basis permutation is its own inverse. -/
def parityFanInPermutation {Wire : Type*} [DecidableEq Wire]
    (pivot : Wire) (controls : List {u : Wire // u ≠ pivot}) :
    (Wire → Bool) ≃ (Wire → Bool) :=
  let run := fun x : Wire → Bool => Function.update x pivot (x pivot ^^ parityFanInValue x controls)
  Function.Involutive.toPerm run (by
    intro x
    simp only [run, parityFanInValue_update, Function.update_self, Function.update_idem,
      Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Function.update_eq_self])

/-- The parity word acts on all amplitude vectors by the inverse basis permutation. -/
theorem parityFanInWord_mulVec {Wire : Type*} [Fintype Wire] [DecidableEq Wire]
    (pivot : Wire) (controls : List {u : Wire // u ≠ pivot}) (φ : (Wire → Bool) → ℂ)
    (x : Wire → Bool) :
    (twoQubitProcessWord (parityFanInWord pivot controls) *ᵥ φ) x =
      φ (parityFanInPermutation pivot controls x) := by
  rw [parityFanInWord_matrix]
  exact permBijAct (parityFanInPermutation pivot controls) φ x

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
