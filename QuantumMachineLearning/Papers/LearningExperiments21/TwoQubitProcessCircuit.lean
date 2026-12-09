module

public import Qatlib.Concepts.CircuitLang.WirePerm

/-!
# Two-qubit gates in the process-learning circuit model

Appendix F of arXiv:2112.00778v1 allows each operation to act on any two
distinct qubits. A gate contains the two wire labels and a four-dimensional
unitary. The evaluated matrix acts as identity on every complementary wire.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (TensorGate tensorGate_apply tensorGate_unitary permMatrix)
open Qatlib.Concepts.CircuitLang.WireReg (reidxUnitary reidx_apply)
open Qatlib.Concepts.CircuitLang.WirePerm (permBijUni)

noncomputable section
@[expose] public section

/-- A gate on an ordered pair of distinct qubit wires. -/
structure TwoQubitProcessGate (Wire : Type*) where
  first : Wire
  second : Wire
  distinct : first ≠ second
  gate : Matrix.unitaryGroup (Bool × Bool) ℂ

variable {Wire : Type*} [Fintype Wire] [DecidableEq Wire]

/-- A wire outside the two named endpoints of a process gate. -/
abbrev OtherWire (G : TwoQubitProcessGate Wire) :=
  {w : Wire // w ≠ G.first ∧ w ≠ G.second}

/-- Split the two selected bits from all the untouched bits. -/
def splitGateWires (G : TwoQubitProcessGate Wire) :
    (Wire → Bool) ≃ (OtherWire G → Bool) × (Bool × Bool) where
  toFun x := (fun w => x w.val, x G.first, x G.second)
  invFun x w := if h₁ : w = G.first then x.2.1 else
    if h₂ : w = G.second then x.2.2 else x.1 ⟨w, h₁, h₂⟩
  left_inv x := by
    funext w
    by_cases h₁ : w = G.first
    · simp [h₁]
    · by_cases h₂ : w = G.second
      · simp [h₂, Ne.symm G.distinct]
      · simp [h₁, h₂]
  right_inv x := by
    refine Prod.ext (funext fun w => ?_) (Prod.ext ?_ ?_)
    · simp [w.property.1, w.property.2]
    · simp
    · simp [Ne.symm G.distinct]

/-- The global matrix obtained by adjoining identity on all untouched wires. -/
def TwoQubitProcessGate.matrix (G : TwoQubitProcessGate Wire) :
    Matrix (Wire → Bool) (Wire → Bool) ℂ :=
  Matrix.reindex (splitGateWires G).symm (splitGateWires G).symm (TensorGate 1 G.gate.val)

theorem TwoQubitProcessGate.matrix_unitary (G : TwoQubitProcessGate Wire) :
    G.matrix ∈ Matrix.unitaryGroup (Wire → Bool) ℂ := by
  unfold TwoQubitProcessGate.matrix
  exact reidxUnitary _ (tensorGate_unitary (Submonoid.one_mem _) G.gate.property)

/-- Entrywise locality for a gate on two designated wires. -/
theorem TwoQubitProcessGate.matrix_apply (G : TwoQubitProcessGate Wire) (x y : Wire → Bool) :
    G.matrix x y =
      (if ∀ w, w ≠ G.first → w ≠ G.second → x w = y w then 1 else 0) *
        G.gate.val (x G.first, x G.second) (y G.first, y G.second) := by
  have h : (fun w : OtherWire G => x w.val) = (fun w : OtherWire G => y w.val) ↔
      ∀ w, w ≠ G.first → w ≠ G.second → x w = y w :=
    ⟨fun eq w h₁ h₂ => congrFun eq ⟨w, h₁, h₂⟩,
      fun eq => funext fun w => eq w.val w.property.1 w.property.2⟩
  simp [TwoQubitProcessGate.matrix, reidx_apply, splitGateWires, tensorGate_apply, Matrix.one_apply, h]

/-- A gate on two wires sums over precisely the four local input configurations. -/
theorem TwoQubitProcessGate.matrix_mulVec (G : TwoQubitProcessGate Wire) (ψ : (Wire → Bool) → ℂ)
    (x : Wire → Bool) :
    (G.matrix *ᵥ ψ) x =
      ∑ v : Bool × Bool, G.gate.val (x G.first, x G.second) v *
        ψ ((splitGateWires G).symm ((splitGateWires G x).1, v)) := by
  classical
  rw [TwoQubitProcessGate.matrix, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  change ((TensorGate 1 G.gate.val) *ᵥ (ψ ∘ (splitGateWires G).symm)) (splitGateWires G x) = _
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  rw [Fintype.sum_prod_type]
  change (∑ w : OtherWire G → Bool, ∑ v : Bool × Bool,
    TensorGate 1 G.gate.val ((splitGateWires G x).1, (x G.first, x G.second)) (w, v) *
      ψ ((splitGateWires G).symm (w, v))) = _
  simp only [tensorGate_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (splitGateWires G x).1]
  · simp
  · intro w _ hw
    simp [Ne.symm hw]
  · simp

/-- Evaluate a gate list in temporal order. -/
def twoQubitProcessWord :
    List (TwoQubitProcessGate Wire) → Matrix (Wire → Bool) (Wire → Bool) ℂ
  | [] => 1
  | G :: rest => twoQubitProcessWord rest * G.matrix

theorem twoQubitProcessWord_unitary (gates : List (TwoQubitProcessGate Wire)) :
    twoQubitProcessWord gates ∈ Matrix.unitaryGroup (Wire → Bool) ℂ := by
  induction gates with
  | nil => exact Submonoid.one_mem _
  | cons G rest ih => exact Submonoid.mul_mem _ ih G.matrix_unitary

/-- The genuine two-wire SWAP, with the ordered local basis represented by a Boolean pair. -/
def swapProcessGate (u v : Wire) (huv : u ≠ v) : TwoQubitProcessGate Wire where
  first := u
  second := v
  distinct := huv
  gate := ⟨permMatrix (Equiv.prodComm Bool Bool), permBijUni (Equiv.prodComm Bool Bool)⟩

/-- The embedded four-dimensional SWAP acts by transposing the two wire labels. -/
theorem swapProcessGate_matrix (u v : Wire) (huv : u ≠ v) :
    (swapProcessGate u v huv).matrix =
      permMatrix (fun y : Wire → Bool => y ∘ (Equiv.swap u v)) := by
  ext x y
  rw [TwoQubitProcessGate.matrix_apply]
  have h : x = y ∘ (Equiv.swap u v) ↔
      (∀ w, w ≠ u → w ≠ v → x w = y w) ∧
        (x u, x v) = (y v, y u) := by
    constructor
    · intro eq
      subst x
      refine ⟨fun w hwu hwv => ?_, ?_⟩
      · simp [Equiv.swap_apply_of_ne_of_ne hwu hwv]
      · simp
    · rintro ⟨hrest, hpair⟩
      funext w
      by_cases hwu : w = u
      · subst w
        simpa using congrArg Prod.fst hpair
      · by_cases hwv : w = v
        · subst w
          simpa using congrArg Prod.snd hpair
        · simpa [Equiv.swap_apply_of_ne_of_ne hwu hwv] using hrest w hwu hwv
  change (if (∀ w, w ≠ u → w ≠ v → x w = y w) then (1 : ℂ) else 0) *
    (if (x u, x v) = (y v, y u) then 1 else 0) =
      (if x = y ∘ (Equiv.swap u v) then 1 else 0)
  rw [if_congr h rfl rfl]
  by_cases hrest : ∀ w, w ≠ u → w ≠ v → x w = y w
  · rw [ite_eq_left hrest, one_mul]
    rw [if_congr (show (_ ∧ _) ↔ _ from ⟨And.right, fun hpair => ⟨hrest, hpair⟩⟩) rfl rfl]
  · rw [ite_eq_right hrest, zero_mul, ite_eq_right (fun hp => hrest hp.1)]

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
