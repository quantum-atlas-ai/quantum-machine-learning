module

public import QuantumMachineLearning.Papers.LearningExperiments21.TwoQubitProcessCircuit
public import Qatlib.Papers.QCircApprox95.MainResults.GateWordCover
import Mathlib.Tactic.Linarith

/-!
# A quantitative cover of two-qubit process words

The local net consists of four-dimensional unitaries. Placing a gate on
its chosen ordered pair preserves the operator-norm error. The finite
candidate labels encode both the wire locations and the net points.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.PureStateMath (TensorGate tensorGate_one)
open Qatlib.Foundations.PureStateMath.BornBridge
  (relabelGate l2_norm_relabelGate_sub)
open Qatlib.Foundations.OperatorErrors.OperatorError (l2_norm_mul_sub_mul_le)
open Qatlib.Concepts.ReferenceError.RefTraceError
  (l2_norm_kronecker l2_norm_one_eq l2_norm_unitary_eq_one)
open Qatlib.Concepts.CircuitLang.WireReg (reidxUnitary)
open Qatlib.Papers.QCircApprox95.MainResults (quantitative_unitary_net)

noncomputable section
@[expose] public section

variable {Wire : Type} [Fintype Wire] [DecidableEq Wire]

/-- A local approximation on the same two wires has exactly the original operator-norm error. -/
theorem TwoQubitProcessGate.replace_error (G : TwoQubitProcessGate Wire)
    (V : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    ‖G.matrix - ({ G with gate := V } : TwoQubitProcessGate Wire).matrix‖ =
      ‖G.gate.val - V.val‖ := by
  let e := (splitGateWires G).symm
  let J := OtherWire G → Bool
  change ‖relabelGate e (TensorGate (1 : Matrix J J ℂ) G.gate.val) -
      relabelGate e (TensorGate (1 : Matrix J J ℂ) V.val)‖ = _
  rw [l2_norm_relabelGate_sub]
  have h : TensorGate (1 : Matrix J J ℂ) G.gate.val -
      TensorGate (1 : Matrix J J ℂ) V.val =
      (1 : Matrix J J ℂ) ⊗ₖ (G.gate.val - V.val) := by
    ext i j
    rcases i with ⟨i, a⟩
    rcases j with ⟨j, b⟩
    change (1 : Matrix J J ℂ) i j * G.gate.val a b -
      (1 : Matrix J J ℂ) i j * V.val a b =
      (1 : Matrix J J ℂ) i j * (G.gate.val a b - V.val a b)
    rw [mul_sub]
  have : Nonempty J := ⟨fun _ => false⟩
  rw [h, l2_norm_kronecker, l2_norm_one_eq, one_mul]

/-- A physical identity gate on any permitted ordered pair of wires. -/
def processIdentityGate (u v : Wire) (huv : u ≠ v) : TwoQubitProcessGate Wire :=
  ⟨u, v, huv, 1⟩

@[simp] theorem processIdentityGate_matrix (u v : Wire) (huv : u ≠ v) :
    (processIdentityGate u v huv).matrix = 1 := by
  let G := processIdentityGate u v huv
  change Matrix.reindex (splitGateWires G).symm (splitGateWires G).symm
    (TensorGate (1 : Matrix (OtherWire G → Bool) (OtherWire G → Bool) ℂ) 1) = 1
  rw [tensorGate_one]
  exact Matrix.submatrix_one_equiv (splitGateWires G)

/-- A shorter circuit is the same physical process after padding by identity gates. -/
theorem twoQubitProcessWord_pad (u v : Wire) (huv : u ≠ v)
    (G : List (TwoQubitProcessGate Wire)) {p : ℕ} (hp : G.length ≤ p) :
    ∃ H : Fin p → TwoQubitProcessGate Wire,
      twoQubitProcessWord (List.ofFn H) = twoQubitProcessWord G := by
  let I := processIdentityGate u v huv
  have hrepl (q : ℕ) : twoQubitProcessWord (List.replicate q I) = 1 := by
    induction q with
    | zero => rfl
    | succ q ih => simp [List.replicate_succ, twoQubitProcessWord, ih, I]
  have happ (tail : ℕ) (gates : List (TwoQubitProcessGate Wire)) :
      twoQubitProcessWord (gates ++ List.replicate tail I) = twoQubitProcessWord gates := by
    induction gates with
    | nil => simpa only [List.nil_append, twoQubitProcessWord] using hrepl tail
    | cons g gs ih => simp only [List.cons_append, twoQubitProcessWord, ih]
  let H := G ++ List.replicate (p - G.length) I
  have hlen : H.length = p := by
    simp only [H, List.length_append, List.length_replicate]
    omega
  refine ⟨fun i => H.get (i.cast hlen.symm), ?_⟩
  have he := (List.ofFn_congr hlen H.get).symm.trans (List.ofFn_get H)
  rw [he]
  exact happ _ G

/-- Local norm errors accumulate at most linearly in the number of gates. -/
theorem twoQubitProcessWord_operator_error {p : ℕ} (G H : Fin p → TwoQubitProcessGate Wire)
    {ε : ℝ} (h : ∀ i, ‖(G i).matrix - (H i).matrix‖ ≤ ε) :
    ‖twoQubitProcessWord (List.ofFn G) - twoQubitProcessWord (List.ofFn H)‖ ≤ (p : ℝ) * ε := by
  induction p with
  | zero => simp [twoQubitProcessWord]
  | succ p ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    let U := twoQubitProcessWord (List.ofFn (fun i => G i.succ))
    let V := twoQubitProcessWord (List.ofFn (fun i => H i.succ))
    change ‖U * (G 0).matrix - V * (H 0).matrix‖ ≤ _
    have hU : ‖U - V‖ ≤ (p : ℝ) * ε :=
      ih _ _ (fun i => h i.succ)
    have hV : ‖V‖ = 1 := l2_norm_unitary_eq_one (twoQubitProcessWord_unitary _)
    have hG : ‖(G 0).matrix‖ = 1 := l2_norm_unitary_eq_one (G 0).matrix_unitary
    calc
      _ ≤ ‖U - V‖ * ‖(G 0).matrix‖ + ‖V‖ * ‖(G 0).matrix - (H 0).matrix‖ :=
        l2_norm_mul_sub_mul_le _ _ _ _
      _ ≤ (p : ℝ) * ε + ε := by
        rw [hG, hV, mul_one, one_mul]
        exact add_le_add hU (h 0)
      _ = _ := by rw [Nat.cast_succ, add_mul, one_mul]

/-- Finite words of actual two-qubit gates approximate every fixed-length process word.
The cardinality uses ordered wire pairs and the fixed-dimensional Knill net. -/
theorem twoQubitProcessWord_finite_net (p : ℕ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2) :
    ∃ (K : Type) (f : Fintype K) (net : K → Fin p → TwoQubitProcessGate Wire),
      (@Fintype.card K f : ℝ) ≤ (((Fintype.card Wire : ℝ) ^ 2) * (2 / ε) ^ (256 : ℕ)) ^ p ∧
      ∀ G : Fin p → TwoQubitProcessGate Wire, ∃ k,
        ‖twoQubitProcessWord (List.ofFn G) - twoQubitProcessWord (List.ofFn (net k))‖ ≤
          (p : ℝ) * ε := by
  classical
  obtain ⟨s, hsU, hsNear, hsCard⟩ := quantitative_unitary_net 2 (by decide) hε hε₁
  let e : Fin (2 ^ 2) ≃ Bool × Bool :=
    (finCongr (by decide : 2 ^ 2 = Fintype.card (Bool × Bool))).trans
      (Fintype.equivFin (Bool × Bool)).symm
  let Pair := {ij : Wire × Wire // ij.1 ≠ ij.2}
  let place : Pair × ↑s → TwoQubitProcessGate Wire := fun a =>
    ⟨a.1.val.1, a.1.val.2, a.1.property,
      ⟨relabelGate e a.2.val, reidxUnitary e (hsU a.2.property)⟩⟩
  have hcover (G : TwoQubitProcessGate Wire) : ∃ a,
      ‖G.matrix - (place a).matrix‖ ≤ ε := by
    let W := relabelGate e.symm G.gate.val
    have hW : W ∈ Matrix.unitaryGroup (Fin (2 ^ 2)) ℂ := reidxUnitary _ G.gate.property
    obtain ⟨V, hVs, hnear⟩ := hsNear W hW
    let a : Pair × ↑s := (⟨(G.first, G.second), G.distinct⟩, ⟨V, hVs⟩)
    refine ⟨a, ?_⟩
    change ‖G.matrix - ({G with gate := (place a).gate} : TwoQubitProcessGate Wire).matrix‖ ≤ ε
    rw [G.replace_error]
    have heq : G.gate.val = relabelGate e W := by
      ext x y
      simp [W, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply]
    change ‖G.gate.val - relabelGate e V‖ ≤ ε
    rw [heq, l2_norm_relabelGate_sub]
    exact hnear
  refine ⟨Fin p → Pair × ↑s, inferInstance, fun a i => place (a i), ?_, ?_⟩
  · have hPair : Fintype.card Pair ≤ Fintype.card Wire ^ 2 := by
      simpa only [Fintype.card_prod, pow_two] using
        Fintype.card_le_of_injective (fun a : Pair => a.val) Subtype.val_injective
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Nat.cast_pow, Nat.cast_mul, Fintype.card_coe]
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul (by exact_mod_cast hPair)
      (by simpa using hsCard) (by positivity) (by positivity)
  · intro G
    choose labels hlabels using fun i => hcover (G i)
    exact ⟨labels, twoQubitProcessWord_operator_error G _ hlabels⟩

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
