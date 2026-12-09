module

public import QuantumMachineLearning.Papers.MassiveData26.StateSketchIndexedCPPGates
public import QuantumMachineLearning.Papers.MassiveData26.StateSketchComputationalFrames

/-!

# Local gates for the inner CPP projector flips

The source projectors act on the sine branch and leave the data untouched.
A basis change on that branch turns each projector flip into one CNOT.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (prepareLift select)
open Qatlib.Concepts.Execution.WorkspaceCP (rangeProjector adjoint_unitary)
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.QsvtCore.QsVtMain (cppInstruction cppNot)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit (GateCount)
open scoped Kronecker

noncomputable section
@[expose] public section

local notation "Data(" n ")" => Fin (2 ^ n)
local notation "Workspace(" n ")" => (Bool × (Bool × (Bool × (Bool × (Bool × Data(n))))))
local notation "Passive(" n ")" => (Bool × (Bool × (Bool × Data(n))))

private theorem cppNot_two_terms (P : Matrix Bool Bool ℂ) :
    cppNot P = (1 : Matrix Bool Bool ℂ) ⊗ₖ (1 - P) + PauliX ⊗ₖ P := by
  ext ⟨s, c⟩ ⟨t, d⟩
  cases s <;> cases t <;> simp [cppNot, Matrix.one_apply, PauliX, permMatrix]

private theorem cppNot_rotate_branch (S P : Matrix Bool Bool ℂ)
    (hS : S ∈ unitaryGroup Bool ℂ) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ S) * cppNot P *
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ Sᴴ) = cppNot (S * P * Sᴴ) := by
  have hu : S * Sᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hS)
  have hcomp : S * (1 - P) * Sᴴ = 1 - S * P * Sᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hu]
  rw [cppNot_two_terms, cppNot_two_terms]
  simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, hcomp]

private def projectorOnTrue : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b : Bool => if b then 1 else 0)

private theorem projectorOnTrue_rotate (S : Matrix Bool Bool ℂ) :
    S * projectorOnTrue * Sᴴ =
      Matrix.of (fun i j => S i true * star (S j true)) := by
  ext i j
  simp [projectorOnTrue, Matrix.mul_apply]

private def innerPairSplit (n : ℕ) : Workspace(n) ≃ (Bool × Bool) × Passive(n) where
  toFun x := ((x.2.2.2.1, x.2.2.2.2.1), x.1, x.2.1, x.2.2.1, x.2.2.2.2.2)
  invFun x := (x.2.1, x.2.2.1, x.2.2.2.1, x.1.1, x.1.2, x.2.2.2.2)
  left_inv := by rintro ⟨_, _, _, _, _, _⟩; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _, _, _, _⟩; rfl

private def innerPairLayout (n : ℕ) : Reg (n + 5) ≃ (Bool × Bool) × Passive(n) :=
  (stateSketchPhysicalWorkspaceLayout n).trans (innerPairSplit n)

private def innerProjectorControl (n : ℕ) : Fin (n + 5) := ⟨n, by omega⟩
private def innerProjectorTarget (n : ℕ) : Fin (n + 5) := ⟨n + 1, by omega⟩

private theorem innerPairLayout_coordinates (n : ℕ) (x : Reg (n + 5)) :
    innerPairLayout n x = ((x (innerProjectorTarget n), x (innerProjectorControl n)),
      x ⟨n + 4, by omega⟩, x ⟨n + 3, by omega⟩, x ⟨n + 2, by omega⟩,
      (forrelationAddressEquiv n).symm (fun i => x (Fin.castLE (by omega) i))) :=
  rfl

private theorem innerPairLayout_update_control (n : ℕ) (x : Reg (n + 5)) (b : Bool) :
    innerPairLayout n (Function.update x (innerProjectorControl n) b) =
      (((innerPairLayout n x).1.1, b), (innerPairLayout n x).2) := by
  rw [innerPairLayout_coordinates, innerPairLayout_coordinates]
  simp only [Function.update_self, Prod.mk.injEq]
  have hdata : (fun i : Fin n => Function.update x (innerProjectorControl n) b
        (Fin.castLE (by omega) i)) = fun i : Fin n => x (Fin.castLE (by omega) i) := by
    funext i
    rw [Function.update_of_ne]
    intro h
    have hv := congrArg Fin.val h
    change i.val = n at hv
    exact (Nat.ne_of_lt i.isLt) hv
  simp only [hdata]
  repeat' constructor
  all_goals
    apply Function.update_of_ne
    intro h
    have hv := congrArg Fin.val h
    simp [innerProjectorControl, innerProjectorTarget] at hv

private theorem innerPairLayout_update_target (n : ℕ) (x : Reg (n + 5)) (b : Bool) :
    innerPairLayout n (Function.update x (innerProjectorTarget n) b) =
      ((b, (innerPairLayout n x).1.2), (innerPairLayout n x).2) := by
  rw [innerPairLayout_coordinates, innerPairLayout_coordinates]
  simp only [Function.update_self, Prod.mk.injEq, true_and]
  have hdata : (fun i : Fin n => Function.update x (innerProjectorTarget n) b
        (Fin.castLE (by omega) i)) = fun i : Fin n => x (Fin.castLE (by omega) i) := by
    funext i
    rw [Function.update_of_ne]
    intro h
    have hv := congrArg Fin.val h
    change i.val = n + 1 at hv
    omega
  simp only [hdata]
  repeat' constructor
  all_goals
    apply Function.update_of_ne
    intro h
    have hv := congrArg Fin.val h
    simp [innerProjectorControl, innerProjectorTarget] at hv

private theorem innerPairLayout_wire (n : ℕ) (S : Matrix Bool Bool ℂ) :
    wireGate (n + 5) (innerProjectorControl n) S =
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ S) ⊗ₖ (1 : Matrix (Passive(n)) (Passive(n)) ℂ)).submatrix
        (innerPairLayout n) (innerPairLayout n) := by
  ext x y
  let layout := innerPairLayout n
  let c := innerProjectorControl n
  have hbit (z : Reg (n + 5)) : (layout z).1.2 = z c := rfl
  have hsupp : (∀ i, i ≠ c → x i = y i) ↔
      (layout x).1.1 = (layout y).1.1 ∧ (layout x).2 = (layout y).2 := by
    have hupdate : (∀ i, i ≠ c → x i = y i) ↔ Function.update x c (y c) = y := by
      constructor
      · intro h
        funext i
        by_cases hi : i = c
        · subst i
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne hi, h i hi]
      · intro h i hi
        simpa only [Function.update_of_ne hi] using congrFun h i
    constructor
    · intro h
      have he := congrArg layout (hupdate.mp h)
      change innerPairLayout n (Function.update x c (y c)) = layout y at he
      rw [innerPairLayout_update_control] at he
      have h₁ := congrArg (fun z => z.1.1) he
      have h₂ := congrArg Prod.snd he
      exact ⟨h₁, h₂⟩
    · rintro ⟨h₁, h₂⟩
      apply hupdate.mpr
      apply layout.injective
      change innerPairLayout n (Function.update x c (y c)) = layout y
      rw [innerPairLayout_update_control]
      exact Prod.ext (Prod.ext h₁ (hbit y).symm) h₂
  rw [wireGate_apply]
  change _ = ((1 : Matrix Bool Bool ℂ) (layout x).1.1 (layout y).1.1 *
    S (layout x).1.2 (layout y).1.2) * (1 : Matrix (Passive(n)) (Passive(n)) ℂ) (layout x).2 (layout y).2
  by_cases h : ∀ k : Fin (n + 5), k ≠ innerProjectorControl n → x k = y k
  · obtain ⟨h₁, h₂⟩ := hsupp.mp h
    rw [ite_eq_left h]
    simp [Matrix.one_apply, h₁, h₂, hbit, c]
  · by_cases h₁ : (layout x).1.1 = (layout y).1.1
    · have h₂ : (layout x).2 ≠ (layout y).2 := fun he => h (hsupp.mpr ⟨h₁, he⟩)
      simp [h, Matrix.one_apply, h₂]
    · simp [h, Matrix.one_apply, h₁]

private theorem innerPairLayout_cnot (n : ℕ) :
    cnotGate (n + 5) (innerProjectorControl n) (innerProjectorTarget n) =
      (cppNot projectorOnTrue ⊗ₖ (1 : Matrix (Passive(n)) (Passive(n)) ℂ)).submatrix
        (innerPairLayout n) (innerPairLayout n) := by
  ext x y
  let layout := innerPairLayout n
  have hc (z : Reg (n + 5)) : (layout z).1.2 = z (innerProjectorControl n) := rfl
  have ht (z : Reg (n + 5)) : (layout z).1.1 = z (innerProjectorTarget n) := rfl
  let z := Function.update y (innerProjectorTarget n)
    (y (innerProjectorTarget n) ^^ y (innerProjectorControl n))
  have hz : layout z = ((((layout y).1.1 ^^ (layout y).1.2), (layout y).1.2), (layout y).2) := by
    change innerPairLayout n (Function.update y (innerProjectorTarget n) _) = _
    rw [innerPairLayout_update_target, hc y, ht y]
  have he : x = z ↔ layout x = ((((layout y).1.1 ^^ (layout y).1.2), (layout y).1.2), (layout y).2) := by
    rw [← hz, layout.injective.eq_iff]
  change (if x = z then (1 : ℂ) else 0) =
    cppNot projectorOnTrue (layout x).1 (layout y).1 *
      (1 : Matrix (Passive(n)) (Passive(n)) ℂ) (layout x).2 (layout y).2
  simp only [he]
  generalize layout x = u, layout y = v
  obtain ⟨⟨xs, xc⟩, xi⟩ := u
  obtain ⟨⟨ys, yc⟩, yi⟩ := v
  cases xs <;> cases xc <;> cases ys <;> cases yc <;>
    by_cases hi : xi = yi <;>
    simp [hi, cppNot, projectorOnTrue, Matrix.one_apply, Matrix.sub_apply]

set_option maxHeartbeats 900000 in
private theorem innerPairLayout_projector (n : ℕ) (v : Bool → ℂ)
    (P : Matrix Bool Bool ℂ) (hP : P = Matrix.of (fun i j => v i * star (v j))) :
    let G := cppNot (rangeProjector (prepareLift v : Matrix (Bool × Data(n)) (Data(n)) ℂ))
    (nestedSampledSineLift (J := Bool) (select (fun _ : Bool => G))).submatrix
      (stateSketchPhysicalWorkspaceLayout n) (stateSketchPhysicalWorkspaceLayout n) =
      (cppNot P ⊗ₖ (1 : Matrix (Passive(n)) (Passive(n)) ℂ)).submatrix
        (innerPairLayout n) (innerPairLayout n) := by
  have hpData :
      rangeProjector (prepareLift v : Matrix (Bool × Data(n)) (Data(n)) ℂ) =
        P ⊗ₖ (1 : Matrix (Data(n)) (Data(n)) ℂ) := by
    ext ⟨b, i⟩ ⟨c, j⟩
    simp only [rangeProjector, Matrix.mul_apply, Matrix.conjTranspose_apply, prepareLift,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, hP, ite_mul, zero_mul]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij, Ne.symm hij]
  dsimp only
  rw [hpData]
  ext x y
  rcases hx : stateSketchPhysicalWorkspaceLayout n x with ⟨a, b, c, s, native, i⟩
  rcases hy : stateSketchPhysicalWorkspaceLayout n y with ⟨a', b', c', s', native', j⟩
  simp only [Matrix.submatrix_apply, nestedSampledSineLift, sampledSine_select_const_kronecker,
    Matrix.kroneckerMap_apply, innerPairLayout, Equiv.trans_apply, hx, hy, innerPairSplit,
    Equiv.coe_fn_mk, Matrix.one_apply, cppNot, Matrix.sub_apply, Prod.mk.injEq]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    by_cases hs : s = s' <;> by_cases hn : native = native' <;> by_cases hi : i = j <;>
    simp [ha, hb, hc, hs, hn, hi]

private theorem innerProjector_three_gates (n : ℕ) (S : Matrix Bool Bool ℂ)
    (hS : S ∈ unitaryGroup Bool ℂ) (v : Bool → ℂ) (hv : ∀ b, S b true = v b) :
    ∃ word : List (ReflectionGate (n + 5)), reflectionLegal word ∧
      GateCount (reflectionCompile word) = 3 ∧
      reflectionProgramMatrix word =
        (nestedSampledSineLift (J := Bool) (select (fun _ : Bool =>
          cppNot (rangeProjector (prepareLift v : Matrix (Bool × Data(n)) (Data(n)) ℂ))))).submatrix
          (stateSketchPhysicalWorkspaceLayout n) (stateSketchPhysicalWorkspaceLayout n) := by
  let c := innerProjectorControl n
  let t := innerProjectorTarget n
  let word : List (ReflectionGate (n + 5)) :=
    [Sum.inl (c, Sᴴ), Sum.inr (c, t), Sum.inl (c, S)]
  have hct : c ≠ t := by
    intro h
    have hv := congrArg Fin.val h
    change n = n + 1 at hv
    omega
  refine ⟨word, ?_, ?_, ?_⟩
  · intro g hg
    simp only [word, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact adjoint_unitary hS
    · exact hct
    · exact hS
  · rw [gateCount_reflectionCompile]
    rfl
  · let P := S * projectorOnTrue * Sᴴ
    have hP : P = Matrix.of (fun i j => v i * star (v j)) := by
      change S * projectorOnTrue * Sᴴ = _
      rw [projectorOnTrue_rotate]
      simp only [hv]
    rw [innerPairLayout_projector n v P hP]
    simp only [word, reflectionProgramMatrix, reflectionGateMatrix, Matrix.one_mul, c, t]
    rw [innerPairLayout_wire, innerPairLayout_cnot, innerPairLayout_wire]
    simp only [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [cppNot_rotate_branch S projectorOnTrue hS]

private theorem sineInputGate_isUnitary : stateSketchSineInputGate ∈ unitaryGroup Bool ℂ := by
  rw [stateSketchSineInputGate]
  apply (unitaryGroup Bool ℂ).mul_mem _ hadamard_unitary
  apply diagonal_mem_unitaryGroup
  intro b
  cases b <;> simp

private theorem sineGate_false_column (right : Bool) (b : Bool) :
    (if right then stateSketchSineInputGate else Hadamard) b false =
      (if right then stateSketchSineRightAmplitude else stateSketchSineLeftAmplitude) b := by
  cases right <;> cases b <;>
    simp [stateSketchSineInputGate, Hadamard, stateSketchSineRightAmplitude,
      stateSketchSineLeftAmplitude, stateSketchSinePreparationScale]

/-- Each actual inner CPP projector instruction has an exact three-gate
implementation on the same physical workspace, including in the adjoint word. -/
theorem stateSketch_nested_inner_projector_gates (n : ℕ) (right adjoint : Bool)
    (other : Matrix (Bool × Data(n)) (Bool × Data(n)) ℂ) :
    let F : Matrix (Bool × Data(n)) (Data(n)) ℂ :=
      if right then stateSketchSineRightFrame else stateSketchSineLeftFrame
    let G :=
      if right then cppInstruction 1 (rangeProjector F) other .projectorP
      else cppInstruction 1 other (rangeProjector F) .projectorQ
    ∃ word : List (ReflectionGate (n + 5)), reflectionLegal word ∧
      GateCount (reflectionCompile word) = 3 ∧ reflectionProgramMatrix word =
        (nestedSampledSineLift (J := Bool) (if adjoint then Gᴴ else G)).submatrix
          (stateSketchPhysicalWorkspaceLayout n) (stateSketchPhysicalWorkspaceLayout n) := by
  let A := if right then stateSketchSineInputGate else Hadamard
  let v := if right then stateSketchSineRightAmplitude else stateSketchSineLeftAmplitude
  have hA : A ∈ unitaryGroup Bool ℂ := by
    cases right
    · exact hadamard_unitary
    · exact sineInputGate_isUnitary
  have hv (b : Bool) : (A * PauliX) b true = v b := by
    calc
      (A * PauliX) b true = ApplyGate (A * PauliX) (Ket true) b :=
        (applyGate_eq_mulVec_ket (A * PauliX) true b).symm
      _ = A b false := by
        rw [applyGate_mul, applyGate_pauliX_ket, applyGate_eq_mulVec_ket]
        rfl
      _ = v b := sineGate_false_column right b
  obtain ⟨word, hlegal, hcount, hword⟩ := innerProjector_three_gates n (A * PauliX)
    ((unitaryGroup Bool ℂ).mul_mem hA pauliX_unitary) v hv
  dsimp only
  cases adjoint
  · refine ⟨word, hlegal, hcount, ?_⟩
    cases right <;> exact hword
  · refine ⟨reflectionAdjoint word, reflectionAdjoint_legal word hlegal, ?_, ?_⟩
    · simpa only [gateCount_reflectionCompile, reflectionAdjoint_length] using hcount
    · rw [reflectionAdjoint_matrix word hlegal, hword, Matrix.conjTranspose_submatrix]
      cases right <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, v, stateSketchSineRightFrame,
          stateSketchSineLeftFrame, cppInstruction, nestedSampledSineLift,
          sampledSine_select_const_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

end
end
end QuantumMachineLearning.Papers.MassiveData26
