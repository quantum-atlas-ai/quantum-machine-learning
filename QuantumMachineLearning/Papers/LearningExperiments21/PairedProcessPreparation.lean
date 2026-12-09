module

public import QuantumMachineLearning.Papers.LearningExperiments21.ProcessInputSwap
public import Qatlib.Concepts.CoherentSim.ResetDiscard.Theorem13CorrectedHami
public import Qatlib.Foundations.PureStateMath.Reflection.ReflectionLaws

/-!
# Pair-state preparation on the two process ancillas

The input register is untouched while independent two-qubit seeds are
prepared on the two ancillary registers. One gate on the corresponding
ancilla pair suffices at each site.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open Matrix
open Qatlib.Foundations.PureStateMath (Reg Ket)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.CircuitLang.WirePerm (matCol)
open Qatlib.Concepts.CoherentSim.ResetDiscard (existsUnitaryColumn)

noncomputable section
@[expose] public section

/-- An arbitrary system amplitude and a product of pair amplitudes on the ancillas. -/
def pairedProcessAmplitude {n : ℕ} (φ : Reg n → ℂ) (A : Fin n → (Bool × Bool) → ℂ)
    (x : ProcessWire n → Bool) : ℂ :=
  φ ((processRegisterSplit n x).1) * ∏ i, A i (x (1, i), x (2, i))

/-- A local gate on corresponding sites of the replacement and environment banks. -/
def pairedProcessGate {n : ℕ} (i : Fin n) (U : Matrix.unitaryGroup (Bool × Bool) ℂ) :
    TwoQubitProcessGate (ProcessWire n) :=
  ⟨(1, i), (2, i), fun h => (by decide : (1 : Fin 3) ≠ 2) (congrArg Prod.fst h), U⟩

/-- The local matrix changes just the selected factor of the product amplitudes. -/
theorem pairedProcessGate_mulVec {n : ℕ} (i : Fin n) (U : Matrix.unitaryGroup (Bool × Bool) ℂ)
    (φ : Reg n → ℂ) (A : Fin n → (Bool × Bool) → ℂ) :
    (pairedProcessGate i U).matrix *ᵥ pairedProcessAmplitude φ A =
      pairedProcessAmplitude φ (Function.update A i (U.val *ᵥ A i)) := by
  funext x
  rw [TwoQubitProcessGate.matrix_mulVec]
  let G := pairedProcessGate i U
  let y (v : Bool × Bool) := (splitGateWires G).symm ((splitGateWires G x).1, v)
  have aux {w : ProcessWire n} (h₁ : w ≠ (1, i)) (h₂ : w ≠ (2, i)) (v : Bool × Bool) :
      y v w = x w := by
    let w' : OtherWire G := ⟨w, h₁, h₂⟩
    exact congrArg (fun p : (OtherWire G → Bool) × (Bool × Bool) => p.1 w')
      ((splitGateWires G).apply_symm_apply ((splitGateWires G x).1, v))
  have hsystem (v : Bool × Bool) :
      (processRegisterSplit n (y v)).1 = (processRegisterSplit n x).1 := by
    funext j
    exact aux (fun h => (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h))
      (fun h => (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h)) v
  have hpair (v : Bool × Bool) : (y v (1, i), y v (2, i)) = v := by
    have h := congrArg Prod.snd ((splitGateWires G).apply_symm_apply ((splitGateWires G x).1, v))
    exact h
  let c := φ ((processRegisterSplit n x).1) *
    ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i, A j (x (1, j), x (2, j))
  have hprod (v : Bool × Bool) : pairedProcessAmplitude φ A (y v) = c * A i v := by
    unfold pairedProcessAmplitude c
    rw [hsystem, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hpair, mul_assoc]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [aux (fun h => hji (congrArg Prod.snd h)) (fun h => hji (congrArg Prod.snd h)),
      aux (fun h => hji (congrArg Prod.snd h)) (fun h => hji (congrArg Prod.snd h))]
  change (∑ v : Bool × Bool, U.val (x (1, i), x (2, i)) v *
    pairedProcessAmplitude φ A (y v)) = _
  simp_rw [hprod]
  calc
    _ = c * ((U.val *ᵥ A i) (x (1, i), x (2, i))) := by
      rw [mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by
      unfold pairedProcessAmplitude c
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- One gate for each site on the two auxiliary registers. -/
def pairedPreparationWord {n : ℕ} (U : Fin n → Matrix.unitaryGroup (Bool × Bool) ℂ) :
    List (TwoQubitProcessGate (ProcessWire n)) :=
  (List.finRange n).map fun i => pairedProcessGate i (U i)

@[simp] theorem pairedPreparationWord_length {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (Bool × Bool) ℂ) : (pairedPreparationWord U).length = n := by
  simp [pairedPreparationWord]

private theorem pairedPreparationWord_partial {n : ℕ}
    (U : Fin n → Matrix.unitaryGroup (Bool × Bool) ℂ)
    (φ : Reg n → ℂ) (A : Fin n → (Bool × Bool) → ℂ) (sites : List (Fin n)) (h : sites.Nodup) :
    twoQubitProcessWord (sites.map (fun i => pairedProcessGate i (U i))) *ᵥ
        pairedProcessAmplitude φ A =
      pairedProcessAmplitude φ (fun i => if i ∈ sites then (U i).val *ᵥ A i else A i) := by
  induction sites generalizing A with
  | nil => simp [twoQubitProcessWord]
  | cons j rest ih =>
    obtain ⟨hj, hrest⟩ := List.nodup_cons.mp h
    rw [List.map_cons, twoQubitProcessWord, ← Matrix.mulVec_mulVec, pairedProcessGate_mulVec, ih _ hrest]
    congr 1
    funext i
    by_cases hij : i = j
    · subst i
      simp [hj]
    · simp [hij]

/-- One gate per site prepares any given normalized pair states from zero ancillas,
for every input vector on the separate system register. -/
theorem exists_pairedPreparationWord {n : ℕ} (A : Fin n → (Bool × Bool) → ℂ)
    (hA : ∀ i, ∑ v, ‖A i v‖ ^ 2 = 1) :
    ∃ W : List (TwoQubitProcessGate (ProcessWire n)), W.length = n ∧
      ∀ φ : Reg n → ℂ, twoQubitProcessWord W *ᵥ
          pairedProcessAmplitude φ (fun _ => Ket (false, false)) = pairedProcessAmplitude φ A := by
  choose M hM hcol using fun i => existsUnitaryColumn (false, false) (A i) (hA i)
  let U : Fin n → Matrix.unitaryGroup (Bool × Bool) ℂ := fun i => ⟨M i, hM i⟩
  refine ⟨pairedPreparationWord U, pairedPreparationWord_length U, ?_⟩
  intro φ
  rw [pairedPreparationWord, pairedPreparationWord_partial _ _ _ _ (List.nodup_finRange n)]
  congr 1
  funext i v
  rw [ite_eq_left (List.mem_finRange i)]
  exact (congrFun (matCol (M i) (false, false)) v).trans (hcol i v)

/-- The environment remembers a distinct record for each system basis label. -/
def matchedProcessAmplitude {I E : Type*} [DecidableEq E] (record : I ↪ E) (v : I → ℂ)
    (p : I × E) : ℂ :=
  if p.2 = record p.1 then v p.1 else 0

/-- Discarding distinct environment records gives exactly the diagonal squared amplitudes. -/
theorem matchedProcessAmplitude_marginal {I E : Type*} [DecidableEq I] [DecidableEq E]
    [Fintype E] (record : I ↪ E) (v : I → ℂ) :
    (outerProduct (matchedProcessAmplitude record v)).traceRight =
      Matrix.diagonal (fun i => v i * (starRingEnd ℂ) (v i)) := by
  ext x y
  simp only [Matrix.traceRight, Matrix.of_apply, outerProduct_apply, Matrix.diagonal_apply,
    matchedProcessAmplitude]
  rw [Finset.sum_eq_single (record x)]
  · by_cases h : x = y
    · subst y
      simp
    · have hr : record x ≠ record y := fun he => h (record.injective he)
      simp [h, hr]
  · intro e _ he
    simp [he]
  · simp

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
