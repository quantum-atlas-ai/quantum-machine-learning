module

public import QuantumMachineLearning.Papers.InformationBounds21.MajorityProjector
public import Qatlib.Concepts.AdaptiveCP.BranchTrace.Instrument

/-!
# One-bit coherent readout of the majority projector

In arXiv:2101.02464v2, equation (E16), the two majority projectors give a
single sign while preserving the retained copies for later measurements.
The readout applies an ancilla XOR in the positive-majority sector and
reads that ancilla. It uses the weak-majority convention of the finite model.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open scoped BigOperators Classical

noncomputable section
@[expose] public section

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

/-- Apply the ancilla XOR in the positive sector of the majority measurement. -/
def coherentMajorityUnitary (P : Bool → Matrix I I ℂ) :
    Matrix (Bool × (Fin m → I)) (Bool × (Fin m → I)) ℂ :=
  Matrix.of fun a b => majorityProjector P (Bool.xor a.1 b.1) a.2 b.2

/-- The coherent readout is a unitary of the ancilla and the full retained register. -/
theorem coherentMajorityUnitary_mem_unitaryGroup (P : Bool → Matrix I I ℂ)
    (hstar : ∀ b, (P b)ᴴ = P b)
    (hP : ∀ b c, P b * P c = if b = c then P b else 0)
    (hsum : ∑ b, P b = 1) :
    coherentMajorityUnitary (m := m) P ∈ Matrix.unitaryGroup (Bool × (Fin m → I)) ℂ := by
  let K (b : Bool) : Matrix (Fin m → I) (Fin m → I) ℂ := majorityProjector P b
  have hw := majorityProjector_word (m := m) P hstar hP
  have h00 : K false * K false = K false := by
    simpa only [ite_true] using hw.2 false false
  have h11 : K true * K true = K true := by
    simpa only [ite_true] using hw.2 true true
  have h01 : K false * K true = 0 := by
    simpa only [ite_eq_right (by decide : false ≠ true)] using hw.2 false true
  have h10 : K true * K false = 0 := by
    simpa only [ite_eq_right (by decide : true ≠ false)] using hw.2 true false
  have htot : K true + K false = 1 := by
    simpa only [Fintype.sum_bool] using majorityProjector_sum (m := m) P hsum
  have hAdj : (coherentMajorityUnitary (m := m) P)ᴴ = coherentMajorityUnitary P := by
    ext ⟨a, i⟩ ⟨b, j⟩
    cases a <;> cases b <;> exact congrFun (congrFun (hw.1 _) i) j
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose, hAdj]
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  change (K (Bool.xor a true) * K (Bool.xor true b) +
      K (Bool.xor a false) * K (Bool.xor false b)) i j =
    (1 : Matrix (Bool × (Fin m → I)) (Bool × (Fin m → I)) ℂ) (a, i) (b, j)
  cases a <;> cases b
  · change (K true * K true + K false * K false) i j = _
    rw [h11, h00, htot]
    simp [Matrix.one_apply]
  · change (K true * K false + K false * K true) i j = _
    rw [h10, h01, add_zero]
    simp
  · change (K false * K true + K true * K false) i j = _
    rw [h01, h10, add_zero]
    simp
  · change (K false * K false + K true * K true) i j = _
    rw [h00, h11, add_comm, htot]
    simp [Matrix.one_apply]

omit [Fintype I] [DecidableEq I] in
/-- Start the ancilla in `false`; reading its output extracts the majority Kraus operator. -/
theorem coherentMajorityUnitary_false_input_block (P : Bool → Matrix I I ℂ) (b : Bool)
    (i j : Fin m → I) :
    coherentMajorityUnitary (m := m) P (b, i) (false, j) = majorityProjector P b i j := by
  cases b <;> rfl

private theorem majority_kraus_complete (P : Bool → Matrix I I ℂ)
    (hstar : ∀ b, (P b)ᴴ = P b)
    (hP : ∀ b c, P b * P c = if b = c then P b else 0)
    (hsum : ∑ b, P b = 1) :
    ∑ b, (majorityProjector (m := m) P b)ᴴ * majorityProjector P b = 1 := by
  have hw := majorityProjector_word (m := m) P hstar hP
  simp only [hw.1, hw.2, ite_true]
  exact majorityProjector_sum P hsum

variable {n : ℕ}

/-- The enumeration changes the register index to a finite ordinal. -/
def retainedRegisterEquiv (m n : ℕ) :
    (Fin m → Fin n) ≃ Fin (Fintype.card (Fin m → Fin n)) := Fintype.equivFin _

/-- The majority projector after enumerating the retained register. -/
def finiteMajorityKraus (P : Bool → Matrix (Fin n) (Fin n) ℂ) (b : Bool) :
    Matrix (Fin (Fintype.card (Fin m → Fin n))) (Fin (Fintype.card (Fin m → Fin n))) ℂ :=
  Matrix.reindexRingEquiv ℂ (retainedRegisterEquiv m n) (majorityProjector P b)

private theorem majority_reindex_adjoint (A : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) :
    (Matrix.reindexRingEquiv ℂ (retainedRegisterEquiv m n) A)ᴴ =
      Matrix.reindexRingEquiv ℂ (retainedRegisterEquiv m n) Aᴴ := by
  simp only [Matrix.coe_reindexRingEquiv, Matrix.conjTranspose_reindex]

/-- The projectors form a complete Kraus family after enumerating the register. -/
theorem finiteMajorityKraus_complete (P : Bool → Matrix (Fin n) (Fin n) ℂ)
    (hstar : ∀ b, (P b)ᴴ = P b)
    (hP : ∀ b c, P b * P c = if b = c then P b else 0)
    (hsum : ∑ b, P b = 1) :
    ∑ b, (finiteMajorityKraus (m := m) P b)ᴴ * finiteMajorityKraus P b = 1 := by
  let T := Matrix.reindexRingEquiv ℂ (retainedRegisterEquiv m n)
  change ∑ b, (T (majorityProjector P b))ᴴ * T (majorityProjector P b) = 1
  simp_rw [show ∀ A, (T A)ᴴ = T Aᴴ from majority_reindex_adjoint, ← map_mul T]
  rw [← map_sum T, majority_kraus_complete P hstar hP hsum, map_one]

/-- The physical Kraus branches from the one-bit readout on a finite register. -/
def coherentMajorityInstrument (P : Bool → Matrix (Fin n) (Fin n) ℂ)
    (hstar : ∀ b, (P b)ᴴ = P b)
    (hP : ∀ b c, P b * P c = if b = c then P b else 0)
    (hsum : ∑ b, P b = 1) :
    Instrument Bool (Fintype.card (Fin m → Fin n)) (Fintype.card (Fin m → Fin n)) :=
  Instrument.ofKraus (finiteMajorityKraus (m := m) P)
    (finiteMajorityKraus_complete P hstar hP hsum)

/-- The retained register changes by the Lüders update for the recorded majority. -/
theorem coherentMajorityInstrument_branch_reindexed
    (P : Bool → Matrix (Fin n) (Fin n) ℂ)
    (hstar : ∀ b, (P b)ᴴ = P b)
    (hP : ∀ b c, P b * P c = if b = c then P b else 0)
    (hsum : ∑ b, P b = 1) (b : Bool) (ρ : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) :
    (coherentMajorityInstrument (m := m) P hstar hP hsum).branch b
      (Matrix.reindexRingEquiv ℂ (retainedRegisterEquiv m n) ρ) =
      Matrix.reindexRingEquiv ℂ (retainedRegisterEquiv m n)
        (majorityProjector P b * ρ * (majorityProjector P b)ᴴ) := by
  let T := Matrix.reindexRingEquiv ℂ (retainedRegisterEquiv m n)
  simp only [coherentMajorityInstrument, Instrument.ofKraus_branch, finiteMajorityKraus]
  change T (majorityProjector P b) * T ρ * (T (majorityProjector P b))ᴴ =
    T (majorityProjector P b * ρ * (majorityProjector P b)ᴴ)
  rw [show ∀ A, (T A)ᴴ = T Aᴴ from majority_reindex_adjoint, map_mul T, map_mul T]

end
end
end QuantumMachineLearning.Papers.InformationBounds21
