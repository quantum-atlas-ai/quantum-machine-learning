module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.PhysicalRisk

set_option autoImplicit false
set_option warningAsError true

/-!
# Full-register bounded score for every physical model in the learning class

The preparation has positive density and unit trace. The adjoints of the
channels are physical contractions, and the two spectral factors of a
rotation are unitary on the full register.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Classical

variable {W : Type} [Fintype W] [DecidableEq W] {m k : ℕ}

/-- Pauli spectral conjugation does not increase the full register operator
norm on any noncommuting, possibly non-Hermitian input operator. -/
public theorem WireBands.action_norm {w : W} (b : WireBands W w) (j : Fin m) (z : Fin m → ℝ)
    (o : WireMatrix W) : ‖action z (.rotate j b.p b.q) o‖ ≤ ‖o‖ := by
  let a := rotationPhase (z j/2)
  let c := rotationPhase (-(z j/2))
  have ac : a*c=1 := by
    change rotationPhase _*rotationPhase _=_
    simp [rotationPhase,← Complex.exp_add]
  have ca : c*a=1 := (mul_comm c a).trans ac
  have conjPhase (s : ℝ) : star (rotationPhase s) = rotationPhase (-s) := by
    simp [rotationPhase,← Complex.exp_conj]
  have ast : star a = c := conjPhase _
  have cst : star c = a := by simpa [a,c] using conjPhase (-(z j/2))
  have pp : b.p*b.p = b.p := by
    have h := congrArg (fun x => b.p*x) b.sum_one
    simpa [mul_add,b.pq] using h
  have qq : b.q*b.q = b.q := by
    have h := congrArg (fun x => b.q*x) b.sum_one
    simpa [mul_add,b.qp] using h
  let u := a • b.p + c • b.q
  let v := c • b.p + a • b.q
  have ustar : u.conjTranspose = v := by
    simp [u,v,Matrix.conjTranspose_smul,b.pHerm.eq,b.qHerm.eq,ast,cst]
  have vu : v*u=1 := by
    simp only [v,u,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,smul_smul,pp,qq,b.pq,b.qp,
      ac,ca,one_smul,smul_zero,zero_add,add_zero,b.sum_one]
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self u
  rw [ustar,vu,norm_one] at hn
  have hnu : ‖u‖=1 := by nlinarith [norm_nonneg u]
  have hnv : ‖v‖=1 := by rw [← ustar,Matrix.l2_opNorm_conjTranspose,hnu]
  change ‖u*o*v‖ ≤ ‖o‖
  calc
    _ ≤ (‖u‖*‖o‖)*‖v‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = _ := by rw [hnu,hnv,one_mul,mul_one]

/-- Every operation in a certified layout is contractive at each collection
of actual encoder angles. -/
public theorem physicalLayout_contract (s : List (PhysicalStep W m k)) (z : Fin m → ℝ)
    (o : WireMatrix W) : ‖evaluateCircuit z (physicalLayout s) o‖ ≤ ‖o‖ := by
  have eval_append (a b : List (CircuitStep (WireMatrix W) m)) (x : WireMatrix W) :
      evaluateCircuit z (a++b) x = evaluateCircuit z b (evaluateCircuit z a x) := by
    induction a generalizing x with
    | nil => rfl
    | cons g a ih => exact ih _
  induction s generalizing o with
  | nil => exact le_rfl
  | cons g s ih =>
    cases g with
    | gate g =>
      refine (ih _).trans ?_
      simpa [action,g.actual.dual_eq] using g.actual.pull_norm o
    | upload b j ws uniq =>
      rw [physicalLayout, eval_append]
      refine (ih _).trans ?_
      clear uniq
      induction ws generalizing o with
      | nil => exact le_rfl
      | cons w ws iw =>
        exact (iw _).trans ((b w).action_norm (j w) z o)

/-- The measured score has absolute value at most one, derived from the
physical model and a bounded observable without a statistical premise. -/
public theorem physical_score_bounded (s : List (PhysicalStep W m k)) (z : Fin m → ℝ)
    (ρ o : WireMatrix W) (hp : ρ.PosSemidef) (hρ : ρ.trace=1) (ho : ‖o‖≤1) :
    |(stateTrace ρ (evaluateCircuit z (physicalLayout s) o)).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans ((stateTrace_bound ρ hp hρ _).trans
    ((physicalLayout_contract s z o).trans ho))

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
