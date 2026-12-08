module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.CoherentOverlap
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OneHotRisk

set_option autoImplicit false
set_option warningAsError true

/-!
# Moving the first coherent coupling bank past the second upload

Both executions use identical gates and angles. The before and after
circuits differ only in the order of two consecutive operations. Local
matrix multiplication reduces two adjacent rotations to their sum.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Matrix
open scoped Classical
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Moving the first ZZ bank preserves its angles and the second data
upload, and applies both successive rotations before either bank. -/
@[expose] public noncomputable def movedKet (b c l μ : W → ℝ) (h : Bool) : (W → Bool) → ℂ :=
  (tensor (fun i => zzBlock (μ i) h)).mulVec
    ((tensor (fun i => zzBlock (l i) h)).mulVec
      ((tensor (fun i => yMatrix (c i))).mulVec
        ((tensor (fun i => yMatrix (b i))).mulVec (productKet (fun _ => twoAmps 1 0)))))

private theorem yMatrix_zero : yMatrix 0 = 1 := by
  ext i j
  cases i <;> cases j <;> simp [yMatrix]

private theorem yMatrix_add (b c : ℝ) : yMatrix c * yMatrix b = yMatrix (b+c) := by
  ext i j
  cases i <;> cases j <;>
    simp [yMatrix,Matrix.mul_apply,show (b+c)/2=b/2+c/2 by ring,Real.cos_add,Real.sin_add] <;> ring

/-- The conditional register state in the moved layout is the one obtained
by replacing (b,c) by (b+c,0) in the previously verified coherent circuit. -/
public theorem movedKet_eq (b c l μ : W → ℝ) (h : Bool) :
    movedKet b c l μ h = coherentKet (fun i => b i+c i) (fun _ => 0) l μ h := by
  simp only [movedKet,coherentKet,tensor_mul_productKet,yMatrix_zero,one_mul,
    Matrix.mulVec_mulVec,yMatrix_add]

/-- Each term of the moved full-register Born readout is explicitly
cos(l+μ)+i sin(l+μ)cos(b+c). -/
public theorem moved_target_score (b c l μ : W → ℝ) : targetY (movedKet b c l μ) =
    (∏ i, (⟨Real.cos (l i+μ i),Real.sin (l i+μ i)*Real.cos (b i+c i)⟩ : ℂ)).im := by
  simp_rw [show movedKet b c l μ = coherentKet (fun i => b i+c i) (fun _ => 0) l μ by
    funext h; exact movedKet_eq b c l μ h,coherent_target_score]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  apply Complex.ext <;> simp [factor,interleaved,Real.cos_add (l i),Real.sin_add (l i)] <;> ring

/-- The zero gate word on a control contributes a unit overlap at every
angle in both uploads. -/
public theorem zeroBankFactor (b c : ℝ) : factor b c 0 0 = 1 := by
  apply Complex.ext <;> simp [factor,interleaved]

/-- Specialization of the actual coherent register to the strongly coupled
one-hot input used in the population counterexample. -/
public theorem strong_coherent_Born (k : ℕ) (v : Fin (2*k+2) → ℝ) (i : Fin (2*k+2)) :
    let z := fun j => if j=i then v i else 0
    targetY (coherentKet z z (fun _ => Real.pi/2) (fun _ => Real.pi/2)) = Real.sin (v i)^2 := by
  intro z
  rw [coherent_target_score]
  exact strongScore_eq k v i

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
