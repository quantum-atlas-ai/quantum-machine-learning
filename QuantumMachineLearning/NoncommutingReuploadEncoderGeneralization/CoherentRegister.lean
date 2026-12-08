module

public import Qatlib.Foundations.MatrixAlgebra.TensorSupport
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ConditionalOverlap
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.ControlledFourier

set_option autoImplicit false
set_option warningAsError true

/-!
# The full-register target interference of two coherent ZZ banks

A tensor-product upload is applied as a matrix to the entire control
register. A bank of target-control ZZ gates has exactly its two diagonal
blocks (one per target bit). The target Y Born expectation keeps the inner
product between these two evolved control branches.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open Matrix
open scoped Classical

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Amplitudes for two control outcomes, indexed by the computational bit. -/
@[expose] public def twoAmps (a b : ℂ) : Bool → ℂ
  | false => a
  | true => b

/-- Control rotation about the Pauli Y axis. -/
@[expose] public noncomputable def yMatrix (b : ℝ) : Matrix Bool Bool ℂ := fun i j =>
  if i = j then (Real.cos (b/2) : ℂ) else if i then (Real.sin (b/2):ℂ) else -(Real.sin (b/2):ℂ)

/-- ZZ at fixed target value; the product over the bank uses the same target
in every two-wire gate. False and true index its +1 and −1 eigenstates. -/
@[expose] public noncomputable def zzBlock (b : ℝ) (h : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun u => rotationPhase (if h=u then -(b/2) else b/2)

/-- Product of wire-wise amplitudes on a possibly entangled target/control
state conditioned on one of the two target outcomes. -/
@[expose] public noncomputable def productKet (u : W → Bool → ℂ) : (W → Bool) → ℂ :=
  fun z => ∏ i, u i (z i)

/-- Applying a full tensor matrix to a product ket equals acting on each
wire. The global matrix-vector multiplication sums over all bit strings. -/
public theorem tensor_mul_productKet (M : W → Matrix Bool Bool ℂ) (u : W → Bool → ℂ) :
    (tensor M).mulVec (productKet u) = productKet (fun i => (M i).mulVec (u i)) := by
  funext z
  change (∑ y : W → Bool, (∏ i, M i (z i) (y i))*(∏ i, u i (y i))) = ∏ i, ∑ j, M i (z i) j*u i j
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => M i (z i) j*u i j)).symm

/-- Actual register evolution of the target in |+> and controls in zero.
The common normalization 1/sqrt(2) is accounted for in the Born formula. -/
@[expose] public noncomputable def coherentKet (b c l μ : W → ℝ) (h : Bool) : (W → Bool) → ℂ :=
  (tensor (fun i => zzBlock (μ i) h)).mulVec
    ((tensor (fun i => yMatrix (c i))).mulVec
      ((tensor (fun i => zzBlock (l i) h)).mulVec
        ((tensor (fun i => yMatrix (b i))).mulVec (productKet (fun _ => twoAmps 1 0)))))

/-- Four local operations in the very same order as the register circuit. -/
@[expose] public noncomputable def localKet (b c l μ : ℝ) (h : Bool) : Bool → ℂ :=
  (zzBlock μ h).mulVec ((yMatrix c).mulVec ((zzBlock l h).mulVec ((yMatrix b).mulVec (twoAmps 1 0))))

/-- Conditional full-register amplitudes factor after both data uploads. -/
public theorem coherentKet_product (b c l μ : W → ℝ) (h : Bool) :
    coherentKet b c l μ h = productKet (fun i => localKet (b i) (c i) (l i) (μ i) h) := by
  unfold coherentKet localKet
  simp only [tensor_mul_productKet]

/-- Matrix expectation of target Y on two conditional amplitudes. Its two
off-diagonal entries are −i and i; |+> supplies the factor one half. -/
@[expose] public noncomputable def targetY {I : Type} [Fintype I] (ket : Bool → I → ℂ) : ℝ :=
  ((∑ z, (star (ket false z)*(-Complex.I*ket true z) +
          star (ket true z)*(Complex.I*ket false z)))/2).re

/-- The off-diagonal Born terms recover the imaginary part of the overlap
with the correct sign and normalization. -/
public theorem targetY_im {I : Type} [Fintype I] (ket : Bool → I → ℂ) :
    targetY ket = (∑ z, star (ket false z)*ket true z).im := by
  rw [targetY]
  simp only [Complex.div_ofNat_re,Complex.re_sum,Complex.im_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  simp [Complex.add_re,Complex.mul_re,Complex.mul_im]
  ring

/-- The imaginary part of a product of single-control overlaps equals
the actual Y measurement on the coherent register, at every width. -/
public theorem coherentRegister_product (b c l μ : W → ℝ) :
    targetY (coherentKet b c l μ) =
      (∏ i, ∑ z, star (localKet (b i) (c i) (l i) (μ i) false z) *
             localKet (b i) (c i) (l i) (μ i) true z).im := by
  rw [targetY_im]
  let u := fun i z => star (localKet (b i) (c i) (l i) (μ i) false z) *
    localKet (b i) (c i) (l i) (μ i) true z
  have h (z : W → Bool) : star (coherentKet b c l μ false z)*coherentKet b c l μ true z = ∏ i, u i (z i) := by
    simp only [coherentKet_product,productKet, u, Finset.prod_mul_distrib]
    rw [show star (∏ i, localKet (b i) (c i) (l i) (μ i) false (z i)) =
      ∏ i, star (localKet (b i) (c i) (l i) (μ i) false (z i)) from
      map_prod (starRingEnd ℂ) _ _]
  simp_rw [h]
  exact congrArg Complex.im (Fintype.prod_sum u).symm

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
