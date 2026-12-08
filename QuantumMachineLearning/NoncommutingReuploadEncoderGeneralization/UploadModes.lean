module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option warningAsError true

/-!
# The three Fourier coefficients of a data rotation

All estimates hold for non-Hermitian coefficients in an arbitrary complex
normed operator algebra. Taking that algebra on the entire register includes
spectator wires. For a Pauli axis, the two complementary projections have
sum one, difference of norm one, and individual norm at most one.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The operator spectral band with no change of eigenvalue. -/
@[expose] public def zeroMode (p q x : A) : A := p*x*p + q*x*q

/-- Expanding the two spectral factors in the actual conjugation. The complex
scalars a,b are opposite half-angle phases satisfying a*b=1. -/
public theorem upload_three_modes (a b : ℂ) (h : a*b = 1) (p q x : A) :
    (a • p + b • q) * x * (b • p + a • q) =
      zeroMode p q x + (a*a) • (p*x*q) + (b*b) • (q*x*p) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, h,
    show b*a = 1 by simpa [mul_comm] using h, one_smul, zeroMode]
  abel

omit [NormedAlgebra ℂ A] in
/-- A contraction multiplied on both sides by contractions remains bounded
in operator norm by the original coefficient. -/
private theorem norm_sandwich (p q x : A) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) :
    ‖p*x*q‖ ≤ ‖x‖ := by
  calc
    _ ≤ (‖p‖ * ‖x‖) * ‖q‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1 * ‖x‖) * 1 := by gcongr
    _ = _ := by ring

/-- Pinching is contractive: twice its value is the sum of x and its
conjugation by the difference of the complementary spectral projections. -/
public theorem zeroMode_norm_le (p q x : A) (hs : p+q = 1) (hu : ‖p-q‖ ≤ 1) :
    ‖zeroMode p q x‖ ≤ ‖x‖ := by
  have hsum : (2 : ℂ) • zeroMode p q x = x + (p-q)*x*(p-q) := by
    change (2 : ℂ) • (p*x*p + q*x*q) = _
    rw [show x + (p-q)*x*(p-q) = (p+q)*x*(p+q) + (p-q)*x*(p-q) by simp [hs]]
    rw [two_smul ℂ]
    noncomm_ring
  have hn := (norm_add_le x ((p-q)*x*(p-q))).trans (add_le_add (le_refl ‖x‖)
    (norm_sandwich (p-q) (p-q) x hu hu))
  rw [← hsum, norm_smul] at hn
  norm_num at hn
  linarith

/-- Summed weighted operator mass of the three bands on one active wire.
A spectator factor may be present inside every operator. -/
public theorem upload_mode_mass_le (v : ℝ) (hv : 0 ≤ v) (p q x : A)
    (hs : p+q = 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (hu : ‖p-q‖ ≤ 1) :
    ‖zeroMode p q x‖ + v * ‖p*x*q‖ + v * ‖q*x*p‖ ≤ (1+2*v) * ‖x‖ := by
  have h0 := zeroMode_norm_le p q x hs hu
  have h1 := mul_le_mul_of_nonneg_left (norm_sandwich p q x hp hq) hv
  have h2 := mul_le_mul_of_nonneg_left (norm_sandwich q p x hq hp) hv
  linarith

/-- The positive spectral projector of a Pauli involution. -/
@[expose] public noncomputable def plusBand (u : A) : A := (2 : ℂ)⁻¹ • (1+u)

/-- The negative spectral projector on the same register. -/
@[expose] public noncomputable def minusBand (u : A) : A := (2 : ℂ)⁻¹ • (1-u)

/-- Building both spectral bands from the actual axis establishes each norm
condition. The weighted estimate therefore holds on every extended register
with a contractive Pauli axis and an arbitrary operator coefficient. -/
public theorem axis_mode_mass_le [NormOneClass A] (v : ℝ) (hv : 0 ≤ v) (u x : A)
    (hu : ‖u‖ ≤ 1) :
    ‖zeroMode (plusBand u) (minusBand u) x‖ +
      v * ‖plusBand u * x * minusBand u‖ + v * ‖minusBand u * x * plusBand u‖ ≤
      (1+2*v)*‖x‖ := by
  have htwo (z : A) : (2 : ℂ)⁻¹ • (z+z) = z := by
    rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hs : plusBand u + minusBand u = 1 := by
    rw [plusBand, minusBand, ← smul_add, show (1+u)+(1-u) = (1:A)+1 by abel, htwo]
  have hd : plusBand u - minusBand u = u := by
    rw [plusBand, minusBand, ← smul_sub, show (1+u)-(1-u) = u+u by abel, htwo]
  have hp : ‖plusBand u‖ ≤ 1 := by
    rw [plusBand, norm_smul, norm_inv]
    norm_num
    linarith [norm_add_le (1:A) u, norm_one (α := A)]
  have hq : ‖minusBand u‖ ≤ 1 := by
    rw [minusBand, norm_smul, norm_inv]
    norm_num
    linarith [norm_sub_le (1:A) u, norm_one (α := A)]
  exact upload_mode_mass_le v hv _ _ _ hs hp hq (by rw [hd]; exact hu)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
