module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Interference in a twice-encoded control

The two conditional state amplitudes are evaluated on each computational-basis
outcome of the control. Their overlap gives the complex factor entering the
target Y readout. The second theorem isolates the contribution from moving the
first ZZ coupling across the second encoding.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

/-- In the negative target branch the second real data rotation takes the two
amplitudes to c*z*p - d*y*r and d*z*p + c*y*r. The positive branch is their
conjugate for real data angles and conjugate half phases. The final ZZ rotation
contributes its full phases u,v after taking the overlap. -/
public theorem conditionalOverlap_split (p r c d z y u v : ℂ) (h : z * y = 1) :
    u * (c * z * p - d * y * r)^2 + v * (d * z * p + c * y * r)^2 =
      p^2 * z^2 * (c^2 * u + d^2 * v) + r^2 * y^2 * (d^2 * u + c^2 * v) +
        2 * p * r * c * d * (v - u) := by
  calc
    _ = p^2 * z^2 * (c^2 * u + d^2 * v) + r^2 * y^2 * (d^2 * u + c^2 * v) +
        2 * p * r * c * d * (v - u) * (z * y) := by ring
    _ = _ := by rw [h, mul_one]

/-- Real and imaginary parts of one conditional-overlap factor, expressed in
the sine and cosine coordinates of b,c,lambda,mu in that order. -/
@[expose] public noncomputable def interleaved (cb sb cc sc cl sl cm sm : ℝ) : ℝ × ℝ :=
  (cm * cl - sm * cc * sl, cb * (cm * sl + sm * cc * cl) - sm * sc * sb)

/-- The same rotations with the first coupling moved across the second upload. -/
@[expose] public noncomputable def contiguous (cb sb cc sc cl sl cm sm : ℝ) : ℝ × ℝ :=
  (cm * cl - sm * sl, (cm * sl + sm * cl) * (cb * cc - sb * sc))

public theorem orderResidual (cb sb cc sc cl sl cm sm : ℝ) :
    interleaved cb sb cc sc cl sl cm sm - contiguous cb sb cc sc cl sl cm sm =
      (sm * sl * (1 - cc),
       cm * sl * (cb - (cb * cc - sb * sc)) + sm * (cl - 1) * sb * sc) := by
  apply Prod.ext <;> change _ - _ = _ <;> simp only [interleaved, contiguous] <;> ring

/-- At pi/2 in both coupling banks the real part is -cos c and the imaginary
part is -sin c sin b. The one-hot construction uses the same angle twice. -/
public theorem strongFactor (cb sb cc sc : ℝ) :
    interleaved cb sb cc sc 0 1 0 1 = (-cc, -sc * sb) := by
  simp [interleaved]

/-- Complex overlap of the conditional control states at the given angles. -/
@[expose] public noncomputable def factor (b c l u : ℝ) : ℂ :=
  let z := interleaved (Real.cos b) (Real.sin b) (Real.cos c) (Real.sin c)
    (Real.cos l) (Real.sin l) (Real.cos u) (Real.sin u)
  ⟨z.1, z.2⟩

/-- All inactive one-hot controls contribute a minus sign. -/
public theorem inactiveStrong : factor 0 0 (Real.pi / 2) (Real.pi / 2) = -1 := by
  apply Complex.ext <;> simp [factor, interleaved]

/-- With an odd number of inactive controls the Y score of a single active
twice-uploaded angle is its squared sine. -/
public theorem oneHotReadout (k : ℕ) (b : ℝ) :
    (((List.replicate (2*k+1) (factor 0 0 (Real.pi/2) (Real.pi/2))).prod) *
       factor b b (Real.pi/2) (Real.pi/2)).im = Real.sin b ^ 2 := by
  rw [inactiveStrong, List.prod_replicate, pow_succ, pow_mul]
  have h : (-1 : ℂ)^2 = 1 := by ring
  rw [h, one_pow, one_mul]
  simp [factor, interleaved]
  ring


end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
