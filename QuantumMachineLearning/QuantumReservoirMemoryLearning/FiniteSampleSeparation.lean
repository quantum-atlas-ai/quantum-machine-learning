module

public import Mathlib.Tactic.NormNum

public section

/-!

# Finite-sample separation of memory and product-task loss

Scalar state-affine trajectory of the qubit readout in the research draft
`finite-sample-separation`.
The coordinate update is `x ↦ (x + u) / 2`, started at `0`, on the input word
`(1, 1, -1, -1)`. The regression window is the last three times. Both targets
are read from that same coordinate by an affine function `a + b x`.

`trajectory_values`, `sample_moments`, `readout_coefficients`,
`residual_separation`, and `finiteSampleSeparation` state the exact rational
identities: the two targets have centered second moment `8/3`, while the sums
of squared residuals are `2/7` and `18/7`. The normalized losses are `3/28`
and `27/28`. The squared correlations `25/28` and `1/28` add to `13/14`, not
to `1`. The definitions are reducible so `norm_num` can evaluate them.

This module does not formalize complete positivity, finite-shot noise, an
infinite-past filter, or any uniform risk bound.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.QuantumReservoirMemoryLearning

/-- One step of the scalar state-affine recurrence `x ↦ (x + u) / 2`. -/
abbrev sasStep (x u : Rat) : Rat := (x + u) / 2

/-- Initial Bloch coordinate, the maximally mixed state. -/
abbrev x0 : Rat := 0

/-- First input symbol. -/
abbrev u1 : Rat := 1

/-- Second input symbol. -/
abbrev u2 : Rat := 1

/-- Third input symbol. -/
abbrev u3 : Rat := -1

/-- Fourth input symbol. -/
abbrev u4 : Rat := -1

/-- State after the first input. -/
abbrev x1 : Rat := sasStep x0 u1

/-- State after the second input. -/
abbrev x2 : Rat := sasStep x1 u2

/-- State after the third input. -/
abbrev x3 : Rat := sasStep x2 u3

/-- State after the fourth input. -/
abbrev x4 : Rat := sasStep x3 u4

/-- Delay-zero memory target at the second time. -/
abbrev y2 : Rat := u2

/-- Delay-zero memory target at the third time. -/
abbrev y3 : Rat := u3

/-- Delay-zero memory target at the fourth time. -/
abbrev y4 : Rat := u4

/-- Consecutive-product target at the second time. -/
abbrev z2 : Rat := u2 * u1

/-- Consecutive-product target at the third time. -/
abbrev z3 : Rat := u3 * u2

/-- Consecutive-product target at the fourth time. -/
abbrev z4 : Rat := u4 * u3

/-- Arithmetic mean of three rational samples. -/
abbrev mean3 (a b c : Rat) : Rat := (a + b + c) / 3

/-- Mean of the three measured coordinates. -/
abbrev mx : Rat := mean3 x2 x3 x4

/-- Mean of the delay-zero targets. -/
abbrev my : Rat := mean3 y2 y3 y4

/-- Mean of the product targets. -/
abbrev mz : Rat := mean3 z2 z3 z4

/-- Centered second moment of the measured coordinate. -/
abbrev sxx : Rat :=
  (x2 - mx) * (x2 - mx) + (x3 - mx) * (x3 - mx) + (x4 - mx) * (x4 - mx)

/-- Centered second moment of the delay-zero target. -/
abbrev syy : Rat :=
  (y2 - my) * (y2 - my) + (y3 - my) * (y3 - my) + (y4 - my) * (y4 - my)

/-- Centered second moment of the product target. -/
abbrev szz : Rat :=
  (z2 - mz) * (z2 - mz) + (z3 - mz) * (z3 - mz) + (z4 - mz) * (z4 - mz)

/-- Centered covariance of the coordinate with the delay-zero target. -/
abbrev sxy : Rat :=
  (x2 - mx) * (y2 - my) + (x3 - mx) * (y3 - my) + (x4 - mx) * (y4 - my)

/-- Centered covariance of the coordinate with the product target. -/
abbrev sxz : Rat :=
  (x2 - mx) * (z2 - mz) + (x3 - mx) * (z3 - mz) + (x4 - mx) * (z4 - mz)

/-- Centered covariance of the two targets. -/
abbrev syz : Rat :=
  (y2 - my) * (z2 - mz) + (y3 - my) * (z3 - mz) + (y4 - my) * (z4 - mz)

/-- Slope of the affine delay-zero readout. -/
abbrev bMem : Rat := sxy / sxx

/-- Intercept of the affine delay-zero readout. -/
abbrev aMem : Rat := my - bMem * mx

/-- Slope of the affine product readout. -/
abbrev bPred : Rat := sxz / sxx

/-- Intercept of the affine product readout. -/
abbrev aPred : Rat := mz - bPred * mx

/-- Sum of squared residuals of the delay-zero readout. -/
abbrev sseMem : Rat :=
  (y2 - aMem - bMem * x2) * (y2 - aMem - bMem * x2) +
    (y3 - aMem - bMem * x3) * (y3 - aMem - bMem * x3) +
    (y4 - aMem - bMem * x4) * (y4 - aMem - bMem * x4)

/-- Sum of squared residuals of the product readout. -/
abbrev ssePred : Rat :=
  (z2 - aPred - bPred * x2) * (z2 - aPred - bPred * x2) +
    (z3 - aPred - bPred * x3) * (z3 - aPred - bPred * x3) +
    (z4 - aPred - bPred * x4) * (z4 - aPred - bPred * x4)

/-- The driven coordinate stays on the stated Bloch values. -/
theorem trajectory_values :
    x1 = 1 / 2 ∧ x2 = 3 / 4 ∧ x3 = -1 / 8 ∧ x4 = -9 / 16 ∧
      -1 ≤ x1 ∧ x1 ≤ 1 ∧ -1 ≤ x2 ∧ x2 ≤ 1 ∧
      -1 ≤ x3 ∧ x3 ≤ 1 ∧ -1 ≤ x4 ∧ x4 ≤ 1 := by
  norm_num

/-- The two targets have one common second moment and unequal covariances. -/
theorem sample_moments :
    sxx = 343 / 384 ∧ syy = 8 / 3 ∧ szz = 8 / 3 ∧
      sxy = 35 / 24 ∧ sxz = 7 / 24 ∧ syz = 4 / 3 := by
  norm_num

/-- The affine readouts are the stated rational coefficients. -/
theorem readout_coefficients :
    bMem = 80 / 49 ∧ aMem = -18 / 49 ∧ bPred = 16 / 49 ∧ aPred = 16 / 49 := by
  norm_num

/-- Direct residuals agree with the centered formula and are strictly ordered. -/
theorem residual_separation :
    sseMem = syy - sxy * sxy / sxx ∧ ssePred = szz - sxz * sxz / sxx ∧
      sseMem = 2 / 7 ∧ ssePred = 18 / 7 ∧ sseMem < ssePred := by
  norm_num

/-- Normalized losses differ, and the squared correlations do not sum to one. -/
theorem finiteSampleSeparation :
    sseMem / syy = 3 / 28 ∧ ssePred / szz = 27 / 28 ∧
      1 - sseMem / syy = 25 / 28 ∧ 1 - ssePred / szz = 1 / 28 ∧
      (1 - sseMem / syy) + (1 - ssePred / szz) = 13 / 14 ∧
      (1 - sseMem / syy) + (1 - ssePred / szz) ≠ 1 := by
  norm_num

end QuantumMachineLearning.QuantumReservoirMemoryLearning
