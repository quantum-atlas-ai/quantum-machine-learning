module

public import QuantumMachineLearning.Papers.MassiveData26.DiscrepancyTensor
public import Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
import Mathlib.Tactic.FieldSimp

/-!

# Bias bounds for general low-discrepancy encodings

Corollaries E.12 and E.13 in point-probability form combine the
tensor rectangle estimate of E.11 with the weighted-rectangle
lemmas of E.9 and E.10. The projection laws can have dependencies
between the blocks on either side.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)

noncomputable section
@[expose] public section

/-- The parity of the gadget applied to corresponding blocks. -/
def blockGadgetParity {m b : ℕ} (g : BitString b → BitString b → Bool)
    (x y : BlockBits m b) : Bool :=
  xorRecord (fun i => g (x i) (y i))

/-- The discrepancy hypothesis holds in either orientation. -/
theorem RectangleDiscrepancyAtMost.transpose {b : ℕ} {g : BitString b → BitString b → Bool}
    {d : ℝ} (h : RectangleDiscrepancyAtMost g d) :
    RectangleDiscrepancyAtMost (fun x y => g y x) d := by
  intro X Y
  rw [Finset.sum_comm]
  exact h Y X

/-- The factor 64 per block adds exactly six bits per block to the
unnormalized rectangle exponent. -/
theorem blockParity_discrepancyScale (η : ℝ) (m b : ℕ) :
    (64 * (2 : ℝ) ^ (-η * b)) ^ m * ((2 : ℝ) ^ (m * b)) ^ 2 =
      (2 : ℝ) ^ (((2 - η) * b + 6) * m) := by
  rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← pow_mul, ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  push_cast
  congr 1
  ring

private theorem blockGadgetParity_rectangle {m b : ℕ}
    (g : BitString b → BitString b → Bool) {η : ℝ}
    (hg : RectangleDiscrepancyAtMost g ((2 : ℝ) ^ (-η * b))) :
    HasRectangleBound (fun x y : BlockBits m b => xorBitSign (blockGadgetParity g x y))
      ((2 : ℝ) ^ (((2 - η) * b + 6) * m)) := by
  intro R S
  exact (blockParity_rectangle_upper g hg m R S).trans_eq (blockParity_discrepancyScale η m b)

/-- The unnormalized rectangle sums of every parity power are
bounded by the indicated exponent per bit. -/
def HasEncodingParityBound {b : ℕ} (g : BitString b → BitString b → Bool) (κ : ℝ) : Prop :=
  ∀ m, HasRectangleBound (fun x y : BlockBits m b => xorBitSign (blockGadgetParity g x y))
    ((2 : ℝ) ^ (κ * b * m))

/-- Transposition interchanges the two sides of every block rectangle. -/
theorem HasEncodingParityBound.transpose {b : ℕ} {g : BitString b → BitString b → Bool}
    {κ : ℝ} (h : HasEncodingParityBound g κ) :
    HasEncodingParityBound (fun x y => g y x) κ := by
  intro m R S
  change |∑ x ∈ R, ∑ y ∈ S, xorBitSign (blockGadgetParity g y x)| ≤ _
  rw [Finset.sum_comm]
  exact h m S R

/-- The tensor rectangle estimate gives the parity exponent for an
arbitrary low-discrepancy encoding. -/
theorem RectangleDiscrepancyAtMost.encodingParityBound {b : ℕ}
    {g : BitString b → BitString b → Bool} {η : ℝ} (hb : 0 < b)
    (h : RectangleDiscrepancyAtMost g ((2 : ℝ) ^ (-η * b))) :
    HasEncodingParityBound g (2 - η + 6 / (b : ℝ)) := by
  intro m R S
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have e : (2 - η + 6 / (b : ℝ)) * b * (m : ℝ) = ((2 - η) * b + 6) * m := by
    rw [add_mul, div_mul_cancel₀ _ hb']
  rw [e]
  exact blockGadgetParity_rectangle g h R S

/-- The inner-product rectangle discrepancy multiplied by the square of
the number of possible block inputs. -/
theorem innerProductParity_discrepancyScale (s b : ℕ) :
    (1 / Real.sqrt ((2 : ℝ) ^ (s * b))) * ((2 : ℝ) ^ (s * b)) ^ 2 =
      (2 : ℝ) ^ ((3 / 2 : ℝ) * (b : ℝ) * (s : ℝ)) := by
  let z : ℝ := b * s
  have hz : (2 : ℝ) ^ (s * b) = (2 : ℝ) ^ z := by
    rw [← Real.rpow_natCast]
    congr 1
    simp [z, Nat.cast_mul, mul_comm]
  rw [hz, Real.sqrt_eq_rpow, one_div, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast ((2 : ℝ) ^ z) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  dsimp [z]
  ring

/-- The Walsh bound for the inner-product encoding avoids the six
additional bits in the general tensor discrepancy estimate. -/
theorem innerProduct_encodingParityBound (b : ℕ) :
    HasEncodingParityBound (b := b) innerProductNoise (3 / 2) := by
  intro m R S
  rw [← innerProductParity_discrepancyScale m b]
  exact innerProductBlockParity_rectangle R S

/-- The parity-exponent hypothesis controls the bias of independent
draws of the two block tables. -/
theorem HasEncodingParityBound.bias_le {m b : ℕ}
    {g : BitString b → BitString b → Bool} {κ : ℝ} (h : HasEncodingParityBound g κ)
    (p q : FinDist (BlockBits m b)) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ u, p.prob u ≤ P) (hq : ∀ v, q.prob v ≤ Q) :
    |p.expect (fun u => q.expect (fun v => xorBitSign (blockGadgetParity g u v)))| ≤
      P * Q * (2 : ℝ) ^ (κ * b * m) :=
  weightedRectangle_bias_le _ _ (h m) p.prob q.prob P Q hP hQ p.nonneg hp q.nonneg hq

/-- The parity-exponent hypothesis controls the mass of a left table
with large conditional bias. -/
theorem HasEncodingParityBound.bad_rows_le {m b : ℕ}
    {g : BitString b → BitString b → Bool} {κ : ℝ} (h : HasEncodingParityBound g κ)
    (p q : FinDist (BlockBits m b)) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ u, p.prob u ≤ P) (hq : ∀ v, q.prob v ≤ Q) (t : ℝ) (ht : 0 < t) :
    eventMass p (fun u => t < bitBias q (blockGadgetParity g u)) ≤
      2 * (P * Q * (2 : ℝ) ^ (κ * b * m)) / t :=
  weightedRectangle_bad_row_mass_le _ _ (h m) p q P Q hP hQ hp hq t ht

/-- Parity bias for independent table projections with arbitrary
internal dependence and with the two stated point-mass bounds. -/
theorem lowDiscrepancyBlockParity_bias_le {m b : ℕ}
    (g : BitString b → BitString b → Bool) {η : ℝ}
    (hg : RectangleDiscrepancyAtMost g ((2 : ℝ) ^ (-η * b)))
    (p q : FinDist (BlockBits m b)) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ u, p.prob u ≤ P) (hq : ∀ v, q.prob v ≤ Q) :
    |p.expect (fun u => q.expect (fun v => xorBitSign (blockGadgetParity g u v)))| ≤
      P * Q * (2 : ℝ) ^ (((2 - η) * b + 6) * m) :=
  weightedRectangle_bias_le _ _ (blockGadgetParity_rectangle g hg) p.prob q.prob P Q
    hP hQ p.nonneg hp q.nonneg hq

/-- Probability of a left table whose conditional parity bias
exceeds the given threshold. -/
theorem lowDiscrepancyBlockParity_bad_rows_le {m b : ℕ}
    (g : BitString b → BitString b → Bool) {η : ℝ}
    (hg : RectangleDiscrepancyAtMost g ((2 : ℝ) ^ (-η * b)))
    (p q : FinDist (BlockBits m b)) (P Q : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : ∀ u, p.prob u ≤ P) (hq : ∀ v, q.prob v ≤ Q) (t : ℝ) (ht : 0 < t) :
    eventMass p (fun u => t < bitBias q (blockGadgetParity g u)) ≤
      2 * (P * Q * (2 : ℝ) ^ (((2 - η) * b + 6) * m)) / t :=
  weightedRectangle_bad_row_mass_le _ _ (blockGadgetParity_rectangle g hg) p q P Q
    hP hQ hp hq t ht

end
end
end QuantumMachineLearning.Papers.MassiveData26
