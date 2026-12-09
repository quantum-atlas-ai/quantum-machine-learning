import QuantumMachineLearning.QuantumParameterGeneration.ShiftedTail

/-! Independent full-type consumers of the shifted-tail endpoints.
The general record theorem has neither pointwise nonnegativity nor `NeZero T`
as a premise. The empirical consumers retain `2 ≤ M ≤ T` explicitly.
These are estimator-specific bounds, with no algorithmic cost claim. -/

set_option autoImplicit false
open Qatlib.QuantumParameterGeneration
open scoped BigOperators

example {M T : ℕ} [NeZero M]
    {X : (Fin T → Fin M) → ℝ} {a v ε : ℝ}
    (hε : 0 ≤ ε) (hεa : ε < a)
    (hmean : a ≤ expRecord M T X)
    (hsecond : expRecord M T (fun f => (X f) ^ 2) ≤ v) :
    (a - ε) ^ 2 / (v - 2 * a * ε + ε ^ 2)
      ≤ recordProb M T {f : Fin T → Fin M | ε < X f} :=
  recordProb_ge_shifted_second_moment hε hεa hmean hsecond

example {M T : ℕ} [NeZero M] [NeZero T] :
    expRecord M T (fun f =>
      (∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|) ^ 2)
      ≤ ((M - 1 : ℕ) : ℝ) / (T : ℝ) :=
  exp_l1_sq_le

example {M T : ℕ} [NeZero M] [NeZero T]
    (hM2 : 2 ≤ M) (hTM : M ≤ T) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    (1 - θ) ^ 2 / (4 - 2 * θ + θ ^ 2)
      ≤ recordProb M T {f : Fin T → Fin M |
        θ * ((1 / 2) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ)))
          < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} :=
  l1_tail_shifted_theta hM2 hTM hθ0 hθ1

example {M T : ℕ} [NeZero M] [NeZero T]
    (hM2 : 2 ≤ M) (hTM : M ≤ T) :
    (1 : ℝ) / 13 ≤ recordProb M T {f : Fin T → Fin M |
      (1 / 4) * Real.sqrt (((M - 1 : ℕ) : ℝ) / (T : ℝ))
        < ∑ i, |countAt M T f i / (T : ℝ) - 1 / (M : ℝ)|} :=
  l1_tail_shifted_half hM2 hTM

-- No nonzero-record-length assumption is smuggled into the generic theorem.
example {M : ℕ} [NeZero M]
    {X : (Fin 0 → Fin M) → ℝ} {a v ε : ℝ}
    (hε : 0 ≤ ε) (hεa : ε < a)
    (hmean : a ≤ expRecord M 0 X)
    (hsecond : expRecord M 0 (fun f => (X f) ^ 2) ≤ v) :
    (a - ε) ^ 2 / (v - 2 * a * ε + ε ^ 2)
      ≤ recordProb M 0 {f : Fin 0 → Fin M | ε < X f} :=
  recordProb_ge_shifted_second_moment hε hεa hmean hsecond

-- M=1 is admitted by the second-moment bound, with zero right hand side.
example {T : ℕ} [NeZero T] :
    expRecord 1 T (fun f =>
      (∑ i, |countAt 1 T f i / (T : ℝ) - 1 / (1 : ℝ)|) ^ 2) ≤ 0 := by
  simpa using (exp_l1_sq_le (M := 1) (T := T))

#print axioms Qatlib.QuantumParameterGeneration.recordProb_ge_shifted_second_moment
#print axioms Qatlib.QuantumParameterGeneration.exp_l1_sq_le
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_shifted_theta
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_shifted_half
