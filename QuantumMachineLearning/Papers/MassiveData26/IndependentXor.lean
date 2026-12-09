module

public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.IndependentWeightedEstimator
public import Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bias of the XOR of independent bits

Lemma E.35 of arXiv:2604.07639v2, citing Assadi and N., *Graph Streaming Lower
Bounds for Parameter Estimation and Property Testing via a Streaming XOR
Lemma*, Proposition A.9. Each coordinate may have its own Bernoulli law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The Fourier sign maps false to one and true to minus one. -/
def xorBitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The XOR of a finite record is true exactly when its number of true bits is odd. -/
def xorRecord {n : ℕ} (record : Fin n → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun i => record i).card)

/-- The bias of a Boolean payoff is the absolute difference of its two outcome probabilities. -/
def bitBias {X : Type} [Fintype X] (law : FinDist X) (bit : X → Bool) : ℝ :=
  |law.expect (fun x => xorBitSign (bit x))|

/-- The parity sign is the product of the coordinate signs, including the empty record. -/
theorem xorBitSign_record {n : ℕ} (record : Fin n → Bool) :
    xorBitSign (xorRecord record) = ∏ i, xorBitSign (record i) := by
  classical
  simpa [xorBitSign, xorRecord] using
    (Qatlib.Papers.WildcardSrch12.MainResults.OneQueryCGT.sign_prod_eq
      record (fun _ => true)).symm

/-- A Boolean law's bias is the absolute difference of its masses on false and true. -/
theorem bitBias_id (law : FinDist Bool) :
    bitBias law id = |law.prob false - law.prob true| := by
  simp [bitBias, FinDist.expect, xorBitSign, sub_eq_add_neg, add_comm]

/-- Lemma E.35: for independent bits, the parity bias equals the product of the
individual biases. The joint law is the actual product law of the given marginals. -/
theorem independentXor_bias {n : ℕ} (marginal : Fin n → FinDist Bool) :
    bitBias (independentSampleLaw marginal) xorRecord =
      ∏ i, |(marginal i).prob false - (marginal i).prob true| := by
  unfold bitBias
  simp only [xorBitSign_record]
  rw [independentSampleLaw_expect_prod marginal (fun _ => xorBitSign), Finset.abs_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact bitBias_id (marginal i)

end
end
end QuantumMachineLearning.Papers.MassiveData26
