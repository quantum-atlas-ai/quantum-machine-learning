module

public import Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
public import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.FiniteLikelihoodConcentration

/-!
# Diagonal-qubit implementation of the shot oracle

The finite shot law determines an actual qubit density matrix. Fresh
preparation and computational-basis measurement yield the independent
record distribution used by the routing upper and lower bounds.

-/

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout

namespace QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- A qubit density operator encoding the fresh Bernoulli outcome law on its diagonal. -/
@[expose] public noncomputable def diagonalShotState (p : FinDist Bool) : MState Bool :=
  MState.ofClassical (ProbDistribution.mk' p.prob p.nonneg p.sum_one)

/-- Measuring the diagonal qubit in the computational basis reproduces the same shot law. -/
public theorem diagonalShot_probability (p : FinDist Bool) (b : Bool) :
    (((basisPOVM Bool).measure (diagonalShotState p)) b : ℝ) = p.prob b := by
  rw [basis_probability]
  change (Matrix.diagonal (fun i : Bool => ((p.prob i : ℝ) : ℂ)) b b).re = _
  simp

/-- Every fresh preparation and measurement contributes its physical outcome
probability to the same product record law used in the stopping proofs. -/
public theorem diagonalShot_record {n : ℕ} (p : FinDist Bool) (s : Fin n → Bool) :
    (∏ i, (((basisPOVM Bool).measure (diagonalShotState p)) (s i) : ℝ)) =
      p.probOf s := by
  simp_rw [diagonalShot_probability]
  rfl

end QuantumMachineLearning.FiniteShotQuantumExpertRouting
