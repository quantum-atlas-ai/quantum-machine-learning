module

import QuantumMachineLearning.FiniteShotQuantumExpertRouting.DiagonalShot

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators
open Qatlib.Concepts.ChannelTheory.Naimark.UnitaryReadout
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting

/-- The stopping proofs use the same product law as the physical computational-basis experiment. -/
example {n : ℕ} (p : FinDist Bool) (s : Fin n → Bool) :
    (∏ i, (((basisPOVM Bool).measure (diagonalShotState p)) (s i) : ℝ)) = p.probOf s :=
  diagonalShot_record p s

#print axioms diagonalShot_probability
#print axioms diagonalShot_record
