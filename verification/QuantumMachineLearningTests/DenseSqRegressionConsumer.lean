module

import QuantumMachineLearning.DenseSqRegression.BlockFamily

/-!
# Strict consumer of the Hadamard block family

Instantiates the exported identity `hadamard_quartic_gap` on the Hadamard
block family: the Bakshi–Tang monomial equals the dense sampling lower
monomial times one further factor `κ_F²`.
-/

set_option autoImplicit false

section
open QuantumMachineLearning.DenseSqRegression

example (n : Nat) :
    bakshiTangMonomial (hadamardFamilyKappaFSq n) hadamardFamilyKappaSq
        hadamardFamilyGammaSq hadamardFamilyGammaSq =
      denseSamplingLowerMonomial (hadamardFamilyKappaFSq n) * hadamardFamilyKappaFSq n :=
  hadamard_quartic_gap n
end
