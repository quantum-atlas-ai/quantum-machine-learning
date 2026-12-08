module

import QuantumMachineLearning.QuantumReservoirMemoryLearning.FiniteSampleSeparation

/-!
# Strict consumer of the finite-sample separation

Instantiates the exported statement `finiteSampleSeparation` on the fixed
input word: `1 - sseMem / syy` equals `25 / 28` and `1 - ssePred / szz` equals
`1 / 28`.
-/

namespace QuantumMachineLearningTests.QuantumReservoirMemoryLearningConsumer

open QuantumMachineLearning.QuantumReservoirMemoryLearning in
theorem reservoirReadoutSeparation :
    (1 - sseMem / syy) = 25 / 28 ∧ (1 - ssePred / szz) = 1 / 28 :=
  ⟨finiteSampleSeparation.2.2.1, finiteSampleSeparation.2.2.2.1⟩

end QuantumMachineLearningTests.QuantumReservoirMemoryLearningConsumer
