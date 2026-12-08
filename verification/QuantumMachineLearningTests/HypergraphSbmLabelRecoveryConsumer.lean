module

import QuantumMachineLearning.HypergraphSbmLabelRecovery.SmallestLikelihood

/-!
# Strict consumer of the smallest-likelihood certificate

Instantiates the exported identity `partial_label_marginal`: summing the
interaction numerator over the last vertex cancels.
-/

namespace QuantumMachineLearningTests.HypergraphSbmLabelRecoveryConsumer

open QuantumMachineLearning.HypergraphSbmLabelRecovery in
theorem hypergraphPartialMarginal (x : Fin 4 → Fin 3) :
    fNum (withLast x 0) + fNum (withLast x 1) + fNum (withLast x 2) = 0 :=
  partial_label_marginal x

end QuantumMachineLearningTests.HypergraphSbmLabelRecoveryConsumer
