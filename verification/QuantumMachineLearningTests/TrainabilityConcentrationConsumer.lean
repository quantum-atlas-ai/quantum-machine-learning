module

import QuantumMachineLearning.TrainabilityConcentration.NormalizedWeight

/-!
# Strict consumer of the centered constant-8 tail bound

Instantiates the exported bound `iid_centered_constant8_scale` at the
threshold `t = k² / N` on a finite i.i.d. product of rational atoms.
-/

set_option autoImplicit false

section
open QuantumMachineLearning.TrainabilityConcentration

example (law : List ScalarAtom) (n : Nat) (k : Rat)
    (hn : 0 < n) (hW : scalarWeightSum law = 1) (hmu : scalarMean law ≠ 0)
    (hval : ∀ a ∈ law, 0 ≤ a.value) (hw : ∀ a ∈ law, 0 ≤ a.weight) (hk : 0 < k) :
    atomMassGe (k * k / (n : Rat)) (iidTwoCopies law n) ≤
      (8 * (scalarVariance law / ((n : Rat) * scalarMean law * scalarMean law))) /
        (k * k / (n : Rat)) :=
  iid_centered_constant8_scale law n k hn hW hmu hval hw hk

end
