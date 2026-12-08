module

import QuantumMachineLearning.HybridNeuralEncoderGeneralization.PermutationTrace

set_option warningAsError true
set_option autoImplicit false

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- Matching two controls in sorted order reduces the negative log of the
product of their squared state overlaps. -/
example {u u' v v' : ℝ} (hu : u ≤ u') (hv : v ≤ v')
    (ha : u - v' ∈ Set.Ioo (-Real.pi) Real.pi)
    (hb : u' - v ∈ Set.Ioo (-Real.pi) Real.pi) :
    -2 * Real.log (Real.cos ((u - v) / 2)) +
        (-2 * Real.log (Real.cos ((u' - v') / 2))) ≤
      -2 * Real.log (Real.cos ((u - v') / 2)) +
        (-2 * Real.log (Real.cos ((u' - v) / 2))) :=
  overlap_cost_noncrossing hu hv ha hb

#print axioms convex_difference_noncrossing
#print axioms overlap_cost_convex
#print axioms overlap_cost_noncrossing
