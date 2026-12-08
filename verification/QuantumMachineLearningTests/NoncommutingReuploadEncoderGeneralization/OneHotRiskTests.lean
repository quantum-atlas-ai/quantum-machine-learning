module

import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OneHotRisk

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

/-- Every training sequence selects admissible rows, interpolates the record,
and leaves the uniform-population loss large in the same physical score. -/
example (k N : ℕ) (sample : Fin N → Fin (2*k+2)) :
    (∀ i, fittedAngle sample i ∈ Set.Icc 0 (Real.pi / 2)) ∧
    (∑ j, max 0 (strongScore (fittedAngle sample) (sample j))) / (N : ℝ) = 0 ∧
    1 - (N : ℝ) / (2*k+2 : ℕ) ≤
      (∑ i, max 0 (strongScore (fittedAngle sample) i)) / (2*k+2 : ℕ) :=
  ⟨fittedAngle_mem sample, fitted_risks k N sample⟩

#print axioms strongScore_eq
#print axioms fitted_risks

end QuantumMachineLearningTests.NoncommutingReuploadEncoderGeneralization
