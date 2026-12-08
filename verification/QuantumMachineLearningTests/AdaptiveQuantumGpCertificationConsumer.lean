module

import QuantumMachineLearning.AdaptiveQuantumGpCertification.TwoPointCertificate

/-!
# Strict consumer of the two-point regularized posterior certificate

Instantiates the exported certificate on one concrete input: moving the
symmetric off-diagonal from `0` to `1 / 2` leaves the posterior mean unchanged
and changes the latent variance by exactly `1 / 5`.
-/

set_option autoImplicit false

section
open QuantumMachineLearning.AdaptiveQuantumGpCertification

example :
    mu (1 / 2) 1 1 (-1) 1 1 - mu 0 1 1 (-1) 1 1 = 0 ∧
      posteriorVariance (1 / 2) 1 1 1 - posteriorVariance 0 1 1 1 = 1 / 5 :=
  ⟨sym_mean_shift_zero, sym_variance_shift⟩
end
