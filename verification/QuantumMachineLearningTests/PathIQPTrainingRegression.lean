import QuantumMachineLearning.PathIQPTraining

/-!
# Path-IQP local moment regression

Consumes the exact edge-ratio inverse on a four-site path with abstract
positive cosine coordinates. This exercises the dependent edge and site types
while leaving positivity as an explicit hypothesis. It does not check the
still-unformalized Hilbert-space Born bridge or a training algorithm.
-/

open Qatlib.PathIQPTraining

/-- The central edge recovery formula is consumed on the four-site type. -/
theorem pathIQPRegression_central_edge
    (q : Fin 4 → ℝ) (rho : Fin 3 → ℝ)
    (hq : ∀ i, 0 < q i) (hrho : ∀ e, 0 < rho e) :
    pathRecoveredEdge q rho 1 = rho 1 :=
  pathRecoveredEdge_eq q rho 1 hq hrho
