# QuantumMachineLearning

[![CI](https://github.com/quantum-atlas-ai/quantum-machine-learning/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/quantum-atlas-ai/quantum-machine-learning/actions/workflows/ci.yml?query=branch%3Amain)
[![Lean](https://img.shields.io/badge/lean-v4.35.0-17665b)](./lean-toolchain)
[![Qatlib](https://img.shields.io/badge/qatlib-70cd56c9-17665b)](https://github.com/quantum-atlas-ai/qatlib/commit/70cd56c9acc34b252bae8bc44fa8ed7329d655c2)
[![License](https://img.shields.io/badge/license-Apache%202.0-blue.svg)](./LICENSE)

[中文](README.md)

Lean 4 formalizations for the quantum machine learning research line: generalization bounds and lower bounds for hybrid quantum–classical encoders and non-commuting data-reuploading encoders, expert routing and risk calibration under finite measurements, sample complexity and shared capacity of expert fusion, the cores of training guarantees for quantum Boltzmann machines, and individual certificates on trainability, reservoir computing and quantum kernels. This repository holds the Lean code and a short [formalization note](docs/formalization.md) (in Chinese); research records, proof drafts and manuscripts are kept elsewhere.

## Contents

| Topic | Module prefix | Formalized results |
| --- | --- | --- |
| Finite-measurement stopping rules for a binary measured router | `QuantumMachineLearning.FiniteShotQuantumExpertRouting` | Dyadic stopping rules and stopped transcripts, risk and budget exponents on finite populations, two-budget calibration, exponential lower bounds from rare-input routing worlds |
| Risk calibration from finite calibration resources | `QuantumMachineLearning.FiniteShotRoutingRiskCalibration` | Sequential audits on one record, confidence amplification of calibration blocks, charging of integer reference schedules, menu selection on general measurable input laws, and the critical lower bound in a fixed tail class |
| Sample complexity of shared-expert fusion with paired routers | `QuantumMachineLearning.HybridExpertFusionSampleComplexity` | Signed-count moments and saturation lower bounds, dual certificates for overlap allocations, generalization bounds for fixed and sample-selected routers, a risk-gap lower bound realized on one qubit |
| Generalization of hybrid quantum–classical encoders | `QuantumMachineLearning.HybridNeuralEncoderGeneralization` | A joint product cover theorem, a counterexample with zero training risk and a population-risk lower bound, simultaneous selection of predeclared certificates, upper and lower bounds for the score class |
| Generalization of non-commuting data-reuploading encoders | `QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization` | Signed symmetrization and confidence upper tails on finite populations, capacity and gradients of the two coherent ZZ gate orders, two-sided capacity of the reset-bank class, a population risk theorem for general local CPTP circuits |
| Shared capacity of soft expert fusion | `QuantumMachineLearning.SoftExpertFusionSharedCapacity` | Walsh moment identities, two-sided comparison of empirical Rademacher complexity with the fused column norm, generalization upper and lower tails on general measurable inputs, separation and sample saving from exchanged soft gates |
| Training guarantees for quantum Boltzmann machines | `QuantumMachineLearning.QuantumBoltzmannTraining` | Exponential-family calibration and coordinate descent, the iteration of biased SGD, verification certificates, the potential Lyapunov argument, operator facts of the Pauli–Gibbs model, Hessian bounds and counterexamples |
| Two-point regularized posterior certificate | `QuantumMachineLearning.AdaptiveQuantumGpCertification` | Exact rational identities for one fidelity pair under `A = K + s I` |
| Integer parameters for dense SQ regression | `QuantumMachineLearning.DenseSqRegression` | On the Hadamard family two cited monomials differ by one `κ_F²` factor |
| Label recovery in a hypergraph stochastic block model | `QuantumMachineLearning.HypergraphSbmLabelRecovery` | An exact one-edge likelihood certificate for the `n = 4`, `q = 3` instance |
| Memory capacity of quantum reservoir computing | `QuantumMachineLearning.QuantumReservoirMemoryLearning` | An exact rational separation of memory-task and product-task losses on a fixed input word |
| Loss concentration | `QuantumMachineLearning.TrainabilityConcentration` | A centered constant-8 tail bound on a finite atomic space |
| Trainability of path-IQP circuits | `QuantumMachineLearning.PathIQPTraining` | A local moment identity and exact recovery of the edge cosine coordinates |

The [formalization note](docs/formalization.md) describes what each module verifies and where it stops.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from the repository root:

```sh
lake exe get_cache
lake build
```

`lake exe get_cache` is the script shipped with [Qatlib](https://github.com/quantum-atlas-ai/qatlib); it fetches the prebuilt outputs of Mathlib, Physlib and Qatlib for the revisions locked in `lake-manifest.json`.

`lake build` compiles the library `QuantumMachineLearning` and the strict consumers under `verification/`. Both targets compile with `warningAsError = true`. `AxiomAudit` checks at compile time that every theorem in the library depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Dependencies

The public library [Qatlib](https://github.com/quantum-atlas-ai/qatlib), with the commit locked in `lake-manifest.json`. Qatlib brings Mathlib and Physlib `v4.35.0`; two modules additionally import `QuantumInfo` from Physlib. The toolchain is Lean `v4.35.0`.

## License and provenance

[Apache-2.0](./LICENSE). See [NOTICE](./NOTICE) for the origin of the sources.
