module

import QuantumMachineLearning.QuantumBoltzmannTraining.StationaryRisk
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

open QbmStationaryRisk

example : (0 : Rat) < 1 / 324 ∧ (0 : Rat) < 1 / 144 :=
  curvatureCertificate.2.2.2

example : fitProbability = 19 / 36 := fitProbabilityExact.1

run_cmd
  for decl in [``firstMoments, ``noncommutation, ``secondMoments, ``fitProbabilityExact,
      ``curvatureCertificate] do
    for axiomName in (← Lean.collectAxioms decl) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}."
