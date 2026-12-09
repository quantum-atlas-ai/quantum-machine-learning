module

public import QuantumMachineLearning.Papers.InformationBounds21.BellWordReadout
public import Qatlib.Papers.HHLManyBody22.HomOverlap.BellCircuit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Physical circuit implementation of pairwise Bell readout

This module connects the computational Bell circuit to the abstract Bell
outcome used by the Pauli readout. The output bits preserve the existing
convention: the second bit is the computational-basis parity, and the first
bit records the relative sign.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.InformationBounds21

open Qatlib.Papers.HHLManyBody22.HomOverlap (homBell homBell_entry homHadamard)
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The complex amplitude produced by CNOT followed by Hadamard on the first
wire, at the computational outcome `z` and input label `i`. -/
def bellCircuitEntry (z : Bool × Bool) (i : Fin 2 × Fin 2) : ℂ :=
  (homBell z ((decide (i.1 = 1), decide (i.2 = 1)) : Bool × Bool) : ℂ)

/-- The rank-one effect associated with the exact computational outcome `z`. -/
def bellCircuitEffect (z : Bool × Bool) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => star (bellCircuitEntry z i) * bellCircuitEntry z j

/-- Each physical circuit amplitude is the unnormalized Bell amplitude divided
by the Hadamard normalization. -/
theorem bellCircuitEntry_eq_bellAmplitude_div_sqrt_two
    (z : Bool × Bool) (i : Fin 2 × Fin 2) :
    bellCircuitEntry z i = bellAmplitude z i / Real.sqrt 2 := by
  rcases z with ⟨sz, pz⟩
  rcases i with ⟨i₁, i₂⟩
  cases sz <;> cases pz <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [bellCircuitEntry, bellAmplitude, homBell_entry, homHadamard,
      Complex.ofReal_div]

/-- The exact computational outcome after the physical circuit has the existing
Bell sign and parity labels. -/
theorem bellCircuitEffect_eq_bellEffect (z : Bool × Bool) :
    bellCircuitEffect z = bellEffect z := by
  ext i j
  have hstar : star ((Real.sqrt 2 : ℝ) : ℂ) = (Real.sqrt 2 : ℝ) := by
    simp
  have hden : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  change star (bellCircuitEntry z i) * bellCircuitEntry z j = bellAmplitude z i * bellAmplitude z j / 2
  rw [bellCircuitEntry_eq_bellAmplitude_div_sqrt_two, bellCircuitEntry_eq_bellAmplitude_div_sqrt_two,
    star_div₀, star_bellAmplitude, hstar, div_mul_div_comm, hden]

/-- The transition amplitude of the product of the disjoint pair circuits, in
the original order of the two input copies. -/
def bellWordCircuitEntry {n : ℕ} (z : Fin n → Bool × Bool)
    (i : BellRegister n × BellRegister n) : ℂ :=
  ∏ k, bellCircuitEntry (z k) (i.1 k, i.2 k)

/-- The tensor-product circuit effect preserves the two-copy wire order used by
`bellWordEffect`. -/
def bellWordCircuitEffect {n : ℕ} (z : Fin n → Bool × Bool) :
    Matrix (BellRegister n × BellRegister n) (BellRegister n × BellRegister n) ℂ :=
  fun i j => star (bellWordCircuitEntry z i) * bellWordCircuitEntry z j

/-- The paired physical circuit yields exactly the existing word effect. -/
theorem bellWordCircuitEffect_eq_bellWordEffect {n : ℕ}
    (z : Fin n → Bool × Bool) :
    bellWordCircuitEffect z = bellWordEffect z := by
  ext i j
  simp only [bellWordCircuitEffect, bellWordCircuitEntry, bellWordEffect, star_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact congrArg (fun M => M (i.1 k, i.2 k) (j.1 k, j.2 k))
    (bellCircuitEffect_eq_bellEffect (z k))

end
end
end QuantumMachineLearning.Papers.InformationBounds21
