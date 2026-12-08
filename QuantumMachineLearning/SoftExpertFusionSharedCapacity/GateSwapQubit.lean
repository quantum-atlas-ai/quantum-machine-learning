module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.GateSwapProfile
public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.PhysicalSignReadout

/-!
# Physical shared experts for the equal-law swap

The two experts apply the same addressed identity-or-Pauli-X gate to a
target initialized in the first basis state. One expert then applies a
fixed Pauli X at rare addresses. Both perform the same Born Z readout.

-/

open scoped Matrix BigOperators Classical
open QuantumMachineLearning.HybridExpertFusionSampleComplexity
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- Full local gate matrix for the second expert, with the same shared bit as the first. -/
@[expose] public def secondGate {d : ℕ} (s : Option (Fin d) → Bool) (x : Option (Fin d)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  match x with
  | none => signGate (s none)
  | some j => signGate false * signGate (s (some j))

/-- The extra gate and its composition use actual one-qubit unitaries. -/
public theorem secondGate_unitary {d : ℕ} (s : Option (Fin d) → Bool) (x : Option (Fin d)) :
    secondGate s x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  cases x with
  | none => exact signGate_unitary _
  | some j => exact (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem (signGate_unitary _) (signGate_unitary _)

/-- The second expert measures the difference of its actual Born probabilities. -/
@[expose] public noncomputable def secondZ {d : ℕ} (s : Option (Fin d) → Bool) (x : Option (Fin d)) : ℝ :=
  let ψ := secondGate s x *ᵥ ![1,0]
  Complex.normSq (ψ 0) - Complex.normSq (ψ 1)

/-- The fixed X flips the sign at exactly the disagreement addresses. -/
public theorem secondZ_eq {d : ℕ} (s : Option (Fin d) → Bool) (x : Option (Fin d)) :
    secondZ s x = addressedSecond s x := by
  cases x with
  | none => exact signGateZ_eq_signValue _
  | some j =>
    cases h : s (some j) <;>
      norm_num [secondZ,secondGate,signGate,addressedSecond,signValue,h,Matrix.mul_apply,
        Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply]

/-- The recordwise optimizer uses actual Born outcomes in both branches of the soft gate. -/
public theorem quantum_swap_gap {d n : ℕ} (hn : 0 < n) (u v : ℝ) (ha : 0 ≤ 2*u-1)
    (s : Fin n → Option (Fin d) × Bool) :
    sSup (Set.range fun θ : Option (Fin d) → Bool =>
      1/2 - FinDist.avg (fun z : Option (Fin d) × Bool =>
        signLoss (fused (swappedGate u v) (fun t x => signGateZ (t x)) secondZ θ z.1) z.2) s) =
      (|cellCount s none| + (2*u-1)*∑ j : Fin d, |cellCount s (some j)|)/(2*n) := by
  have e₁ : (fun (t : Option (Fin d) → Bool) x => signGateZ (t x)) = addressedFirst := by
    funext t x
    exact signGateZ_eq_signValue _
  have e₂ : (secondZ (d:=d)) = addressedSecond := by funext t x; exact secondZ_eq t x
  rw [e₁,e₂]
  exact swapped_empirical_gap hn u v ha s

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
