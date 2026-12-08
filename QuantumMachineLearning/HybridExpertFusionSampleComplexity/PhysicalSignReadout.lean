module

public import QuantumMachineLearning.HybridExpertFusionSampleComplexity.OverlapQuadratic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One-qubit realization of the shared finite expert lower bound

A classical address selects one local gate on a target qubit. Address
selection reuses exactly the corresponding Boolean parameter, including
when multiple routed regions use that parameter. The sign is the expectation
of a computational measurement with values +1 and -1.

-/

open scoped BigOperators Matrix Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity

open IndependentCount

/-- Each shared parameter selects the identity or a Pauli-X gate on a single wire. -/
@[expose] public def signGate (b : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b then 1 else !![0, 1; 1, 0]

/-- The parameter always selects a unitary local gate. -/
public theorem signGate_unitary (b : Bool) : signGate b ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  cases b
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [signGate, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply]
  · simp [signGate]

/-- The Pauli-Z expectation after applying the gate to the first basis state. -/
@[expose] public noncomputable def signGateZ (b : Bool) : ℝ :=
  let ψ := (signGate b) *ᵥ ![1, 0]
  Complex.normSq (ψ 0) - Complex.normSq (ψ 1)

/-- Direct evaluation of the physical Born probabilities gives exactly the table sign. -/
public theorem signGateZ_eq_signValue (b : Bool) : signGateZ b = signValue b := by
  cases b <;> norm_num [signGateZ, signGate, signValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply]

/-- The addressed quantum expert predicts with one shared gate and a classical orientation. -/
@[expose] public noncomputable def quantumSignPredict {X A : Type} (address : X → A) (orient : X → Bool)
    (parameter : A → Bool) (x : X) : ℝ :=
  signValue (orient x) * signGateZ (parameter (address x))

/-- Different regions using one address use the same gate and the same sign parameter. -/
public theorem quantumSignPredict_eq_predict {X A : Type} (address : X → A) (orient : X → Bool)
    (parameter : A → Bool) (x : X) :
    quantumSignPredict address orient parameter x = predict address orient parameter x := by
  rw [quantumSignPredict, predict, signGateZ_eq_signValue]

/-- Every physical member of the class has population loss one half under the sampled fair labels. -/
public theorem quantumSign_population_risk {X A : Type} [Fintype X] (p : FinDist X)
    (address : X → A) (orient : X → Bool) (h : A → Bool) :
    (fairLabelLaw p).expect (fun z => signLoss (quantumSignPredict address orient h z.1) z.2) =
      1 / 2 := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ x, p.prob x * ((signLoss (quantumSignPredict address orient h x) false +
        signLoss (quantumSignPredict address orient h x) true) / 2) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Fintype.sum_bool, fairLabelLaw]
      ring
    _ = _ := by simp_rw [fairLabel_loss, ← Finset.sum_mul, p.sum_one, one_mul]

/-- The actual one-qubit expert realizes the optimized lower-bound profile
on the same sample and for one sampling law at every sample size. -/
public theorem exists_overlap_qubit_sharp_law {J G : Type} [Fintype J] [Fintype G]
    (p : FinDist J) (incident : J → G → Prop)
    (d : G → ℕ) (hd : ∀ g, 0 < d g) (hne : ∀ j, ∃ g, incident j g) :
    ∃ w : IndependentCount.SupportedAllocation p incident,
      (∀ j, IndependentCount.addressMass (IndependentCount.allocatedInputLaw w d hd) Prod.fst j =
        p.prob j) ∧
      ∀ (n : ℕ), 0 < n → ∀ v : IndependentCount.SupportedAllocation p incident,
        (1 : ℝ) / 20 ≤ (IndependentCount.fairLabelLaw
          (IndependentCount.allocatedInputLaw w d hd)).probEvent
          (fun s : Fin n → (J × (Σ g, Fin (d g))) × Bool =>
            ∃ h : (Σ g, Fin (d g)) → Bool,
              IndependentCount.overlapAllocationValue (fun g => (d g : ℝ) / n) v / 8 ≤
                (IndependentCount.fairLabelLaw (IndependentCount.allocatedInputLaw w d hd)).expect
                  (fun z => signLoss (quantumSignPredict Prod.snd (fun _ => true) h z.1) z.2) -
                (∑ i, signLoss
                  (quantumSignPredict Prod.snd (fun _ => true) h (s i).1) (s i).2) / (n : ℝ)) := by
  obtain ⟨w, hmargin, hlower⟩ := exists_overlapQuadratic_sharp_law (p := p) d hd hne
  refine ⟨w, hmargin, fun n hn v => (hlower n hn v).trans ?_⟩
  let q := fairLabelLaw (allocatedInputLaw w d hd)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro s hs
    have hs' := (Finset.mem_filter.mp hs).2
    obtain ⟨h, hh⟩ := (sampleGap_attained hn Prod.snd (fun _ => true) s).1
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, h, hs'.trans ?_⟩
    rw [quantumSign_population_risk]
    simp_rw [quantumSignPredict_eq_predict]
    exact hh.ge
  · intro s _ _
    exact Finset.prod_nonneg fun i _ => q.nonneg (s i)

end QuantumMachineLearning.HybridExpertFusionSampleComplexity
