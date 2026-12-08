module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.PhysicalLayout
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredLaw

set_option autoImplicit false
set_option warningAsError true

/-!
# Local channel budgets for the measured population risk

Substituting a normalized positive input density into the full register
gives the actual Born coefficients. The mass certificate is independent
of register width at bounded total local diamond distance and bounded
numbers of data layers, readout wires and wires acted on per channel.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Classical

variable {W : Type} [Fintype W] [DecidableEq W] {m k : ℕ}

/-- The complex Born functional, including the non-Hermitian Fourier
coefficients that are summed before taking the final real score. -/
@[expose] public noncomputable def stateTrace (ρ : WireMatrix W) : WireMatrix W →ₗ[ℂ] ℂ where
  toFun o := (ρ*o).trace
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp

/-- Positivity and unit trace give a contractive functional on all operators. -/
public theorem stateTrace_bound (ρ : WireMatrix W) (pos : ρ.PosSemidef) (hρ : ρ.trace=1)
    (o : WireMatrix W) : ‖stateTrace ρ o‖ ≤ ‖o‖ := by
  have he : (ρ.traceNorm : ℂ) = 1 := pos.traceNorm_eq_trace.trans hρ
  have hn : ρ.traceNorm = 1 := by exact_mod_cast he
  change ‖(ρ*o).trace‖ ≤ ‖o‖
  exact (Matrix.abs_trace_le_traceNorm _).trans ((Matrix.traceNorm_mul_le_traceNorm_opNorm ρ o).trans
    (by rw [hn,one_mul]))

/-- Total local diamond perturbation budget. -/
@[expose] public noncomputable def comparisonBudget : List (PhysicalStep W m k) → ℝ
  | [] => 0
  | .upload _ _ _ _ :: s => comparisonBudget s
  | .gate g :: s => g.delta + comparisonBudget s

/-- The finite chronological product also has a uniform exponential bound
for arbitrary budgets, including the strongly perturbed regime. -/
public theorem physicalSurcharge_exp {C : ℝ} (hC : 1≤C) (s : List (PhysicalStep W m k))
    (L : ℕ) (hL : layerCount s ≤ L) :
    physicalSurcharge C s ≤ Real.exp (((C^L)^(k-1))*comparisonBudget s) := by
  induction s with
  | nil => simp [physicalSurcharge,comparisonBudget]
  | cons g s ih =>
    cases g with
    | upload => exact ih (Nat.le_trans (Nat.le_succ _) hL)
    | gate g =>
      have hp : (C^layerCount s)^(k-1) ≤ (C^L)^(k-1) :=
        pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hC) _) (pow_le_pow_right₀ hC hL) _
      have h1 : 1+g.delta*(C^layerCount s)^(k-1) ≤ Real.exp (((C^L)^(k-1))*g.delta) := by
        linarith [mul_le_mul_of_nonneg_left hp g.nonneg,Real.add_one_le_exp (((C^L)^(k-1))*g.delta)]
      simp only [physicalSurcharge,comparisonBudget,mul_add,Real.exp_add]
      exact mul_le_mul h1 (ih hL) (surcharge_nonneg (zero_le_one.trans hC) s) (Real.exp_nonneg _)

/-- From physical register data to the measured coefficients of the exact
circuit, including the true local diamond costs and the input density. -/
public theorem local_born_mass (s : List (PhysicalStep W m k)) (t : ℝ) (ht : 0≤t)
    (ρ o : WireMatrix W) (pos : ρ.PosSemidef) (hρ : ρ.trace=1) (S : Finset W)
    (ho : o ∈ onSupport S) (hone : ‖o‖ ≤ 1) (L : ℕ) (hl : layerCount s ≤ L)
    (B : ℝ) (hb : comparisonBudget s ≤ B) :
    let C := 1+2*Real.exp t
    occurrenceMass t (measuredAtoms (stateTrace ρ) (physicalLayout s) o) ≤
      (C^L)^S.card * Real.exp (((C^L)^(k-1))*B) := by
  intro C
  have hC : 1≤C := by dsimp [C]; linarith [Real.exp_pos t]
  have h0 := zero_le_one.trans hC
  have measure (q : OpAtoms (WireMatrix W) m) :
      occurrenceMass t (q.map fun a => (stateTrace ρ a.1,a.2)) ≤ opMass t q := by
    induction q with
    | nil => simp [occurrenceMass,opMass]
    | cons a q ih =>
      simpa [occurrenceMass,opMass,opWeight] using add_le_add
        (mul_le_mul_of_nonneg_right (stateTrace_bound ρ pos hρ a.1) (Real.exp_pos (t*occurrenceDegree a.2)).le) ih
  have act := physicalLayout_mass s t ht S o ho (0 : Fin m → ℤ)
  have hm := measure (expandCircuit (physicalLayout s) [(o,0)])
  rw [opMass_circuit] at hm
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hm
  refine hm.trans (act.trans ?_)
  simp only [opWeight,occurrenceDegree,Pi.zero_apply,Int.cast_zero,abs_zero,Finset.sum_const_zero,
    mul_zero,Real.exp_zero,mul_one]
  have hg : (C^layerCount s)^S.card ≤ (C^L)^S.card :=
    pow_le_pow_left₀ (pow_nonneg h0 _) (pow_le_pow_right₀ hC hl) _
  have hs := (physicalSurcharge_exp hC s L hl).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hb (pow_nonneg (pow_nonneg h0 _) _)))
  exact mul_le_mul ((mul_le_mul hone hg (pow_nonneg (pow_nonneg h0 _) _) zero_le_one).trans_eq
    (one_mul _)) hs (surcharge_nonneg h0 s) (pow_nonneg (pow_nonneg h0 _) _)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
