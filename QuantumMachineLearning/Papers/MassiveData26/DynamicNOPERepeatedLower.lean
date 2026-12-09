module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEOneBlockLower
public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEConditionalBlocks
public import QuantumMachineLearning.Papers.MassiveData26.StreamingBlockHybrid

/-!

# Repeated dynamic NOPE blocks and the finite E.27 lower bound

Apply the hybrid theorem to the observable laws conditioned on the two
possible XOR labels. The one-block estimate proved through E.28 supplies
the hardness premise on exactly those laws.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N b A L M S : ℕ} (task : NOPE N N b)

/-- The source repeated-block input: choose one hidden XOR label and draw each
block independently conditional on that same label. -/
def dynamicRepeatedBlockLaw (p : Bool → FinDist task.Oracle)
    (A L M : ℕ) [Nonempty (Fin L)] (hA : 0 < A) : FinDist (Bool × (Fin M → task.DynamicSample L)) :=
  StreamingBranchingProgram.iidBlockPrefixLaw (task.dynamicConditionalBlockLaw p A L) M
    (Nat.mul_pos hA task.Npos)

/-- The one-block proof is the required single-block hardness statement for
the two conditioned block laws. -/
theorem dynamicBlockHardness_of_oneBlockSuccess_le (p : Bool → FinDist task.Oracle)
    (hp : ∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ)
    (hL : 0 < L) {Q : ℕ} (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hQ : 2 * (34600 / η + 1) ≤ (Q : ℝ))
    (hhard : task.DistributionalQueryLowerBound (balancedOraclePrior p) Q (1 / 3))
    (hsmall : (↑(A * N) : ℝ) * ((A * L) * S : ℕ) < min 2 (1 / (2 * (34600 / η + 1))) * Q * N * b)
    (hacc : (2 : ℝ) ^ (-η * b / 8) ≤ 1 / 6) :
    letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    StreamingBranchingProgram.BlockHardness
      (task.dynamicConditionalBlockLaw p A L) S ((2 / 3 : ℝ) ^ L / 2) := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  intro learner
  let deterministic : RandomizedStreamingProgram (task.DynamicSample L) (A * N) S Unit :=
    ⟨uniformLaw Unit, fun _ => learner⟩
  have h := task.oneBlockSuccess_le p hp hL η hη hη₂ hN hg hwidth hQ hhard hsmall hacc deterministic
  have hscore : deterministic.success (task.dynamicRandomBlockLaw p A L) =
      StreamingBranchingProgram.balancedBlockAccuracy (task.dynamicConditionalBlockLaw p A L) learner := by
    simp only [RandomizedStreamingProgram.success, deterministic]
    have hpayoff : (fun z : Bool × (Fin (A * N) → task.DynamicSample L) =>
        (uniformLaw Unit).expect (fun _ =>
          if learner.predict z.2 = z.1 then (1 : ℝ) else 0)) =
        (fun z => if learner.predict z.2 = z.1 then 1 else 0) := by
      funext z
      exact FinDist.expect_const _ _
    rw [hpayoff, task.dynamicRandomBlockLaw_expect_classes p]
    rfl
  rw [hscore] at h
  exact h

/-- The explicit finite sample lower bound of E.27, Eq. (542), under the
one-block threshold from E.28. For five or more copies this implies the
simpler exponential lower bound in the same display. -/
theorem repeatedBlockSampleLower {Seed : Type} [Fintype Seed] (p : Bool → FinDist task.Oracle)
    (hp : ∀ γ o, (p γ).prob o ≠ 0 → task.property o.val = γ)
    (hA : 0 < A) (hL : 0 < L) {Q : ℕ} (η : ℝ) (hη : 0 < η) (hη₂ : η ≤ 2)
    (hN : 2 ^ (⌈4 * sourceSimulationScale η⌉₊ + 1) ≤ N)
    (hg : RectangleDiscrepancyAtMost task.encoding ((2 : ℝ) ^ (-η * b)))
    (hwidth : sourceSimulationScale η * Real.logb 2 (N : ℝ) ≤ b)
    (hQ : 2 * (34600 / η + 1) ≤ (Q : ℝ))
    (hhard : task.DistributionalQueryLowerBound (balancedOraclePrior p) Q (1 / 3))
    (hsmall : (↑(A * N) : ℝ) * ((A * L) * S : ℕ) < min 2 (1 / (2 * (34600 / η + 1))) * Q * N * b)
    (hacc : (2 : ℝ) ^ (-η * b / 8) ≤ 1 / 6)
    (learner : RandomizedStreamingProgram (task.DynamicSample L) M S Seed) :
    letI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    2 / 3 ≤ learner.success (task.dynamicRepeatedBlockLaw p A L M hA) →
    (1 / (3 * (2 / 3 : ℝ) ^ L) - 1) * (↑(A * N) : ℝ) ≤ (M : ℝ) ∧
      (5 ≤ L → (↑(A * N) : ℝ) / (6 * (2 / 3 : ℝ) ^ L) ≤ (M : ℝ)) := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  intro hgood
  have hcopy := task.dynamicBlockHardness_of_oneBlockSuccess_le p hp hL η hη hη₂ hN hg hwidth hQ hhard hsmall hacc
  let a : ℝ := (2 / 3) ^ L
  have ha : 0 < a := by positivity
  have hsource := StreamingBranchingProgram.lemmaE36 (task.dynamicConditionalBlockLaw p A L)
    (Nat.mul_pos hA task.Npos) (a / 2) (by positivity) hcopy learner hgood
  have hmul : 6 * (a / 2) = 3 * a := by ring
  rw [hmul] at hsource
  refine ⟨hsource, ?_⟩
  intro hlarge
  have hsmallPow : a ≤ 1 / 6 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hlarge).trans
      (by norm_num : (2 / 3 : ℝ) ^ 5 ≤ 1 / 6)
  have hunit : 1 ≤ 1 / (6 * a) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hsmallPow])
  have hhalf : 1 / (3 * a) = 1 / (6 * a) + 1 / (6 * a) := by
    field_simp [ha.ne']
    ring
  have hconst : 1 / (6 * a) ≤ 1 / (3 * a) - 1 := by linarith only [hunit, hhalf]
  calc
    _ = (1 / (6 * a)) * (↑(A * N) : ℝ) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hconst (by positivity)).trans hsource

end NOPE

/-- The choice `L ≥ (log₂ N)^2` turns the geometric single-block factor
into an explicit inverse power of `N` with a logarithmically growing exponent. -/
theorem dynamicBlockFactor_le_inverseLogPower {N L : ℕ} (hN : 0 < N)
    (hL : (Real.logb 2 (N : ℝ)) ^ 2 ≤ L) :
    (2 / 3 : ℝ) ^ L ≤ (N : ℝ) ^ (-(Real.logb 2 (3 / 2) * Real.logb 2 (N : ℝ))) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hbase : 0 < (2 / 3 : ℝ) := by norm_num
  calc
    _ = (2 / 3 : ℝ) ^ (L : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 / 3 : ℝ) ^ (Real.logb 2 (N : ℝ) ^ 2) :=
      Real.rpow_le_rpow_of_exponent_ge hbase (by norm_num) hL
    _ = _ := by
      rw [Real.rpow_def_of_pos hbase, Real.rpow_def_of_pos hN']
      have hlog : Real.log (2 / 3 : ℝ) = -Real.log (3 / 2 : ℝ) := by
        rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      rw [hlog]
      congr 1
      simp only [Real.logb]
      ring

/-- The explicit E.26 advantage with the source logarithmic-square choice of
copy count. -/
theorem dynamicOneBlockLogSquare_le {N L : ℕ} (hN : 0 < N)
    (hL : (Real.logb 2 (N : ℝ)) ^ 2 ≤ L) {success : ℝ}
    (h : success ≤ 1 / 2 + (2 / 3 : ℝ) ^ L / 2) :
    success ≤ 1 / 2 + (N : ℝ) ^ (-(Real.logb 2 (3 / 2) * Real.logb 2 (N : ℝ))) / 2 := by
  linarith only [h, dynamicBlockFactor_le_inverseLogPower hN hL]

/-- The E.27 sample bound with the source logarithmic-square choice of copy
count, with the exponent and prefactor explicit. -/
theorem dynamicRepeatedLogSquare_le {N L τ M : ℕ} (hN : 0 < N)
    (hL : (Real.logb 2 (N : ℝ)) ^ 2 ≤ L)
    (h : (τ : ℝ) / (6 * (2 / 3 : ℝ) ^ L) ≤ (M : ℝ)) :
    (τ : ℝ) / 6 * (N : ℝ) ^ (Real.logb 2 (3 / 2) * Real.logb 2 (N : ℝ)) ≤ (M : ℝ) := by
  have hN' : 0 ≤ (N : ℝ) := by positivity
  have hfactor := dynamicBlockFactor_le_inverseLogPower hN hL
  rw [Real.rpow_neg hN'] at hfactor
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < (2 / 3 : ℝ) ^ L) hfactor
  simp only [one_div, inv_inv] at hinv
  calc
    _ ≤ (τ : ℝ) / 6 * ((2 / 3 : ℝ) ^ L)⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (τ : ℝ) / (6 * (2 / 3 : ℝ) ^ L) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ _ := h

end
end
end QuantumMachineLearning.Papers.MassiveData26
