import QuantumMachineLearning.QuantumParameterGeneration.Construction
import QuantumMachineLearning.QuantumParameterGeneration.ShotComplexity
import QuantumMachineLearning.QuantumParameterGeneration.Born
import QuantumMachineLearning.QuantumParameterGeneration.Estimation
import QuantumMachineLearning.QuantumParameterGeneration.Sampling
import QuantumMachineLearning.QuantumParameterGeneration.Moments
import QuantumMachineLearning.QuantumParameterGeneration.Packing
import QuantumMachineLearning.QuantumParameterGeneration.EnumCover
import QuantumMachineLearning.QuantumParameterGeneration.WindowWitness
import QuantumMachineLearning.QuantumParameterGeneration.DeltaABoundary
import QuantumMachineLearning.QuantumParameterGeneration.LoadingLipschitz
import QuantumMachineLearning.QuantumParameterGeneration.TrigCollapsePatterns
import QuantumMachineLearning.QuantumParameterGeneration.IdentitySkeleton
import QuantumMachineLearning.QuantumParameterGeneration.SparseCover
import QuantumMachineLearning.QuantumParameterGeneration.AnsatzLipschitz
import QuantumMachineLearning.QuantumParameterGeneration.ExplicitLaw
import QuantumMachineLearning.QuantumParameterGeneration.PipelineCost
import QuantumMachineLearning.QuantumParameterGeneration.ClassicalSim
import QuantumMachineLearning.QuantumParameterGeneration.Anticoncentration
import QuantumMachineLearning.QuantumParameterGeneration.Dequantization
import Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteLaws.BinaryBayesTable
/-! Full-type consumers for the finite submodels, plus model-separation and
finite-record boundary cases. No probability-estimation or cost theorem is
inferred from a declaration's historical name. -/

set_option autoImplicit false

open Qatlib.QuantumParameterGeneration
open scoped Matrix

section Counting

variable {Φ O W : Type*} [Fintype Φ] [Fintype O]
  [DecidableEq O] [DecidableEq W]

example (sample : Φ → O) (g : O → W) :
    (Finset.univ.image fun φ => g (sample φ)).card ≤ Fintype.card O :=
  card_output_le_card_outcomes sample g

example (sample : Φ → O) (g : O → W)
    (hs : Function.Surjective sample) (hg : Function.Injective g) :
    (Finset.univ.image fun φ => g (sample φ)).card = Fintype.card O :=
  card_output_eq_card_outcomes sample g hs hg

example (sample : Φ → O) (g : O → W) :
    (Finset.univ.image fun φ => g (sample φ)).card ≤ Fintype.card O ∧
    (∀ n : ℕ, Fintype.card O ≤ n →
      (Finset.univ.image fun φ => g (sample φ)).card ≤ n) ∧
    (∀ k : ℕ, Fintype.card O = 2 ^ k →
      (Finset.univ.image fun φ => g (sample φ)).card ≤ 2 ^ k) ∧
    (Function.Surjective sample → Function.Injective g →
      (Finset.univ.image fun φ => g (sample φ)).card = Fintype.card O) :=
  counting_bound_and_sharpness sample g

example (sample : Φ → O) (g : O → W) (T : Finset W)
    (good : W → W → Prop)
    (hexcl : ∀ w : W, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
      t₁ ≠ t₂ → good w t₁ → ¬ good w t₂)
    (hlt : Fintype.card O < T.card) :
    ∃ t ∈ T, ∀ φ : Φ, ¬ good (g (sample φ)) t :=
  exists_target_not_good sample g T good hexcl hlt

example (sample : Φ → O) (g : O → W) (T : Finset W)
    (hcover : ∀ t ∈ T, ∃ φ, g (sample φ) = t) :
    T.card ≤ Fintype.card O :=
  card_le_of_exact_cover sample g T hcover

end Counting

section Construction

variable {O W : Type*} [Fintype O] [DecidableEq O] [Nonempty W]

example (T : Finset W) (hT : T.Nonempty) (h : T.card ≤ Fintype.card O) :
    ∃ (sample : {x // x ∈ T} → O) (g : O → W),
      ∀ t : {x // x ∈ T}, g (sample t) = (t : W) :=
  exists_exact_cover_of_card_le T hT h

example (M : ℕ) :
    2 ^ M ≤ Fintype.card O ↔
      ∃ (sample : {t // t ∈ (Finset.univ : Finset (Fin M → Bool))} → O)
        (g : O → Fin M → Bool), ∀ t : Fin M → Bool, ∃ φ, g (sample φ) = t :=
  exact_cover_bool_iff M

end Construction

section Readout

variable {Φ O V : Type*} [Fintype Φ] [DecidableEq (O → V)]

example (p : Φ → O → ℝ) (G : O → ℝ → V) :
    (Finset.univ.image (readoutVec p G)).card ≤ Fintype.card Φ :=
  card_readout_le_card_params p G

-- This application uses the same full-vector readout, not one selected slot.
example : Fintype.card (Fin 2) <
    (Finset.univ.image (readoutVec ryProb (fun _ x => x))).card :=
  two_outcomes_three_vectors

example : Function.Injective ryProb := ryProb_injective

end Readout

section Records

variable {O : Type*} [Fintype O] [Nonempty O] [DecidableEq O]

example (T : ℕ) (shots : Fin T → O) (h : T < Fintype.card O) :
    ∃ o : O, ∀ t : Fin T, shots t ≠ o :=
  exists_unobserved T shots h

example (T : ℕ) (shots : Fin T → O) :
    (Finset.univ.image shots).card ≤ T := observed_le_shots T shots

example (T : ℕ) (shots : Fin T → O)
    (hcover : Fintype.card O ≤ (Finset.univ.image shots).card) :
    Fintype.card O ≤ T := pipeline_cost_lower_bound T shots hcover

example (M T : ℕ) (shots : Fin T → Fin M) :
    M - (Finset.univ.image shots).card ≤ (Finset.univ.image shots)ᶜ.card :=
  card_unobserved_ge M T shots

-- Preserve the exact counting type; there is no real-valued error in it.
example (N T : ℕ) (shots : Fin T → Fin (2 ^ N)) :
    2 ^ N - (Finset.univ.image shots).card ≤ (Finset.univ.image shots)ᶜ.card :=
  l1_error_lower_bound_uniform_basis N T shots

example (N T : ℕ) (shots : Fin T → Fin (2 ^ N))
    (hfull : ∀ i : Fin (2 ^ N), ∃ t : Fin T, shots t = i) :
    2 ^ N ≤ T := source_shot_bound_necessity N T shots hfull

end Records

-- Concrete consumers distinguish a missing outcome from an estimation claim.
example : ∃ o : Fin 2, ∀ t : Fin 0, Fin.elim0 t ≠ o :=
  exists_unobserved 0 Fin.elim0 (by decide)

example : (Finset.univ.image (fun _ : Fin 3 => (0 : Fin 2))).card = 1 := by
  decide

example : (Finset.univ.image (fun t : Fin 3 => t)).card = 3 := by
  decide

example : ∃ t : Fin 2 → Bool, ∀ φ : Fin 2,
    (fun _ : Fin 2 => fun _ : Fin 2 => false) φ ≠ t :=
  exists_unmatched_bool 2 (fun φ : Fin 2 => φ)
    (fun _ : Fin 2 => fun _ : Fin 2 => false) (by decide)

example : ∃ (sample : {t // t ∈ (Finset.univ : Finset (Fin 1 → Bool))} → Fin 2)
    (g : Fin 2 → Fin 1 → Bool), ∀ t : Fin 1 → Bool, ∃ φ, g (sample φ) = t :=
  (exact_cover_bool_iff (O := Fin 2) 1).mp (by decide)

section Incompressibility

variable {ι : Type*} [Fintype ι] {M : ℕ}

example (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1)
    (hcover : ∀ b : Fin M → Bool, ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε) :
    2 ^ M ≤ Fintype.card ι :=
  card_le_of_hits_boolCube A hε hcover

example {M : ℕ} (x y z : Fin M → ℝ) :
    l1dist x z ≤ l1dist x y + l1dist y z :=
  l1dist_triangle x y z

example {M : ℕ} {b c : Fin M → Bool} (h : b ≠ c) :
    1 ≤ l1dist (boolCube b) (boolCube c) :=
  l1dist_boolCube_ge_one h

-- One-bit quantum parameters and one-bit mapper parameters cannot 1/4-cover
-- the three-dimensional Boolean cube (bits force `1 + 1 < 3` targets missed).
example : ∃ b : Fin 3 → Bool, ∀ _φ : Fin 1 → Bool, ∀ _β : Fin 1 → Bool,
    1 / 4 < l1dist (fun _ => (0 : ℝ)) (boolCube b) :=
  no_bitstring_cover_boolCube (M := 3) (nφ := 1) (nb := 1) (by norm_num)
    (fun _ _ => (0 : ℝ)) (fun _ _ _ => (0 : ℝ))

end Incompressibility

section Born

example (θ : ℝ) : (ryMat θ)ᴴ * ryMat θ = 1 := ryMat_isUnitary θ

example (t : Fin 3) : bornProb (ryMat (ryAngle t)) = ryProb t :=
  bornProb_ryMat_ryAngle t

-- The non-transport witness runs on an explicit legal circuit.
example : Fintype.card (Fin 2) <
    (Finset.univ.image
      (readoutVec (fun t => bornProb (ryMat (ryAngle t))) (fun _ x => x))).card :=
  three_born_vectors

example (U : Matrix (Fin 4) (Fin 4) ℂ) (hU : Uᴴ * U = 1) :
    ∑ i, bornProb U i = 1 :=
  sum_bornProb_eq_one U hU

variable {Φ B : Type*} [Fintype Φ] [Fintype B] {N M : ℕ}

example [DecidableEq (Fin M → ℝ)] (p : Φ → Fin (2 ^ N) → ℝ)
    (idx : Fin M → Fin (2 ^ N)) (G : B → Fin M → ℝ → ℝ) :
    (Finset.univ.image (jointReadout p idx G)).card ≤
      Fintype.card Φ * Fintype.card B :=
  card_joint_readout_le p idx G

example (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin M → Fin (2 ^ N))
    (G : B → Fin M → ℝ → ℝ) {ε : ℝ} (hε : 2 * ε < 1)
    (hcover : ∀ b : Fin M → Bool, ∃ φ : Φ, ∃ β : B,
      l1dist (jointReadout p idx G (φ, β)) (boolCube b) ≤ ε) :
    2 ^ M ≤ Fintype.card Φ * Fintype.card B :=
  no_joint_readout_cover_boolCube p idx G hε hcover

end Born

section Estimation

example : ((3 - 1 : ℕ) : ℝ) / 3 ≤
    ∑ i, |empFreq (T := 1) (fun _ => (0 : Fin 3)) i - 1 / 3| :=
  l1_error_ge_sub_div (by norm_num) (by norm_num) (fun _ => (0 : Fin 3))

example : ∑ _i : Fin 4, |(0 : ℝ) - 1 / 4| = 1 :=
  l1_error_zero_shots 4 (by norm_num)

example {k : ℕ} (w : Fin k → Fin 5) (hcover : ∀ i : Fin 5, ∃ t : Fin k, w t = i) :
    5 ≤ k :=
  write_cost_lower_bound w hcover

end Estimation

section Moments

example : ∑ f, (countAt 3 6 f 0 : ℝ) = 6 * (3 : ℝ) ^ 5 := by
  rw [sum_countAt 3 6 0]; norm_num

example : ∑ f, (countAt 3 6 f 0 : ℝ) ^ 2
    = 6 * (3 : ℝ) ^ 5 + 6 * ((6 - 1 : ℕ) : ℝ) * (3 : ℝ) ^ 4 := by
  rw [sum_countAt_sq 3 6 0]; norm_num

example (i : Fin 3) :
    expRecord 3 6 (fun f => (countAt 3 6 f i / (6 : ℝ) - 1 / (3 : ℝ)) ^ 2)
      = ((3 - 1 : ℕ) : ℝ) / ((3 : ℝ) ^ 2 * (6 : ℝ)) :=
  exp_sq_dev_eq 3 6 i

example :
    expRecord 3 6 (fun f => ∑ i, |countAt 3 6 f i / (6 : ℝ) - 1 / (3 : ℝ)|)
      ≤ Real.sqrt (((3 - 1 : ℕ) : ℝ) / (6 : ℝ)) :=
  exp_l1_le 3 6

example :
    recordProb 3 6 {f | (1 / 2 : ℝ) < ∑ i, |countAt 3 6 f i / (6 : ℝ) - 1 / (3 : ℝ)|}
      ≤ Real.sqrt (((3 - 1 : ℕ) : ℝ) / (6 : ℝ)) / (1 / 2) :=
  prob_l1_gt_le 3 6 (by norm_num)

section Packing

/-- The separation theorem instantiates: for `L = 1`, `p = 1`, the trivial
`M = 0` case applies (empty corners, constant readout). -/
example : (2 : ℕ) ^ 0 ≤ (2 * Nat.ceil (2 * (1 : ℝ))) ^ 1 := by
  refine packing_separation (M := 0) (p := 1) (L := 1)
    (A := fun _ => Fin.elim0) (le_refl _) ?_ ?_
  · intro φ φ' d hd
    have h0 := hd 0
    have hnn : (0 : ℝ) ≤ |φ 0 - φ' 0| := abs_nonneg _
    simp
    linarith
  · intro b
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro j
      simp
    · simp


end Packing

section PipelineCost

/-- Numeric consumer: for `M = 3`, `ε = 1/2`, `δ = 1/4` the sufficient
budget is `T = 128` shots. -/
example :
    recordProb 3 128 {f | (1 / 2 : ℝ) < ∑ i, |countAt 3 128 f i / (128 : ℝ) - 1 / (3 : ℝ)|}
      ≤ (1 / 4 : ℝ) :=
  risk_budget_sufficient (by norm_num) (by norm_num) (by norm_num)

/-- Numeric consumer: with `k = 3` writes (identity schedule) the contract
reads `2 / (ε²δ²) + 6 ≤ 128 + 3 + 3`. -/
example : ((3 - 1 : ℕ) : ℝ) / ((1 / 2 : ℝ) ^ 2 * (1 / 4 : ℝ) ^ 2) + 2 * (3 : ℝ)
    ≤ (128 : ℝ) + (3 : ℝ) + (3 : ℝ) :=
  pipeline_cost_contract (by norm_num) (fun i => i) (fun i => ⟨i, rfl⟩)


end PipelineCost

section ClassicalSim

/-- `M = 4` outcomes are indexable within `2 ^ drawBits 4` bits. -/
example : (4 : ℕ) ≤ 2 ^ drawBits 4 :=
  le_two_pow_drawBits (by norm_num)

/-- The classical simulator inherits Theorem A's failure bound verbatim
(at the numeric instance `M = 3`, `T = 6`, `ε = 1/2`). -/
example :
    simProb (M := 3) (T := 6)
      {f | (1 / 2 : ℝ) < ∑ i, |countAt 3 6 f i / (6 : ℝ) - 1 / (3 : ℝ)|}
      ≤ Real.sqrt (((3 - 1 : ℕ) : ℝ) / (6 : ℝ)) / (1 / 2) :=
  classical_sim_failure_le (by norm_num)


end ClassicalSim

section Anticoncentration

/-- Falling-factorial moment at the numeric instance `M = 3`, `T = 6`:
`6·5·4·3³ = 9720`. -/
example : ∑ f, ((countAt 3 6 f 0 : ℝ) * ((countAt 3 6 f 0 : ℝ) - 1)
      * ((countAt 3 6 f 0 : ℝ) - 2))
    = (6 : ℝ) * 5 * 4 * (3 : ℝ) ^ 3 := by
  rw [sum_fall3 (M := 3) (T := 6) 0]
  norm_num

/-- Third raw moment at `M = 3`, `T = 6`:
`6·3⁵ + 3·(6·5·3⁴) + 6·5·4·3³ = 18468`. -/
example : ∑ f, (countAt 3 6 f 0 : ℝ) ^ 3
    = (6 : ℝ) * (3 : ℝ) ^ 5 + 3 * ((6 : ℝ) * 5 * (3 : ℝ) ^ 4)
      + (6 : ℝ) * 5 * 4 * (3 : ℝ) ^ 3 := by
  rw [sum_countAt_three]
  norm_num


end Anticoncentration

end Moments

section Sampling

example : Fintype.card (Fin 2 → Fin 3) = 9 := by
  rw [card_recordSpace]
  norm_num

example : Fintype.card {f : Fin 2 → Fin 3 // ∀ t, f t ≠ 0} = 4 :=
  card_unobservedEvent 3 2 0

example :
    recordProb 3 2 {f | ∀ t, f t ≠ 0} = ((2 : ℝ) / 3) ^ 2 :=
  prob_unobservedEvent_eq 3 2 0

example :
    recordProb 3 2 {f | ∃ i, ∀ t, f t ≠ i} ≤ (3 : ℝ) * ((2 : ℝ) / 3) ^ 2 :=
  prob_existsUnobserved_le 3 2

set_option maxHeartbeats 1000000 in
example {δ : ℝ} (hδ : 0 < δ)
    (hT : (2 : ℝ) * Real.log ((2 : ℝ) / δ) ≤ 10) :
    recordProb 2 10 {f | ∃ i, ∀ t, f t ≠ i} ≤ δ :=
  sufficient_shots (M := 2) hδ (T := 10) hT

example :
    recordProb 3 2 {f | ∀ i, ∃ t, f t = i} = 0 :=
  prob_allObserved_eq_zero 3 2 (by norm_num)

example (i : Fin 3) :
    (1 : ℝ) - (2 : ℝ) / 3 ≤ recordProb 3 2 {f | ∀ t, f t ≠ i} :=
  prob_unobserved_ge 3 2 i

example : (1 : ℝ) / 2 ≤ recordProb 2 1 {f | ∃ i, ∀ t, f t ≠ i} :=
  failure_prob_ge 2 1 (by norm_num)

example : Fintype.card {b : Fin 3 → Bool // ∃ _i : PUnit,
    l1dist (fun _ => (0 : ℝ)) (boolCube b) ≤ 1 / 4} ≤ 1 :=
  card_hitCorners_le (A := fun _ => fun _ => 0) (ε := 1 / 4) (by norm_num)

-- Polymorphic pass-through consumer: the statement type is used verbatim;
-- concrete instantiations are covered by `card_hitCorners_le` above.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [Nonempty (Fin M)]
    (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1) :
    cubeProb {b | ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε} ≤
      (Fintype.card ι : ℝ) / 2 ^ M :=
  success_prob_le A hε

end Sampling

section Dequantization

example {Φ B : Type*} {N : ℕ}
    (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin 2 → Fin (2 ^ N)) (G : B → Fin 2 → ℝ → ℝ)
    (φ φ' : Φ) (β : B) (h : ∀ j, p φ j = p φ' j) :
    jointReadout p idx G (φ, β) = jointReadout p idx G (φ', β) :=
  jointReadout_born_determined p idx G φ φ' β h

example {Φ B : Type*} {N : ℕ}
    (p : Φ → Fin (2 ^ N) → ℝ) (idx : Fin 2 → Fin (2 ^ N))
    (G G' : B → Fin 2 → ℝ → ℝ) (φ : Φ) (β : B)
    (h : ∀ i, G β i (p φ (idx i)) = G' β i (p φ (idx i))) :
    jointReadout p idx G (φ, β) = jointReadout p idx G' (φ, β) :=
  jointReadout_mapper_congr p idx G G' φ β h

-- Polymorphic pass-through consumer (instance-sensitive statement is used
-- verbatim; see Sampling section notes).
example {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [Nonempty (Fin M)]
    (A : ι → (Fin M → ℝ)) {ε : ℝ} (hε : 2 * ε < 1)
    (hsucc : (1 : ℝ) / 2 ≤ cubeProb {b | ∃ i : ι, l1dist (A i) (boolCube b) ≤ ε}) :
    2 ^ (M - 1) ≤ Fintype.card ι :=
  configs_lower_of_success A hε hsucc

end Dequantization

-- Independent full-type expectation for G4: all original components must
-- hold together, with the mapper parameter independent of the circuit.
example {Φ B : Type*} [Fintype Φ] [Fintype B]
    {N M : ℕ} [DecidableEq (Fin M → ℝ)]
    (U : Φ → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (hU : ∀ φ, (U φ)ᴴ * U φ = 1)
    (idx : Fin M → Fin (2 ^ N)) (G : B → Fin M → ℝ → ℝ) :
    (∀ φ, ∑ i, bornProb (U φ) i = 1) ∧
    (∀ φ β i, jointReadout (fun φ => bornProb (U φ)) idx G (φ, β) i =
      G β i (bornProb (U φ) (idx i))) ∧
    ((Finset.univ.image (jointReadout (fun φ => bornProb (U φ)) idx G)).card ≤
      Fintype.card Φ * Fintype.card B) ∧
    (∀ θ : ℝ, (ryMat θ)ᴴ * ryMat θ = 1) ∧
    (∀ t : Fin 3, bornProb (ryMat (ryAngle t)) = ryProb t) ∧
    (Fintype.card (Fin 2) < (Finset.univ.image
      (readoutVec (fun t => bornProb (ryMat (ryAngle t))) (fun _ x => x))).card) :=
  faithful_born_readout_bridge U hU idx G

#print axioms faithful_born_readout_bridge
#print axioms card_eq_at_three
#print axioms sum_fall3
#print axioms sum_countAt_three
#print axioms sum_sq_finset_le
#print axioms paley_zygmund_recordProb
#print axioms card_eq_at_four
#print axioms sum_fall4
#print axioms sum_countAt_four
#print axioms exp_fourth_dev_le
#print axioms exp_l1_ge
#print axioms Qatlib.QuantumParameterGeneration.countAt_sum_record
#print axioms Qatlib.QuantumParameterGeneration.l1_le_two
#print axioms Qatlib.QuantumParameterGeneration.l1_failure_lower
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_second_moment
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_threshold
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_zero
#print axioms Qatlib.QuantumParameterGeneration.l1_upper_second_moment
#print axioms Qatlib.QuantumParameterGeneration.risk_budget_second_moment
#print axioms Qatlib.QuantumParameterGeneration.pipeline_cost_contract_second_moment
#print axioms Qatlib.QuantumParameterGeneration.chernoff_exp_markov
#print axioms Qatlib.QuantumParameterGeneration.moment_tail_extract
#print axioms Qatlib.QuantumParameterGeneration.l1_second_moment_lower
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_event_lower
#print axioms Qatlib.QuantumParameterGeneration.lyapunov_abs_lower
#print axioms Qatlib.QuantumParameterGeneration.exp_l1_ge_sharp
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_threshold_sharp
#print axioms Qatlib.QuantumParameterGeneration.l1_tail_zero_sharp
#print axioms Qatlib.QuantumParameterGeneration.cos_decode_bilipschitz
#print axioms Qatlib.QuantumParameterGeneration.cornerOf
#print axioms Qatlib.QuantumParameterGeneration.covering_forces_lipschitz
#print axioms Qatlib.QuantumParameterGeneration.exists_binary_labeling
#print axioms Qatlib.QuantumParameterGeneration.bumpDecoder_exact
#print axioms Qatlib.QuantumParameterGeneration.enum_cover_exact
#print axioms Qatlib.QuantumParameterGeneration.ksubsets_card_le
#print axioms Qatlib.QuantumParameterGeneration.bodyMarginal_sum
#print axioms Qatlib.QuantumParameterGeneration.ablate_sum
#print axioms Qatlib.QuantumParameterGeneration.ablate_marginal
#print axioms recordProb_eq_card_toFinset
#print axioms classical_sim_failure_le
#print axioms prob_coord_gt_le
#print axioms recordProb_query_le
#print axioms on_demand_budget_sufficient
#print axioms on_demand_sim_failure_le
#print axioms on_demand_vs_materialize
#print axioms risk_budget_sufficient
#print axioms pipeline_cost_contract
#print axioms packing_separation
#print axioms packing_coord_lower
#print axioms sparseAnsatz_corner_eq
#print axioms sparseAnsatz_lipschitz
#print axioms sparse_cover_exists
#print axioms cube_cover_sixfold_lower
#print axioms ksparseAnsatz_lipschitz
#print axioms ksparseAnsatz_corner_eq
#print axioms ksparse_cover_exists
#print axioms packing_separation_family
#print axioms card_weight_eq_choose
#print axioms ksparse_cover_needs
#print axioms ksparse_cover_sixfold
#print axioms readoutVec_lipschitz
#print axioms readout_packing
#print axioms separation_covering_pipeline
#print axioms perslot_anchored_barrier
#print axioms prodLayer_is_prob
#print axioms prodLayer_marginal
#print axioms ryProbFam_lipschitz
#print axioms ry_packing
#print axioms l1_prod_le_sum_l1
#print axioms ryProdProb_sum_eq_one
#print axioms ryProdProb_lipschitz
#print axioms ryProd_readout_lipschitz
#print axioms l1_sq_le_two_nrm
#print axioms circuitState_nrm_le
#print axioms bornCircuit_lipschitz
#print axioms circuit_packing
#print axioms ryTensorGate_norm
#print axioms ryTensorGate_lipschitz
#print axioms ryTensor_born_lipschitz
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.sum_prod_fun_marginal2
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.exp_sq_sum
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.exp_sq_dev_gen
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.var_sample_mean
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.exp_abs_sq_le
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.exp_l1_le_law_universal
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.var_sample_mean_le_diam
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.readout_dilution
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.readout_error_decomposition
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.readout_error_budget
#print axioms Qatlib.QuantumParameterGeneration.configs_lower_of_success_law
#print axioms Qatlib.QuantumParameterGeneration.configs_lower_of_success_uniform
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.exists_readout_compression
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.uniform_no_small_support_compression
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.readout_replaceability
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.readout_replaceability_law
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.markov_law
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.readout_chebyshev
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.varLaw_polar
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.varLaw_convexOn
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.varLaw_indicator
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.varLaw_le_bisection_of_mem_box
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.varLaw_le_bisection_of_range
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.varLaw_le_bisection
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.varLaw_bisection_attained
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.trained_mixture_dominance
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.trained_mixture_dominance_integral
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.trained_family_var_ceiling
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.law_sum_sq_le_one
#print axioms Qatlib.QuantumParameterGeneration.ExplicitLaw.readout_sweet_spot_varying
#print axioms Qatlib.QuantumParameterGeneration.separation_covering
#print axioms Qatlib.QuantumParameterGeneration.sign_family_coord_lower
#print axioms Qatlib.QuantumParameterGeneration.separation_covering_randomized
#print axioms sum_countAt
#print axioms sum_countAt_sq
#print axioms exp_sq_dev_eq
#print axioms exp_l1_le
#print axioms recordProb_le_of_exp
#print axioms prob_l1_gt_le
#print axioms l1_unobserved_lower
#print axioms exp_l1_ge_unobserved
#print axioms card_output_le_card_outcomes
#print axioms card_output_eq_card_outcomes
#print axioms counting_bound_and_sharpness
#print axioms exists_target_not_good
#print axioms exact_cover_bool_iff
#print axioms two_outcomes_three_vectors
#print axioms pipeline_cost_lower_bound
#print axioms l1_error_lower_bound_uniform_basis
#print axioms source_shot_bound_necessity
#print axioms card_le_of_hits_boolCube
#print axioms no_bitstring_cover_boolCube
#print axioms ryMat_isUnitary
#print axioms sum_bornProb_eq_one
#print axioms bornProb_ryMat_ryAngle
#print axioms three_born_vectors
#print axioms card_joint_readout_le
#print axioms no_joint_readout_cover_boolCube
#print axioms l1_error_ge_sub_div
#print axioms l1_error_zero_shots
#print axioms write_cost_lower_bound
#print axioms prob_unobservedEvent_eq
#print axioms prob_existsUnobserved_le
#print axioms sufficient_shots
#print axioms prob_allObserved_eq_zero
#print axioms card_hitCorners_le
#print axioms success_prob_le
#print axioms prob_unobserved_ge
#print axioms failure_prob_ge
#print axioms jointReadout_born_determined
#print axioms configs_lower_of_success

section DeltaABoundaryConsumers

example : deltaA massUni = 0 := deltaA_massUni

example : deltaA massXor = 1 / 2 := deltaA_massXor

example :
    (∑ ω : Om3, massUni ω * z0 ω = ∑ ω : Om3, massXor ω * z0 ω) ∧
    (∑ ω : Om3, massUni ω * z1 ω = ∑ ω : Om3, massXor ω * z1 ω) ∧
    (∑ ω : Om3, massUni ω * z2 ω = ∑ ω : Om3, massXor ω * z2 ω) ∧
    (∑ ω : Om3, massUni ω * (z0 ω * z1 ω) =
      ∑ ω : Om3, massXor ω * (z0 ω * z1 ω)) ∧
    (∑ ω : Om3, massUni ω * (z0 ω * z2 ω) =
      ∑ ω : Om3, massXor ω * (z0 ω * z2 ω)) ∧
    (∑ ω : Om3, massUni ω * (z1 ω * z2 ω) =
      ∑ ω : Om3, massXor ω * (z1 ω * z2 ω)) ∧
    deltaA massUni = 0 ∧ deltaA massXor = 1 / 2 :=
  xor_separation

#print axioms Qatlib.QuantumParameterGeneration.massUni_sum
#print axioms Qatlib.QuantumParameterGeneration.massXor_sum
#print axioms Qatlib.QuantumParameterGeneration.pCell_uni
#print axioms Qatlib.QuantumParameterGeneration.pCell_xor
#print axioms Qatlib.QuantumParameterGeneration.moments_uni
#print axioms Qatlib.QuantumParameterGeneration.moments_xor
#print axioms Qatlib.QuantumParameterGeneration.deltaA_massUni
#print axioms Qatlib.QuantumParameterGeneration.deltaA_massXor
#print axioms Qatlib.QuantumParameterGeneration.xor_separation

end DeltaABoundaryConsumers


section LoadingLipschitzConsumers

example (a₁ a₂ b₁ b₂ : ℝ) :
    |max a₁ a₂ - max b₁ b₂| ≤ |a₁ - b₁| + |a₂ - b₂| :=
  Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.abs_max_sub_max_le a₁ a₂ b₁ b₂

example (P Q : Bool × Bool → Bool → ℝ) :
    |accTab P - accTab Q| ≤
      ∑ x : Bool × Bool,
        (|P x false - Q x false| + |P x true - Q x true|) :=
  accTab_lipschitz P Q

#print axioms Qatlib.Concepts.MonteCarloMean.FinDistBounds.BinaryBayesTable.abs_max_sub_max_le
#print axioms Qatlib.QuantumParameterGeneration.accTab
#print axioms Qatlib.QuantumParameterGeneration.accTab_lipschitz

end LoadingLipschitzConsumers


section TrigCollapseConsumers

example (x y : ℝ) :
    TwoMonoCollapse (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y)
      (Real.cos (x + y)) :=
  pattern_cos_add x y

example (x y : ℝ) :
    TwoMonoCollapse (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y)
      (Real.sin (x - y)) :=
  pattern_sin_sub x y

#print axioms Qatlib.QuantumParameterGeneration.TwoMonoCollapse
#print axioms Qatlib.QuantumParameterGeneration.pattern_cos_add
#print axioms Qatlib.QuantumParameterGeneration.pattern_cos_sub
#print axioms Qatlib.QuantumParameterGeneration.pattern_sin_add
#print axioms Qatlib.QuantumParameterGeneration.pattern_sin_sub
#print axioms Qatlib.QuantumParameterGeneration.sin_patterns_odd_count

end TrigCollapseConsumers


section IdentitySkeletonConsumers

example : Qatlib.QuantumParameterGeneration.pauliX
    * Qatlib.QuantumParameterGeneration.pauliX = 1 :=
  Qatlib.QuantumParameterGeneration.pauliX_sq

example (θ : ℝ) :
    Qatlib.QuantumParameterGeneration.pauliGate θ
      Qatlib.QuantumParameterGeneration.pauliX
      = !![(θ.cos : ℂ), Complex.I * (θ.sin : ℂ);
           Complex.I * (θ.sin : ℂ), (θ.cos : ℂ)] :=
  Qatlib.QuantumParameterGeneration.gate_X_explicit θ

#print axioms Qatlib.QuantumParameterGeneration.pauliX_sq
#print axioms Qatlib.QuantumParameterGeneration.gate_X_explicit

end IdentitySkeletonConsumers


section IdentitySkeletonConsumers2

example : Qatlib.QuantumParameterGeneration.pauliZ
    * Qatlib.QuantumParameterGeneration.pauliX
    = Complex.I • Qatlib.QuantumParameterGeneration.pauliY :=
  Qatlib.QuantumParameterGeneration.pauliZ_mul_pauliX

example : Qatlib.QuantumParameterGeneration.expand1 1 0
    = Qatlib.QuantumParameterGeneration.pauliZ :=
  Qatlib.QuantumParameterGeneration.invariant_base_singleton

#print axioms Qatlib.QuantumParameterGeneration.pauliZ_mul_pauliX
#print axioms Qatlib.QuantumParameterGeneration.invariant_base_singleton
-- 以下三者为 IdentitySkeleton 内 private 引理（gate_X_star_explicit/
-- diag_goal_00/diag_goal_11），不作 Tests 消费。

end IdentitySkeletonConsumers2
