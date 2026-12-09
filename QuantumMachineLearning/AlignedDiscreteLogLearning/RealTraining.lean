module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.Training
public import Mathlib.Tactic.FinCases

/-!

# Transport from uniform exponents to genuine ciphertext training

The latent-word calculation is transported through the actual exponent and
ciphertext distributions.  The residual lower-half exponents are retained in
the fibers, so the proof uses their fair-bit marginal rather than assuming that
an independently invented four-bit law is the real input distribution.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces
open scoped BigOperators

noncomputable section
@[expose] public section

/-- Separate the coordinates of a function into a pair of coordinate functions. -/
def piProdEquiv (I A B : Type) : (I → A × B) ≃ ((I → A) × (I → B)) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun f i := (f.1 i, f.2 i)
  left_inv f := by
    funext i
    exact Prod.ext_iff.mpr ⟨rfl, rfl⟩
  right_inv _ := rfl

/-- Identify a four-bit structure with its four coordinate functions. -/
def bitVectorEquiv : Bits4 ≃ (Fin 4 → Bool) where
  toFun := bitAt
  invFun bits := ⟨bits 0, bits 1, bits 2, bits 3⟩
  left_inv word := by
    cases word
    rfl
  right_inv bits := by
    funext i
    fin_cases i <;> rfl

/-- Coordinatewise reading of a latent word is its original four-bit vector. -/
theorem bitAt_latentWord (G : PrimeGroup) (r : Fin 4 → Fin G.modulus) (i : Fin 4) :
    bitAt (G.latentWord r) i = G.hiddenBit (r i) := by
  fin_cases i <;> rfl

namespace PrimeGroup

/-- Attach the deterministic hard bit to every private exponent. -/
def rawSlotInput (G : PrimeGroup) (r : Fin 4 → Fin G.modulus) : Fin 4 → Slot (Fin G.modulus) :=
  fun i => (r i, G.hiddenBit (r i))

/-- Attach the deterministic hard bits to a complete private record. -/
def rawSlotRecord (G : PrimeGroup) (draw : Bool × (Fin 4 → Fin G.modulus)) :
    Bool × (Fin 4 → Slot (Fin G.modulus)) :=
  (draw.1, G.rawSlotInput draw.2)

/-- The latent deterministic challenge is the uniform exponent with its hard bit attached. -/
theorem exponentChallenge_eq_pushforward (G : PrimeGroup) :
    G.exponentChallenge = pushforward (uniformFin G.modulus) (fun r => (r, G.hiddenBit r)) :=
  realBitLaw_eq_pushforward _ _

/-- The latent four-coordinate input is the pushforward of four independent uniform exponents. -/
theorem exponentInputLaw_eq_pushforward_exponents (G : PrimeGroup) :
    G.exponentInputLaw =
      pushforward (independentBlock (uniformFin G.modulus) 4) G.rawSlotInput := by
  unfold exponentInputLaw independentBlock rawSlotInput
  symm
  calc
    pushforward (independent fun _ : Fin 4 => uniformFin G.modulus)
        (fun r i => (r i, G.hiddenBit (r i))) =
        independent (fun _ : Fin 4 =>
          pushforward (uniformFin G.modulus) (fun r => (r, G.hiddenBit r))) := by
      exact pushforward_independent
        (I := Fin 4) (X := fun _ => Fin G.modulus) (Y := fun _ => Slot (Fin G.modulus))
        (fun _ => uniformFin G.modulus) (fun _ r => (r, G.hiddenBit r))
    _ = independent (fun _ : Fin 4 => G.exponentChallenge) := by
      congr 1
      funext i
      exact G.exponentChallenge_eq_pushforward.symm

/-- Uniform exponents and a public context before their latent bits are exposed. -/
def rawRecordLaw (G : PrimeGroup) : FinDist (Bool × (Fin 4 → Fin G.modulus)) :=
  FinDist.independentPair fairBit (independentBlock (uniformFin G.modulus) 4)

/-- The latent public record law is the pushforward of independent uniform exponents. -/
theorem exponentRecordLaw_eq_pushforward_raw (G : PrimeGroup) :
    G.exponentRecordLaw = pushforward G.rawRecordLaw G.rawSlotRecord := by
  have hid : pushforward fairBit (fun z : Bool => z) = fairBit := by
    apply FinDist.ext
    intro z
    rw [pushforward_prob]
    simp
  have hraw : G.rawSlotRecord = (fun draw => (draw.1, G.rawSlotInput draw.2)) := rfl
  unfold exponentRecordLaw rawRecordLaw
  rw [G.exponentInputLaw_eq_pushforward_exponents, hraw]
  simpa only [hid] using
    (pushforward_independentPair fairBit (independentBlock (uniformFin G.modulus) 4)
      (fun z : Bool => z) G.rawSlotInput).symm

/-- Convert a private exponent record to the learner's visible real ciphertext record. -/
def realRecordFromRaw (G : PrimeGroup) (draw : Bool × (Fin 4 → Fin G.modulus)) :
    Bool × (Fin 4 → Slot ((ZMod G.p)ˣ)) :=
  G.ciphertextRecordEquiv (G.rawSlotRecord draw)

/-- A real ciphertext record has the exact law of the original uniform-exponent generator. -/
theorem realRecordLaw_eq_pushforward_raw (G : PrimeGroup) :
    G.realRecordLaw = pushforward G.rawRecordLaw G.realRecordFromRaw := by
  rw [G.realRecordLaw_eq_relabel, G.exponentRecordLaw_eq_pushforward_raw]
  apply FinDist.ext
  intro target
  simp only [relabel, pushforward_prob]
  apply Finset.sum_congr rfl
  intro draw _
  by_cases h : G.rawSlotRecord draw = G.ciphertextRecordEquiv.symm target
  · have hr : G.realRecordFromRaw draw = target := by
      change G.ciphertextRecordEquiv (G.rawSlotRecord draw) = target
      rw [h, Equiv.apply_symm_apply]
    simp [h, hr]
  · have hn : G.realRecordFromRaw draw ≠ target := by
      intro hr
      apply h
      change G.ciphertextRecordEquiv (G.rawSlotRecord draw) = target at hr
      rw [← hr, Equiv.symm_apply_apply]
    simp [h, hn]

/-- Splitting an exponent into its hard bit and lower-half residue preserves its uniform mass. -/
theorem uniformFin_exponentHalf_prob (G : PrimeGroup) (pair : Bool × Fin (G.modulus / 2)) :
    (uniformFin G.modulus).prob (G.exponentHalfEquiv.symm pair) =
      (FinDist.independentPair fairBit (uniformFin (G.modulus / 2))).prob pair := by
  have h := congrArg (fun μ : FinDist (Fin G.modulus) => μ.prob (G.exponentHalfEquiv.symm pair))
    G.uniformFin_eq_relabel_exponentHalf
  simpa only [relabel, Equiv.symm_symm, Equiv.apply_symm_apply] using h

/-- The word generated from four split exponents is precisely the first bit coordinates. -/
theorem latentWord_split_iff (G : PrimeGroup)
    (pairs : Fin 4 → Bool × Fin (G.modulus / 2)) (word : Bits4) :
    G.latentWord (fun i => G.exponentHalfEquiv.symm (pairs i)) = word ↔
      (fun i => (pairs i).1) = bitAt word := by
  constructor
  · intro h
    funext i
    have hb := congrArg (fun w => bitAt w i) h
    rw [bitAt_latentWord] at hb
    simpa only [hiddenBit_eq_exponentHalfEquiv_fst, Equiv.apply_symm_apply] using hb
  · intro h
    apply bitVectorEquiv.injective
    funext i
    change bitAt (G.latentWord (fun i => G.exponentHalfEquiv.symm (pairs i))) i = bitAt word i
    rw [bitAt_latentWord]
    have hb := congrFun h i
    simpa only [hiddenBit_eq_exponentHalfEquiv_fst, Equiv.apply_symm_apply] using hb

/-- The product mass after splitting exponents factors into bits and independent residuals. -/
theorem exponentBlock_split_prob (G : PrimeGroup)
    (pairs : Fin 4 → Bool × Fin (G.modulus / 2)) :
    (independentBlock (uniformFin G.modulus) 4).prob
        (fun i => G.exponentHalfEquiv.symm (pairs i)) =
      (independent (fun _ : Fin 4 => fairBit)).prob (fun i => (pairs i).1) *
        (independentBlock (uniformFin (G.modulus / 2)) 4).prob (fun i => (pairs i).2) := by
  simp only [independentBlock, independent]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact G.uniformFin_exponentHalf_prob (pairs i)

/-- Every latent four-bit word has exactly mass `(1/2)^4` under the uniform exponent law. -/
theorem exponentBlock_latentWord_fiber (G : PrimeGroup) (word : Bits4) :
    (∑ r : Fin 4 → Fin G.modulus,
      if G.latentWord r = word then (independentBlock (uniformFin G.modulus) 4).prob r else 0) =
        (1 / (2 : ℝ)) ^ 4 := by
  let split : (Fin 4 → Fin G.modulus) ≃
      (Fin 4 → Bool × Fin (G.modulus / 2)) :=
    Equiv.piCongrRight (fun _ => G.exponentHalfEquiv)
  let unpair := piProdEquiv (Fin 4) Bool (Fin (G.modulus / 2))
  have hsplit (pairs : Fin 4 → Bool × Fin (G.modulus / 2)) :
      split.symm pairs = fun i => G.exponentHalfEquiv.symm (pairs i) := rfl
  calc
    (∑ r : Fin 4 → Fin G.modulus,
        if G.latentWord r = word then (independentBlock (uniformFin G.modulus) 4).prob r else 0) =
        ∑ pairs : Fin 4 → Bool × Fin (G.modulus / 2),
          if G.latentWord (split.symm pairs) = word then
            (independentBlock (uniformFin G.modulus) 4).prob (split.symm pairs) else 0 :=
      (Equiv.sum_comp split.symm _).symm
    _ = ∑ separated : (Fin 4 → Bool) × (Fin 4 → Fin (G.modulus / 2)),
          if separated.1 = bitAt word then
            (independent (fun _ : Fin 4 => fairBit)).prob separated.1 *
              (independentBlock (uniformFin (G.modulus / 2)) 4).prob separated.2 else 0 := by
      rw [← Equiv.sum_comp unpair.symm]
      apply Finset.sum_congr rfl
      intro separated _
      have hbits : (fun i => ((unpair.symm separated) i).1) = separated.1 := rfl
      have hresidual : (fun i => ((unpair.symm separated) i).2) = separated.2 := rfl
      by_cases h : separated.1 = bitAt word
      · have he : G.latentWord (split.symm (unpair.symm separated)) = word := by
          rw [hsplit]
          apply (G.latentWord_split_iff (unpair.symm separated) word).2
          exact hbits.trans h
        simp only [he, h, ite_true]
        have hp := G.exponentBlock_split_prob (unpair.symm separated)
        simpa only [hsplit, hbits, hresidual, h] using hp
      · have he : G.latentWord (split.symm (unpair.symm separated)) ≠ word := by
          rw [hsplit]
          intro heq
          have hb := (G.latentWord_split_iff (unpair.symm separated) word).1 heq
          exact h (hbits.symm.trans hb)
        simp only [he, h, ite_false]
    _ = ∑ bits : Fin 4 → Bool, ∑ residual : Fin 4 → Fin (G.modulus / 2),
          if bits = bitAt word then
            (independent (fun _ : Fin 4 => fairBit)).prob bits *
              (independentBlock (uniformFin (G.modulus / 2)) 4).prob residual else 0 :=
      Fintype.sum_prod_type _
    _ = ∑ bits : Fin 4 → Bool,
          if bits = bitAt word then (independent (fun _ : Fin 4 => fairBit)).prob bits else 0 := by
      apply Finset.sum_congr rfl
      intro bits _
      by_cases h : bits = bitAt word
      · simp only [h, ite_true]
        rw [← Finset.mul_sum, (independentBlock (uniformFin (G.modulus / 2)) 4).sum_one, mul_one]
      · simp [h]
    _ = (independent (fun _ : Fin 4 => fairBit)).prob (bitAt word) := by simp
    _ = (1 / (2 : ℝ)) ^ 4 := by simp [independent, fairBit]

/-- Forgetting the private lower-half residues yields exactly the uniform context--word law. -/
theorem rawRecordLaw_latentWord (G : PrimeGroup) :
    pushforward G.rawRecordLaw (fun draw => (draw.1, G.latentWord draw.2)) = wordRecordLaw := by
  apply FinDist.ext
  rintro ⟨z, word⟩
  rw [pushforward_prob]
  calc
    (∑ draw : Bool × (Fin 4 → Fin G.modulus),
        if (draw.1, G.latentWord draw.2) = (z, word) then G.rawRecordLaw.prob draw else 0) =
        ∑ context : Bool, ∑ r : Fin 4 → Fin G.modulus,
          if (context, G.latentWord r) = (z, word) then
            fairBit.prob context * (independentBlock (uniformFin G.modulus) 4).prob r else 0 := by
      simp only [rawRecordLaw, FinDist.independentPair_prob, Fintype.sum_prod_type]
    _ = fairBit.prob z * (1 / (2 : ℝ)) ^ 4 := by
      rw [Fintype.sum_bool]
      have hfiber (context : Bool) :
          (∑ r : Fin 4 → Fin G.modulus,
            if (context, G.latentWord r) = (z, word) then
              fairBit.prob context * (independentBlock (uniformFin G.modulus) 4).prob r else 0) =
          if context = z then fairBit.prob context * (1 / (2 : ℝ)) ^ 4 else 0 := by
        by_cases h : context = z
        · subst context
          simp only [Prod.mk.injEq, true_and]
          calc
            (∑ r : Fin 4 → Fin G.modulus,
                if G.latentWord r = word then
                  fairBit.prob z * (independentBlock (uniformFin G.modulus) 4).prob r else 0) =
                fairBit.prob z * ∑ r : Fin 4 → Fin G.modulus,
                  if G.latentWord r = word then
                    (independentBlock (uniformFin G.modulus) 4).prob r else 0 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro r _
              by_cases hr : G.latentWord r = word <;> simp [hr]
            _ = fairBit.prob z * (1 / (2 : ℝ)) ^ 4 := by
              rw [G.exponentBlock_latentWord_fiber]
        · simp [h]
      rw [hfiber false, hfiber true]
      cases z <;> simp [fairBit]
    _ = wordRecordLaw.prob (z, word) := by
      have hcard : Fintype.card (Bool × Bits4) = 32 := by decide
      simp only [wordRecordLaw, uniformOn, hcard, fairBit]
      norm_num

/-- Real rows generated from private exponents have exactly the latent disclosure information. -/
theorem informative_realRow_fromRaw (G : PrimeGroup) (regime : Regime) (head : Bool)
    (draw : Bool × (Fin 4 → Fin G.modulus)) :
    informative regime (G.realRow regime head (G.realRecordFromRaw draw)) =
      informative regime (wordRow regime head (draw.1, G.latentWord draw.2)) := by
  rfl

/-- Forgetting the residual exponents preserves the one-row missing-head probability. -/
theorem rawRecord_missing_probability (G : PrimeGroup) (regime : Regime) (head : Bool) :
    eventMass G.rawRecordLaw (fun draw =>
        informative regime (wordRow regime head (draw.1, G.latentWord draw.2)) = false) =
      (misses regime : ℝ) / 32 := by
  calc
    eventMass G.rawRecordLaw (fun draw =>
        informative regime (wordRow regime head (draw.1, G.latentWord draw.2)) = false) =
        eventMass wordRecordLaw (fun draw =>
          informative regime (wordRow regime head draw) = false) := by
      rw [← G.rawRecordLaw_latentWord, eventMass_pushforward]
    _ = (misses regime : ℝ) / 32 := wordRecord_missing_probability regime head

/-- One genuine ciphertext training row misses the head with probability `misses / 32`. -/
theorem realRecord_missing_probability (G : PrimeGroup) (regime : Regime) (head : Bool) :
    eventMass G.realRecordLaw
        (fun draw => informative regime (G.realRow regime head draw) = false) =
      (misses regime : ℝ) / 32 := by
  calc
    eventMass G.realRecordLaw
        (fun draw => informative regime (G.realRow regime head draw) = false) =
        eventMass G.rawRecordLaw (fun draw =>
          informative regime (wordRow regime head (draw.1, G.latentWord draw.2)) = false) := by
      rw [G.realRecordLaw_eq_pushforward_raw, eventMass_pushforward]
      simp only [G.informative_realRow_fromRaw]
    _ = eventMass wordRecordLaw (fun draw =>
          informative regime (wordRow regime head draw) = false) := by
      rw [← G.rawRecordLaw_latentWord, eventMass_pushforward]
    _ = (misses regime : ℝ) / 32 := wordRecord_missing_probability regime head

/-- A block of real records is transported from the independent private exponent records. -/
theorem realRecordBlock_eq_pushforward_raw (G : PrimeGroup) (rows : ℕ) :
    independentBlock G.realRecordLaw rows =
      pushforward (independentBlock G.rawRecordLaw rows)
        (fun sample i => G.realRecordFromRaw (sample i)) := by
  unfold independentBlock
  rw [pushforward_independent]
  congr 1
  funext i
  exact G.realRecordLaw_eq_pushforward_raw

/-- The genuine fixed-length ciphertext training law misses the head with probability
`(misses / 32)^rows`; this is not a probability computed on a substituted input distribution. -/
theorem realTraining_missing_probability (G : PrimeGroup) (regime : Regime) (head : Bool)
    (rows : ℕ) :
    eventMass (G.realTrainingLaw regime head rows)
        (fun sample => learnHead regime (trainingRows sample) = none) =
      ((misses regime : ℝ) / 32) ^ rows := by
  rw [realTrainingLaw, eventMass_pushforward, G.realRecordBlock_eq_pushforward_raw,
    eventMass_pushforward]
  have hevent :
      (fun sample : Fin rows → Bool × (Fin 4 → Fin G.modulus) =>
        learnHead regime (trainingRows (fun i =>
          G.realRow regime head (G.realRecordFromRaw (sample i)))) = none) =
      (fun sample => ∀ i,
        informative regime (wordRow regime head ((sample i).1, G.latentWord (sample i).2)) = false) := by
    funext sample
    apply propext
    rw [learnHead_eq_none_iff]
    constructor
    · intro h i
      have hi := h (G.realRow regime head (G.realRecordFromRaw (sample i)))
        (List.mem_ofFn.mpr ⟨i, rfl⟩)
      rw [G.informative_realRow_fromRaw] at hi
      exact hi
    · intro h row hrow
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      rw [G.informative_realRow_fromRaw]
      exact h i
  unfold independentBlock
  simp only [hevent]
  calc
    (eventMass (independent fun _ : Fin rows => G.rawRecordLaw)
        (fun sample => ∀ i, informative regime
          (wordRow regime head ((sample i).1, G.latentWord (sample i).2)) = false)) =
        ∏ i : Fin rows, eventMass G.rawRecordLaw (fun draw => informative regime
          (wordRow regime head (draw.1, G.latentWord draw.2)) = false) := by
      convert (independent_eventMass_all (fun _ : Fin rows => G.rawRecordLaw)
        (fun _ draw => informative regime
          (wordRow regime head (draw.1, G.latentWord draw.2)) = false)) using 1
      exact eventMass_decidablePred_irrelevant _ _ _ _
    _ = ((misses regime : ℝ) / 32) ^ rows := by
      simp only [rawRecord_missing_probability, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]

/-- With `8*n` aligned real ciphertext rows, the training miss probability is `2^(-8*n)`. -/
theorem aligned_realTraining_missing_probability (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.realTrainingLaw .aligned head (8 * n))
        (fun sample => learnHead .aligned (trainingRows sample) = none) =
      (1 / (2 : ℝ)) ^ (8 * n) := by
  rw [realTraining_missing_probability]
  norm_num [misses]

/-- With `8*n` half-aligned real ciphertext rows, the miss probability is `(3/4)^(8*n)`. -/
theorem halfAligned_realTraining_missing_probability (G : PrimeGroup) (head : Bool) (n : ℕ) :
    eventMass (G.realTrainingLaw .halfAligned head (8 * n))
        (fun sample => learnHead .halfAligned (trainingRows sample) = none) =
      (3 / (4 : ℝ)) ^ (8 * n) := by
  rw [realTraining_missing_probability]
  norm_num [misses]

/-- No number of misaligned rows can identify the head through this disclosure. -/
theorem misaligned_realTraining_missing_probability (G : PrimeGroup) (head : Bool) (rows : ℕ) :
    eventMass (G.realTrainingLaw .misaligned head rows)
        (fun sample => learnHead .misaligned (trainingRows sample) = none) = 1 := by
  rw [realTraining_missing_probability]
  norm_num [misses]

end PrimeGroup
end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
