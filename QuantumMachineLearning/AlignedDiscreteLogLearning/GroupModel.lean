module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.Disclosure
public import QuantumMachineLearning.AlignedDiscreteLogLearning.RandomizedHardness
public import QuantumMachineLearning.AlignedDiscreteLogLearning.QuantumRecovery
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.NormNum

/-!

# Prime-group learning inputs and hard-bit challenges

The original data generator is represented by four independent canonical
exponents.  Multiplicative ciphertexts and half-exponent bits are deterministic
functions of those witnesses.  Real challenges pair the visible ciphertext with
its hard bit; ideal challenges pair the same ciphertext marginal with an
independent fair bit.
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

/-- A prime multiplicative group with a chosen generator of all nonzero residues. -/
structure PrimeGroup where
  p : ℕ
  prime : Nat.Prime p
  hp : 2 < p
  g : (ZMod p)ˣ
  generator : orderOf g = p - 1

namespace PrimeGroup

/-- The exponent modulus of the original question. -/
def modulus (G : PrimeGroup) : ℕ := G.p - 1

/-- The prime modulus is nonzero. -/
instance neZeroModulusPrime (G : PrimeGroup) : NeZero G.p where
  out := by
    have hp := G.hp
    omega

/-- The primality fact needed by the residue-field interface. -/
instance factPrime (G : PrimeGroup) : Fact (Nat.Prime G.p) where
  out := G.prime

/-- The exponent modulus is nonzero for every odd-prime group. -/
instance (G : PrimeGroup) : NeZero G.modulus where
  out := by
    have hp := G.hp
    dsimp [modulus]
    omega

/-- The uniform law on a nonempty finite residue type. -/
def uniformFin (n : ℕ) [NeZero n] : FinDist (Fin n) where
  prob _ := (n : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n)).ne')

/-- The exponent's hidden half-interval bit. -/
def hiddenBit (G : PrimeGroup) (r : Fin G.modulus) : Bool :=
  decide (G.modulus / 2 ≤ r.val)

/-- The unit group of a prime residue field has exactly `p-1` elements. -/
theorem card_units (G : PrimeGroup) : Fintype.card (ZMod G.p)ˣ = G.modulus := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime G.prime]
  rfl

/-- Powers of the chosen generator form an equivalence between exponents and visible ciphertexts. -/
def exponentCiphertextEquiv (G : PrimeGroup) : Fin G.modulus ≃ (ZMod G.p)ˣ :=
  Equiv.ofBijective (fun r : Fin G.modulus => G.g ^ r.val) <| by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · intro a b hab
      apply Fin.ext
      exact pow_injOn_Iio_orderOf
        (by simpa only [G.generator, Set.mem_Iio, modulus] using a.isLt)
        (by simpa only [G.generator, Set.mem_Iio, modulus] using b.isLt) hab
    · rw [Fintype.card_fin, G.card_units]

/-- The ciphertext generated from one canonical exponent. -/
def ciphertext (G : PrimeGroup) (r : Fin G.modulus) : (ZMod G.p)ˣ :=
  G.g ^ r.val

/-- The canonical exponent-ciphertext equivalence computes precisely the visible power. -/
theorem exponentCiphertextEquiv_apply (G : PrimeGroup) (r : Fin G.modulus) :
    G.exponentCiphertextEquiv r = G.ciphertext r := rfl

/-- The hidden half-exponent bit of a visible group element. -/
def ciphertextHiddenBit (G : PrimeGroup) (x : (ZMod G.p)ˣ) : Bool :=
  G.hiddenBit (G.exponentCiphertextEquiv.symm x)

/-- Decoding a generated ciphertext by the canonical equivalence recovers its sampled bit. -/
theorem ciphertextHiddenBit_ciphertext (G : PrimeGroup) (r : Fin G.modulus) :
    G.ciphertextHiddenBit (G.ciphertext r) = G.hiddenBit r := by
  rw [ciphertextHiddenBit, ← G.exponentCiphertextEquiv_apply r, Equiv.symm_apply_apply]

/-- One real slot contains the ciphertext and the corresponding hard bit. -/
def realSlot (G : PrimeGroup) (r : Fin G.modulus) : Slot ((ZMod G.p)ˣ) :=
  (ciphertext G r, hiddenBit G r)

/-- The four independent real slots of one learning input. -/
def realSlots (G : PrimeGroup) (r : Fin 4 → Fin G.modulus) : Fin 4 → Slot ((ZMod G.p)ˣ) :=
  fun i => realSlot G (r i)

/-- The latent word recovered from the four exponents is exactly the slot-bit word. -/
def latentWord (G : PrimeGroup) (r : Fin 4 → Fin G.modulus) : Bits4 :=
  ⟨hiddenBit G (r 0), hiddenBit G (r 1), hiddenBit G (r 2), hiddenBit G (r 3)⟩

/-- The four real slots expose the latent word prescribed by the data generator. -/
theorem slotBits_realSlots (G : PrimeGroup) (r : Fin 4 → Fin G.modulus) :
    slotBits (realSlots G r) = latentWord G r := rfl

/-- The uniform ciphertext marginal, without exposing the sampled exponent to the learner. -/
def ciphertextLaw (G : PrimeGroup) : FinDist ((ZMod G.p)ˣ) :=
  relabel G.exponentCiphertextEquiv (uniformFin G.modulus)

/-- Every visible ciphertext has the same marginal mass as one uniform exponent. -/
theorem ciphertextLaw_prob (G : PrimeGroup) (x : (ZMod G.p)ˣ) :
    G.ciphertextLaw.prob x = (G.modulus : ℝ)⁻¹ := rfl

/-- A real challenge supplies a visible ciphertext and its half-exponent bit. -/
def realChallenge (G : PrimeGroup) : FinDist ((ZMod G.p)ˣ × Bool) :=
  realBitLaw G.ciphertextLaw G.ciphertextHiddenBit

/-- The latent challenge before applying the exponent--ciphertext equivalence. -/
def exponentChallenge (G : PrimeGroup) : FinDist (Fin G.modulus × Bool) :=
  realBitLaw (uniformFin G.modulus) G.hiddenBit

/-- The product equivalence from latent challenges to visible ciphertext challenges. -/
def ciphertextChallengeEquiv (G : PrimeGroup) :
    (Fin G.modulus × Bool) ≃ ((ZMod G.p)ˣ × Bool) :=
  Equiv.prodCongr G.exponentCiphertextEquiv (Equiv.refl Bool)

/-- A real challenge is the latent deterministic challenge transported to ciphertexts. -/
theorem realChallenge_eq_relabel (G : PrimeGroup) :
    G.realChallenge = relabel G.ciphertextChallengeEquiv G.exponentChallenge := by
  apply FinDist.ext
  rintro ⟨x, b⟩
  by_cases h : G.hiddenBit (G.exponentCiphertextEquiv.symm x) = b <;>
    simp [realChallenge, exponentChallenge, ciphertextChallengeEquiv, realBitLaw,
      ciphertextLaw, ciphertextHiddenBit, relabel, mul_ite, h]

/-- An ideal challenge supplies the same ciphertext marginal and an independent fair bit. -/
def idealChallenge (G : PrimeGroup) : FinDist ((ZMod G.p)ˣ × Bool) :=
  idealBitLaw G.ciphertextLaw

/-- Four independent latent deterministic challenges. -/
def exponentInputLaw (G : PrimeGroup) : FinDist (Fin 4 → Slot (Fin G.modulus)) :=
  independent (fun _ : Fin 4 => G.exponentChallenge)

/-- The coordinatewise equivalence from latent inputs to visible ciphertext inputs. -/
def ciphertextInputEquiv (G : PrimeGroup) :
    (Fin 4 → Slot (Fin G.modulus)) ≃ (Fin 4 → Slot ((ZMod G.p)ˣ)) :=
  Equiv.piCongrRight (fun _ : Fin 4 => G.ciphertextChallengeEquiv)

/-- Four independent real ciphertext-bit pairs forming one raw learning input. -/
def realInputLaw (G : PrimeGroup) : FinDist (Fin 4 → Slot ((ZMod G.p)ˣ)) :=
  independent (fun _ : Fin 4 => G.realChallenge)

/-- The real four-slot law is the coordinatewise transport of the latent law. -/
theorem realInputLaw_eq_relabel (G : PrimeGroup) :
    G.realInputLaw = relabel G.ciphertextInputEquiv G.exponentInputLaw := by
  unfold realInputLaw exponentInputLaw ciphertextInputEquiv
  rw [independent_relabel]
  simp only [realChallenge_eq_relabel]

/-- Four independent ciphertexts with independent fair replacement bits. -/
def idealInputLaw (G : PrimeGroup) : FinDist (Fin 4 → Slot ((ZMod G.p)ˣ)) :=
  independent (fun _ : Fin 4 => G.idealChallenge)

/-- A fair public context and one real four-coordinate input. -/
def realRecordLaw (G : PrimeGroup) : FinDist (Bool × (Fin 4 → Slot ((ZMod G.p)ˣ))) :=
  FinDist.independentPair fairBit G.realInputLaw

/-- A fair public context and one latent four-coordinate input. -/
def exponentRecordLaw (G : PrimeGroup) : FinDist (Bool × (Fin 4 → Slot (Fin G.modulus))) :=
  FinDist.independentPair fairBit G.exponentInputLaw

/-- The equivalence from a latent public record to a visible ciphertext record. -/
def ciphertextRecordEquiv (G : PrimeGroup) :
    (Bool × (Fin 4 → Slot (Fin G.modulus))) ≃
      (Bool × (Fin 4 → Slot ((ZMod G.p)ˣ))) :=
  Equiv.prodCongr (Equiv.refl Bool) G.ciphertextInputEquiv

/-- The real public record law is the transport of the latent public record law. -/
theorem realRecordLaw_eq_relabel (G : PrimeGroup) :
    G.realRecordLaw = relabel G.ciphertextRecordEquiv G.exponentRecordLaw := by
  apply FinDist.ext
  rintro ⟨z, slots⟩
  have h := congrArg (fun μ : FinDist (Fin 4 → Slot ((ZMod G.p)ˣ)) => μ.prob slots)
    G.realInputLaw_eq_relabel
  simpa [realRecordLaw, exponentRecordLaw, ciphertextRecordEquiv,
    FinDist.independentPair_prob, relabel] using
      congrArg (fun mass : ℝ => fairBit.prob z * mass) h

/-- Convert a sampled real input to the row visible to the learner. -/
def realRow (G : PrimeGroup) (regime : Regime) (head : Bool)
    (draw : Bool × (Fin 4 → Slot ((ZMod G.p)ˣ))) : LabeledRow (RawInput ((ZMod G.p)ˣ)) :=
  makeRow regime head draw.1 (fun i => (draw.2 i).1) (slotBits draw.2)

/-- The genuine fixed-length training distribution, with one head shared by every row. -/
def realTrainingLaw (G : PrimeGroup) (regime : Regime) (head : Bool) (rows : ℕ) :
    FinDist (Fin rows → LabeledRow (RawInput ((ZMod G.p)ˣ))) :=
  pushforward (independentBlock G.realRecordLaw rows) fun samples i =>
    G.realRow regime head (samples i)

/-- Convert a fixed-length training sample to the list consumed by the learners. -/
def trainingRows {Raw : Type} {rows : ℕ} (sample : Fin rows → LabeledRow Raw) :
    List (LabeledRow Raw) :=
  List.ofFn sample

/-- The visible training transcript is the row map of the independent real records. -/
theorem trainingRows_realTrainingLaw (G : PrimeGroup) (regime : Regime) (head : Bool)
    (rows : ℕ) (samples : Fin rows → Bool × (Fin 4 → Slot ((ZMod G.p)ˣ))) :
    trainingRows (fun i => G.realRow regime head (samples i)) =
      (List.ofFn samples).map (G.realRow regime head) := by
  simp [trainingRows, List.map_ofFn, Function.comp_def]

/-- The real group challenge satisfies the real-bit support condition. -/
theorem realChallenge_real (G : PrimeGroup) : RealChallenge G.realChallenge G.ciphertextHiddenBit :=
  realBitLaw_real _ _

/-- The ideal group challenge satisfies the fair-bit fiber condition. -/
theorem idealChallenge_fair (G : PrimeGroup) : FairChallenge G.idealChallenge :=
  idealBitLaw_fair _

/-- Real and ideal group challenges have exactly the same visible ciphertext marginal. -/
theorem realChallenge_sameRawMarginal (G : PrimeGroup) :
    SameRawMarginal G.realChallenge G.idealChallenge :=
  realBitLaw_sameRawMarginal _ _

/-- A predictor's real-ideal challenge gap equals its real half-exponent-bit advantage. -/
theorem challenge_gap_eq_advantage (G : PrimeGroup) (predict : (ZMod G.p)ˣ → Bool) :
    eventMass G.realChallenge (predictionEvent predict) -
        eventMass G.idealChallenge (predictionEvent predict) =
      eventMass G.realChallenge (fun x => predict x.1 = G.ciphertextHiddenBit x.1) - 1 / 2 :=
  prediction_gap_eq_advantage G.realChallenge G.idealChallenge G.ciphertextHiddenBit predict
    G.realChallenge_real G.idealChallenge_fair

/-- A challenge distinguisher gives the exact real--ideal prediction gap.  The separate
`coinPrediction_excess_eq_gap` theorem handles a predictor using its own independent coin. -/
theorem challenge_distinguisher_gap_eq_prediction_gap (G : PrimeGroup)
    (D : (ZMod G.p)ˣ × Bool → Bool) :
    eventMass G.realChallenge (fun x => D x = true) -
        eventMass G.idealChallenge (fun x => D x = true) =
      eventMass G.realChallenge
        (fun x => distinguisherPredictor D x = G.ciphertextHiddenBit x.1) -
      eventMass G.idealChallenge (fun x => distinguisherPredictor D x = x.2) :=
  distinguisher_gap_eq_prediction_gap G.realChallenge G.idealChallenge
    G.ciphertextHiddenBit D G.realChallenge_real

end PrimeGroup
end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
