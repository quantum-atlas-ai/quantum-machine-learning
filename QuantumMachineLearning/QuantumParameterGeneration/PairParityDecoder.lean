module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSpinKernel

/-!
# Concrete parity recoding of every original record bit

A record has two global bits and two three-bit cells per pair block.
Each cell retains its two free bits and recovers one informative parity.
This is an explicit Boolean equivalence, not an assumed decoder.
Integer word packing and the random generator remain separate implementations.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

abbrev PairParityTriple := (Bool × Bool) × Bool
abbrev PairParityRecord (ι : Type*) :=
  (ι → PairParityTriple × PairParityTriple) × (Bool × Bool)
abbrev PairParityNuisance (ι : Type*) :=
  (ι → (Bool × Bool) × (Bool × Bool)) × (Bool × Bool)

/-- The mask parity includes both global bits and all three local bits. -/
def pairParityDecodeTriple (g : Bool × Bool) (t : PairParityTriple) : Bool :=
  Bool.xor (Bool.xor g.1 g.2) (Bool.xor (Bool.xor t.1.1 t.1.2) t.2)

/-- The pivot is uniquely determined by the informative parity and free bits. -/
def pairParityCompleteTriple (g f : Bool × Bool) (s : Bool) : PairParityTriple :=
  (f, Bool.xor (Bool.xor g.1 g.2) (Bool.xor s (Bool.xor f.1 f.2)))

theorem pairParityDecode_complete (g f : Bool × Bool) (s : Bool) :
    pairParityDecodeTriple g (pairParityCompleteTriple g f s) = s := by
  rcases g with ⟨g₁, g₂⟩
  rcases f with ⟨f₁, f₂⟩
  cases g₁ <;> cases g₂ <;> cases f₁ <;> cases f₂ <;> cases s <;> rfl

theorem pairParityComplete_decode (g : Bool × Bool) (t : PairParityTriple) :
    pairParityCompleteTriple g t.1 (pairParityDecodeTriple g t) = t := by
  rcases g with ⟨g₁, g₂⟩
  rcases t with ⟨⟨f₁, f₂⟩, p⟩
  cases g₁ <;> cases g₂ <;> cases f₁ <;> cases f₂ <;> cases p <;> rfl

/-- All original bits are retained, including the common global bits. -/
def pairParityRecordEquiv (ι : Type*) :
    PairParityRecord ι ≃ (ι → Bool × Bool) × PairParityNuisance ι where
  toFun x :=
    ((fun i => (pairParityDecodeTriple x.2 (x.1 i).1,
      pairParityDecodeTriple x.2 (x.1 i).2)),
      ((fun i => ((x.1 i).1.1, (x.1 i).2.1)), x.2))
  invFun y :=
    ((fun i => (pairParityCompleteTriple y.2.2 (y.2.1 i).1 (y.1 i).1,
      pairParityCompleteTriple y.2.2 (y.2.1 i).2 (y.1 i).2)), y.2.2)
  left_inv x := by
    apply Prod.ext
    · funext i
      exact Prod.ext (pairParityComplete_decode x.2 (x.1 i).1)
        (pairParityComplete_decode x.2 (x.1 i).2)
    · rfl
  right_inv y := by
    apply Prod.ext
    · funext i
      exact Prod.ext (pairParityDecode_complete y.2.2 (y.2.1 i).1 (y.1 i).1)
        (pairParityDecode_complete y.2.2 (y.2.1 i).2 (y.1 i).2)
    · rfl

theorem pairParityRecordEquiv_first (ι : Type*) (x : PairParityRecord ι) (i : ι) :
    ((pairParityRecordEquiv ι x).1 i).1 =
      pairParityDecodeTriple x.2 (x.1 i).1 := rfl

theorem pairParityRecordEquiv_second (ι : Type*) (x : PairParityRecord ι) (i : ι) :
    ((pairParityRecordEquiv ι x).1 i).2 =
      pairParityDecodeTriple x.2 (x.1 i).2 := rfl

theorem pairParityRecordEquiv_nuisance (ι : Type*) (x : PairParityRecord ι) :
    (pairParityRecordEquiv ι x).2 =
      ((fun i => ((x.1 i).1.1, (x.1 i).2.1)), x.2) := rfl

theorem pairParityRecord_card (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (PairParityRecord ι) = 2 ^ (6 * Fintype.card ι + 2) := by
  norm_num [PairParityRecord, PairParityTriple, Fintype.card_fun, pow_add, pow_mul]

theorem pairParityNuisance_card (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Fintype.card (PairParityNuisance ι) = 2 ^ (4 * Fintype.card ι + 2) := by
  norm_num [PairParityNuisance, Fintype.card_fun, pow_add, pow_mul]

theorem pairParityRecordScale (ι : Type*) [Fintype ι] [DecidableEq ι] :
    pairRecordScale ι (PairParityNuisance ι) =
      (2 : ℝ) ^ (6 * Fintype.card ι + 2) := by
  unfold pairRecordScale
  rw [pairParityNuisance_card]
  push_cast
  norm_num [pow_add, pow_mul]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- Original-record probability with the concrete parity equivalence. -/
noncomputable def pairParityProbability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c : ι → ℝ) (x : PairParityRecord ι) : ℝ :=
  pairRecordProb (pairParityRecordEquiv ι) a b c x

theorem pairParityProbability_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c : ι → ℝ) (x : PairParityRecord ι) :
    pairParityProbability a b c x =
      pairProductWeight a b c (fun i =>
        (pairParityDecodeTriple x.2 (x.1 i).1,
          pairParityDecodeTriple x.2 (x.1 i).2)) /
      (2 : ℝ) ^ (6 * Fintype.card ι + 2) := by
  unfold pairParityProbability pairRecordProb
  rw [pairParityRecordScale]
  rfl

theorem pairParityProbability_is_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c : ι → ℝ) (h : ∀ i, pairSpinAdmissible (a i) (b i) (c i)) :
    (∀ x, 0 ≤ pairParityProbability a b c x) ∧
      (∑ x, pairParityProbability a b c x) = 1 :=
  pairRecordProb_is_law (pairParityRecordEquiv ι) a b c h

theorem pairParityProbability_sq_dist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c u v w : ι → ℝ) :
    (∑ x : PairParityRecord ι,
      (pairParityProbability a b c x - pairParityProbability u v w x)^2) =
      pairKernelContrast a b c u v w /
        (2 : ℝ) ^ (6 * Fintype.card ι + 2) := by
  simpa only [pairParityProbability, pairParityRecordScale] using
    pairRecordProb_sq_dist (pairParityRecordEquiv ι) a b c u v w

end Qatlib.QuantumParameterGeneration
