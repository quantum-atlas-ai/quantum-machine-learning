module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.ClassicalModel

/-!

# Independent-coin distinguisher-to-predictor reduction

A distinguisher receives a raw input and a supplied challenge bit.  Its fresh
prediction coin is sampled independently of that bit.  On acceptance it predicts
the coin, and on rejection it predicts the complementary bit.  For the canonical
real and independent-challenge laws, the real prediction excess over one half is
exactly the signed acceptance gap.  The complement construction also applies to
an encoded uniform tape machine with independent budgeted coins.  These results
are not the Blum--Micali theorem and do not supply canonical group encodings.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open scoped BigOperators

noncomputable section
@[expose] public section

/-- Append one independent fair prediction coin to a challenge draw. -/
@[nolint unusedArguments]
def challengeCoinLaw {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist (Atom × Bool)) : FinDist ((Atom × Bool) × Bool) :=
  FinDist.independentPair μ fairBit

/-- On acceptance predict the independent coin; otherwise predict its complement. -/
@[nolint unusedArguments]
def coinPredictor {Atom : Type*} [Fintype Atom]
    (D : Atom × Bool → Bool) (a : Atom) (coin : Bool) : Bool :=
  if D (a, coin) then coin else !coin

/-- The randomized predictor agrees with the challenge bit supplied to the distinguisher. -/
def coinPredictionEvent {Atom : Type*} [Fintype Atom]
    (D : Atom × Bool → Bool) : (Atom × Bool) × Bool → Prop :=
  fun draw => coinPredictor D draw.1.1 draw.2 = draw.1.2

/-- Boolean agreement of the independent-coin predictor is decidable. -/
instance coinPredictionEventDecidable {Atom : Type*} [Fintype Atom]
    (D : Atom × Bool → Bool) : DecidablePred (coinPredictionEvent D) :=
  fun draw => inferInstanceAs (Decidable
    (coinPredictor D draw.1.1 draw.2 = draw.1.2))

/-- On an ideal challenge, the independent-coin predictor succeeds with probability one half. -/
theorem ideal_coinPredictionEvent {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (D : Atom × Bool → Bool) :
    eventMass (challengeCoinLaw (idealBitLaw μ)) (coinPredictionEvent D) = 1 / 2 := by
  have hfiber (a : Atom) (coin : Bool) :
      (∑ b : Bool, (challengeCoinLaw (idealBitLaw μ)).prob ((a, b), coin) *
        (if coinPredictionEvent D ((a, b), coin) then (1 : ℝ) else 0)) = μ.prob a / 4 := by
    cases hp : coinPredictor D a coin <;>
      simp [challengeCoinLaw, idealBitLaw, fairBit, FinDist.independentPair_prob,
        coinPredictionEvent, hp] <;> ring
  rw [eventMass_eq_expect_indicator, FinDist.expect,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  have hsum : (∑ a : Atom, ∑ b : Bool, ∑ coin : Bool,
      (challengeCoinLaw (idealBitLaw μ)).prob ((a, b), coin) *
        (if coinPredictionEvent D ((a, b), coin) then (1 : ℝ) else 0)) =
      ∑ a : Atom, μ.prob a / 2 := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    simp only [hfiber]
    rw [Fintype.sum_bool]
    ring
  rw [hsum, ← Finset.sum_div, μ.sum_one]

/-- In each raw-input fiber, correctness plus ideal acceptance is real acceptance plus
one half of the raw-input mass. -/
theorem coinPrediction_fiber {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) (D : Atom × Bool → Bool) (a : Atom) :
    (∑ b : Bool, ∑ coin : Bool,
        (challengeCoinLaw (realBitLaw μ hidden)).prob ((a, b), coin) *
          (if coinPredictionEvent D ((a, b), coin) then (1 : ℝ) else 0)) +
      (∑ b : Bool, (idealBitLaw μ).prob (a, b) *
        (if D (a, b) then (1 : ℝ) else 0)) =
    (∑ b : Bool, (realBitLaw μ hidden).prob (a, b) *
        (if D (a, b) then (1 : ℝ) else 0)) + μ.prob a / 2 := by
  cases hh : hidden a <;>
    cases hfalse : D (a, false) <;> cases htrue : D (a, true) <;>
    simp [challengeCoinLaw, realBitLaw, idealBitLaw, fairBit,
      FinDist.independentPair_prob, coinPredictionEvent, coinPredictor,
      hh, hfalse, htrue] <;> ring

/-- The real independent-coin prediction excess is exactly the signed acceptance gap.
The ideal prediction probability is one half by `ideal_coinPredictionEvent`. -/
theorem coinPrediction_excess_eq_gap {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) (D : Atom × Bool → Bool) :
    eventMass (challengeCoinLaw (realBitLaw μ hidden)) (coinPredictionEvent D) - 1 / 2 =
      eventMass (realBitLaw μ hidden) (fun x => D x = true) -
        eventMass (idealBitLaw μ) (fun x => D x = true) := by
  have hsum : (∑ a : Atom,
      ((∑ b : Bool, ∑ coin : Bool,
          (challengeCoinLaw (realBitLaw μ hidden)).prob ((a, b), coin) *
            (if coinPredictionEvent D ((a, b), coin) then (1 : ℝ) else 0)) +
        (∑ b : Bool, (idealBitLaw μ).prob (a, b) *
          (if D (a, b) then (1 : ℝ) else 0)))) =
      ∑ a : Atom,
      ((∑ b : Bool, (realBitLaw μ hidden).prob (a, b) *
          (if D (a, b) then (1 : ℝ) else 0)) + μ.prob a / 2) := by
    apply Finset.sum_congr rfl
    intro a _
    exact coinPrediction_fiber μ hidden D a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, μ.sum_one] at hsum
  simp only [eventMass_eq_expect_indicator, FinDist.expect, Fintype.sum_prod_type]
  linarith

/-- A fixed external coin length turns an encoded uniform tape machine into a randomized
Boolean distinguisher table. -/
def randomizedTapeTable {Atom : Type*} (A : UniformRandomizedTape)
    (encode : Atom × Bool → List Bool) {m : ℕ}
    (hm : ∀ x, A.budget (encode x) = m) :
    (Atom × (Fin m → Bool)) × Bool → Bool :=
  fun draw => A.decisionWithBudget (encode (draw.1.1, draw.2)) (hm _) draw.1.2

/-- Complementing the underlying uniform machine complements its randomized distinguisher table. -/
theorem randomizedTapeTable_complement {Atom : Type*} (A : UniformRandomizedTape)
    (encode : Atom × Bool → List Bool) {m : ℕ}
    (hm : ∀ x, A.budget (encode x) = m)
    (hm' : ∀ x, A.complement.budget (encode x) = m)
    (draw : (Atom × (Fin m → Bool)) × Bool) :
    randomizedTapeTable A.complement encode hm' draw = !randomizedTapeTable A encode hm draw := by
  exact A.complement_decisionWithBudget (encode (draw.1.1, draw.2)) (hm _) (hm' _) draw.1.2

/-- Either a uniform tape distinguisher or its complement turns the absolute acceptance gap
into independent-coin prediction excess.  Its tape coins are independent of the raw input,
the hidden bit, and the fresh prediction coin. -/
theorem exists_tapeCoinPrediction_excess_abs_gap {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) (A : UniformRandomizedTape)
    (encode : Atom × Bool → List Bool) {m : ℕ} (hm : ∀ x, A.budget (encode x) = m) :
    ∃ (B : UniformRandomizedTape) (hB : ∀ x, B.budget (encode x) = m),
      eventMass (challengeCoinLaw (realBitLaw
        (μ.independentPair (independentBlock fairBit m)) (fun x => hidden x.1)))
        (coinPredictionEvent (randomizedTapeTable B encode hB)) - 1 / 2 =
      |eventMass (realBitLaw (μ.independentPair (independentBlock fairBit m))
          (fun x => hidden x.1)) (fun x => randomizedTapeTable A encode hm x = true) -
        eventMass (idealBitLaw (μ.independentPair (independentBlock fairBit m)))
          (fun x => randomizedTapeTable A encode hm x = true)| := by
  let realLaw := realBitLaw (μ.independentPair (independentBlock fairBit m)) (fun x => hidden x.1)
  let idealLaw := idealBitLaw (μ.independentPair (independentBlock fairBit m))
  by_cases h : 0 ≤ eventMass realLaw (fun x => randomizedTapeTable A encode hm x = true) -
    eventMass idealLaw (fun x => randomizedTapeTable A encode hm x = true)
  · refine ⟨A, hm, ?_⟩
    rw [abs_of_nonneg h]
    exact coinPrediction_excess_eq_gap _ _ _
  · have hm' : ∀ x, A.complement.budget (encode x) = m := hm
    refine ⟨A.complement, hm', ?_⟩
    have hneg : eventMass realLaw (fun x => randomizedTapeTable A encode hm x = true) -
        eventMass idealLaw (fun x => randomizedTapeTable A encode hm x = true) < 0 := lt_of_not_ge h
    rw [abs_of_neg hneg]
    have hnot (x : (Atom × (Fin m → Bool)) × Bool) :
        (randomizedTapeTable A.complement encode hm' x = true) ↔
          ¬ randomizedTapeTable A encode hm x = true := by
      rw [randomizedTapeTable_complement A encode hm hm']
      cases randomizedTapeTable A encode hm x <;> decide
    have hreal : eventMass realLaw
        (fun x => randomizedTapeTable A.complement encode hm' x = true) =
        1 - eventMass realLaw (fun x => randomizedTapeTable A encode hm x = true) := by
      calc
        eventMass realLaw (fun x => randomizedTapeTable A.complement encode hm' x = true) =
            eventMass realLaw (fun x => ¬ randomizedTapeTable A encode hm x = true) :=
          eventMass_congr _ _ _ hnot
        _ = 1 - eventMass realLaw (fun x => randomizedTapeTable A encode hm x = true) :=
          eventMass_not _ _
    have hideal : eventMass idealLaw
        (fun x => randomizedTapeTable A.complement encode hm' x = true) =
        1 - eventMass idealLaw (fun x => randomizedTapeTable A encode hm x = true) := by
      calc
        eventMass idealLaw (fun x => randomizedTapeTable A.complement encode hm' x = true) =
            eventMass idealLaw (fun x => ¬ randomizedTapeTable A encode hm x = true) :=
          eventMass_congr _ _ _ hnot
        _ = 1 - eventMass idealLaw (fun x => randomizedTapeTable A encode hm x = true) :=
          eventMass_not _ _
    have hc := coinPrediction_excess_eq_gap
      (μ.independentPair (independentBlock fairBit m)) (fun x => hidden x.1)
      (randomizedTapeTable A.complement encode hm')
    simp only [realLaw] at hreal
    simp only [idealLaw] at hideal
    rw [hreal, hideal] at hc
    calc
      eventMass (challengeCoinLaw (realBitLaw
          (μ.independentPair (independentBlock fairBit m)) (fun x => hidden x.1)))
          (coinPredictionEvent (randomizedTapeTable A.complement encode hm')) - 1 / 2 =
          (1 - eventMass realLaw (fun x => randomizedTapeTable A encode hm x = true)) -
            (1 - eventMass idealLaw (fun x => randomizedTapeTable A encode hm x = true)) := hc
      _ = -(eventMass realLaw (fun x => randomizedTapeTable A encode hm x = true) -
          eventMass idealLaw (fun x => randomizedTapeTable A encode hm x = true)) := by ring

/-- Either the original distinguisher or its complement turns the absolute acceptance gap
into exactly the same nonnegative independent-coin prediction excess. -/
theorem exists_coinPrediction_excess_abs_gap {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) (D : Atom × Bool → Bool) :
    ∃ E : Atom × Bool → Bool,
      eventMass (challengeCoinLaw (realBitLaw μ hidden)) (coinPredictionEvent E) - 1 / 2 =
        |eventMass (realBitLaw μ hidden) (fun x => D x = true) -
          eventMass (idealBitLaw μ) (fun x => D x = true)| := by
  by_cases h : 0 ≤ eventMass (realBitLaw μ hidden) (fun x => D x = true) -
    eventMass (idealBitLaw μ) (fun x => D x = true)
  · refine ⟨D, ?_⟩
    rw [abs_of_nonneg h]
    exact coinPrediction_excess_eq_gap μ hidden D
  · refine ⟨fun x => !D x, ?_⟩
    have hneg : eventMass (realBitLaw μ hidden) (fun x => D x = true) -
        eventMass (idealBitLaw μ) (fun x => D x = true) < 0 := lt_of_not_ge h
    rw [abs_of_neg hneg]
    have hnot (x : Atom × Bool) : ((!D x) = true) ↔ ¬ D x = true := by
      cases D x <;> decide
    have hreal : eventMass (realBitLaw μ hidden) (fun x => (!D x) = true) =
        1 - eventMass (realBitLaw μ hidden) (fun x => D x = true) := by
      calc
        eventMass (realBitLaw μ hidden) (fun x => (!D x) = true) =
            eventMass (realBitLaw μ hidden) (fun x => ¬ D x = true) :=
          eventMass_congr _ _ _ hnot
        _ = 1 - eventMass (realBitLaw μ hidden) (fun x => D x = true) :=
          eventMass_not _ _
    have hideal : eventMass (idealBitLaw μ) (fun x => (!D x) = true) =
        1 - eventMass (idealBitLaw μ) (fun x => D x = true) := by
      calc
        eventMass (idealBitLaw μ) (fun x => (!D x) = true) =
            eventMass (idealBitLaw μ) (fun x => ¬ D x = true) :=
          eventMass_congr _ _ _ hnot
        _ = 1 - eventMass (idealBitLaw μ) (fun x => D x = true) :=
          eventMass_not _ _
    have hc := coinPrediction_excess_eq_gap μ hidden (fun x => !D x)
    rw [hreal, hideal] at hc
    calc
      eventMass (challengeCoinLaw (realBitLaw μ hidden))
          (coinPredictionEvent (fun x => !D x)) - 1 / 2 =
          (1 - eventMass (realBitLaw μ hidden) (fun x => D x = true)) -
            (1 - eventMass (idealBitLaw μ) (fun x => D x = true)) := hc
      _ = -(eventMass (realBitLaw μ hidden) (fun x => D x = true) -
          eventMass (idealBitLaw μ) (fun x => D x = true)) := by ring

end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
