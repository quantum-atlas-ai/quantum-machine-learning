module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.Probability
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecificLimits.Normed

/-!

# Prediction games and negligible error

A predictor for a hidden bit induces a distinguisher by comparing its answer
with the supplied challenge bit.  A distinguisher also has an exact real--ideal
prediction gap.  Turning an arbitrary distinguisher into a hard-bit predictor
requires independent prediction coins and is not asserted here.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open scoped BigOperators Topology
open Filter

noncomputable section
@[expose] public section

/-- A real-valued error is negligible when every inverse power eventually dominates it,
up to an arbitrary nonnegative constant factor. -/
def Negligible (ε : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C N : ℕ, 0 ≤ C ∧ ∀ n ≥ N,
    |ε n| ≤ (C : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k

/-- The zero error is negligible. -/
theorem negligible_zero : Negligible (fun _ => 0) := by
  intro k
  refine ⟨0, 0, le_refl 0, ?_⟩
  intro n _
  simp

/-- Negligible errors are closed under addition. -/
theorem negligible_add {ε δ : ℕ → ℝ} (hε : Negligible ε) (hδ : Negligible δ) :
    Negligible (fun n => ε n + δ n) := by
  intro k
  obtain ⟨C, N, hC, hN⟩ := hε k
  obtain ⟨D, M, hD, hM⟩ := hδ k
  refine ⟨C + D, max N M, by omega, ?_⟩
  intro n hn
  have hnN : n ≥ N := le_trans (Nat.le_max_left _ _) hn
  have hnM : n ≥ M := le_trans (Nat.le_max_right _ _) hn
  calc
    |ε n + δ n| ≤ |ε n| + |δ n| := abs_add_le _ _
    _ ≤ (C : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k + (D : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k :=
      add_le_add (hN n hnN) (hM n hnM)
    _ = ((C + D : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k := by
      push_cast
      ring

/-- Negligible errors are closed under negation. -/
theorem negligible_neg {ε : ℕ → ℝ} (hε : Negligible ε) : Negligible (fun n => -ε n) := by
  intro k
  obtain ⟨C, N, hC, hN⟩ := hε k
  refine ⟨C, N, hC, ?_⟩
  intro n hn
  simpa using hN n hn

/-- Four negligible coordinate errors have negligible sum. -/
theorem negligible_sum_four {ε₀ ε₁ ε₂ ε₃ : ℕ → ℝ}
    (h₀ : Negligible ε₀) (h₁ : Negligible ε₁) (h₂ : Negligible ε₂) (h₃ : Negligible ε₃) :
    Negligible (fun n => ε₀ n + ε₁ n + ε₂ n + ε₃ n) :=
  negligible_add (negligible_add (negligible_add h₀ h₁) h₂) h₃

/-- An error dominated in absolute value by a negligible error is negligible. -/
theorem negligible_of_abs_le {ε δ : ℕ → ℝ} (hε : Negligible ε)
    (hδ : ∀ n, |δ n| ≤ |ε n|) : Negligible δ := by
  intro k
  obtain ⟨C, N, hC, hN⟩ := hε k
  exact ⟨C, N, hC, fun n hn => (hδ n).trans (hN n hn)⟩

/-- A nonnegative constant multiple of a negligible error is negligible. -/
theorem negligible_nat_mul {ε : ℕ → ℝ} (c : ℕ) (hε : Negligible ε) :
    Negligible (fun n => (c : ℝ) * ε n) := by
  intro k
  obtain ⟨C, N, hC, hN⟩ := hε k
  refine ⟨c * C, N, by omega, ?_⟩
  intro n hn
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg c)]
  calc
    (c : ℝ) * |ε n| ≤ (c : ℝ) * ((C : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left (hN n hn) (Nat.cast_nonneg c)
    _ = ((c * C : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k := by
      push_cast
      ring

/-- Multiplication by the security parameter preserves negligibility. -/
theorem negligible_natCast_mul {ε : ℕ → ℝ} (hε : Negligible ε) :
    Negligible (fun n => (n : ℝ) * ε n) := by
  intro k
  obtain ⟨C, N, hC, hN⟩ := hε (k + 1)
  refine ⟨C, N, hC, ?_⟩
  intro n hn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    (n : ℝ) * |ε n| ≤ ((n + 1 : ℕ) : ℝ) * |ε n| := by
      gcongr
      exact_mod_cast Nat.le_succ n
    _ ≤ ((n + 1 : ℕ) : ℝ) * ((C : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (k + 1)) :=
      mul_le_mul_of_nonneg_left (hN n hn) hpos.le
    _ = (C : ℝ) / ((n + 1 : ℕ) : ℝ) ^ k := by
      rw [pow_succ]
      field_simp

/-- The error `2^(-n)` is negligible. -/
theorem negligible_one_div_two_pow : Negligible (fun n => (1 / (2 : ℝ)) ^ n) := by
  intro k
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k
    (r := (1 / (2 : ℝ))) (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 1 zero_lt_one)
  refine ⟨2, N, by omega, ?_⟩
  intro n hn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ k := by positivity
  have hlt : (((n + 1 : ℕ) : ℝ) ^ k) * (1 / (2 : ℝ)) ^ (n + 1) < 1 :=
    hN (n + 1) (Nat.le_trans hn (Nat.le_succ n))
  rw [abs_of_pos (by positivity), le_div_iff₀ hpos]
  calc
    (1 / (2 : ℝ)) ^ n * ((n + 1 : ℕ) : ℝ) ^ k =
        2 * (((n + 1 : ℕ) : ℝ) ^ k * (1 / (2 : ℝ)) ^ (n + 1)) := by
      rw [pow_succ]
      ring
    _ ≤ ((2 : ℕ) : ℝ) := by
      norm_num only [Nat.cast_ofNat]
      linarith

/-- Polynomially many amplified decoding errors still have negligible total mass. -/
theorem negligible_linear_decoding_error :
    Negligible (fun n => (32 * n : ℕ) * (1 / (2 : ℝ)) ^ n) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
    (negligible_nat_mul 32 (negligible_natCast_mul negligible_one_div_two_pow))

/-- The exponentially smaller error at schedule `8*n` is also negligible. -/
theorem negligible_eight_n_error : Negligible (fun n => (1 / (2 : ℝ)) ^ (8 * n)) := by
  apply negligible_of_abs_le negligible_one_div_two_pow
  intro n
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [pow_succ]) n

/-- The error `(3/4)^n` is negligible. -/
theorem negligible_three_div_four_pow : Negligible (fun n => (3 / (4 : ℝ)) ^ n) := by
  intro k
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k
    (r := (3 / (4 : ℝ))) (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 1 zero_lt_one)
  refine ⟨4, N, by omega, ?_⟩
  intro n hn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ k := by positivity
  have hlt : (((n + 1 : ℕ) : ℝ) ^ k) * (3 / (4 : ℝ)) ^ (n + 1) < 1 :=
    hN (n + 1) (Nat.le_trans hn (Nat.le_succ n))
  rw [abs_of_pos (by positivity), le_div_iff₀ hpos]
  calc
    (3 / (4 : ℝ)) ^ n * ((n + 1 : ℕ) : ℝ) ^ k =
        (4 / 3) * (((n + 1 : ℕ) : ℝ) ^ k * (3 / (4 : ℝ)) ^ (n + 1)) := by
      rw [pow_succ]
      ring
    _ ≤ ((4 : ℕ) : ℝ) := by
      norm_num only [Nat.cast_ofNat]
      nlinarith

/-- The exponentially smaller three-quarter error at schedule `8*n` is negligible. -/
theorem negligible_three_div_four_eight_n_error :
    Negligible (fun n => (3 / (4 : ℝ)) ^ (8 * n)) := by
  apply negligible_of_abs_le negligible_three_div_four_pow
  intro n
  rw [abs_of_pos (by positivity), abs_of_pos (by positivity), pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by norm_num [pow_succ]) n

/-- The proposed `8*n` training schedule has negligible missing-head and decoding error. -/
theorem negligible_training_error : Negligible
    (fun n => (1 / (2 : ℝ)) ^ (8 * n) + (32 * n : ℕ) * (1 / (2 : ℝ)) ^ n) :=
  negligible_add negligible_eight_n_error negligible_linear_decoding_error

/-- A proposition holds on an unbounded set of sizes. -/
def InfinitelyOften (P : ℕ → Prop) : Prop := ∀ N, ∃ n ≥ N, P n

/-- An advantage bound occurs inverse-polynomially often. -/
def InversePolynomialOften (ε : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, InfinitelyOften (fun n => ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k ≤ ε n)

/-- A nonnegative advantage that occurs inverse-polynomially often is not negligible. -/
theorem not_negligible_of_inversePolynomialOften {ε : ℕ → ℝ}
    (hnonneg : ∀ n, 0 ≤ ε n) (h : InversePolynomialOften ε) : ¬ Negligible ε := by
  intro hneg
  obtain ⟨k, hk⟩ := h
  obtain ⟨C, N, hC, hbound⟩ := hneg (k + 1)
  obtain ⟨n, hn, hlarge⟩ := hk (max N (C + 1))
  have hnN : n ≥ N := le_trans (Nat.le_max_left _ _) hn
  have hnC : C < n + 1 := by
    have := le_trans (Nat.le_max_right N (C + 1)) hn
    omega
  have hupper := hbound n hnN
  rw [abs_of_nonneg (hnonneg n)] at hupper
  have hchain := hlarge.trans hupper
  have hxpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hpowpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (k + 1) := pow_pos hxpos _
  have hid : (1 / ((n + 1 : ℕ) : ℝ)) ^ k =
      ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (k + 1) := by
    rw [div_pow, one_pow, pow_succ]
    field_simp [ne_of_gt hxpos]
  rw [hid] at hchain
  have hxle := (div_le_div_iff_of_pos_right hpowpos).mp hchain
  have hxgt : (C : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hnC
  linarith

/-- Average-case hardness of an advantage rules out inverse-polynomially large
advantages on infinitely many sizes.  For a Boolean predictor this argument is
the excess over its random-guessing baseline, not the raw success probability. -/
def AverageCaseHard (advantage : ℕ → ℝ) : Prop := ¬ InversePolynomialOften advantage

/-- The two bits of a challenge law have equal mass at every raw input. -/
def FairChallenge {Atom : Type*} [Fintype Atom] (μ : FinDist (Atom × Bool)) : Prop :=
  ∀ a, μ.prob (a, false) = μ.prob (a, true)

/-- In a real challenge law the supplied bit is the hidden bit whenever the point has mass. -/
def RealChallenge {Atom : Type*} [Fintype Atom] (μ : FinDist (Atom × Bool))
    (hidden : Atom → Bool) : Prop :=
  ∀ a b, μ.prob (a, b) ≠ 0 → hidden a = b

/-- Two challenge laws have the same probability for every raw-input fiber. -/
def SameRawMarginal {Atom : Type*} [Fintype Atom]
    (real ideal : FinDist (Atom × Bool)) : Prop :=
  ∀ a, (∑ b, real.prob (a, b)) = ∑ b, ideal.prob (a, b)

/-- A real challenge assigns no mass to a bit different from its hidden bit. -/
theorem RealChallenge.prob_eq_zero_of_ne {Atom : Type*} [Fintype Atom]
    {real : FinDist (Atom × Bool)} {hidden : Atom → Bool}
    (hreal : RealChallenge real hidden) {a : Atom} {b : Bool} (hb : b ≠ hidden a) :
    real.prob (a, b) = 0 := by
  by_contra hnonzero
  exact hb (hreal a b hnonzero).symm

/-- The distinguisher induced by a predictor compares its output with the supplied bit. -/
@[nolint unusedArguments]
def predictionEvent {Atom : Type*} [Fintype Atom] (predict : Atom → Bool) :
    Atom × Bool → Prop := fun x => predict x.1 = x.2

/-- Boolean prediction agreement is decidable for every predictor. -/
instance predictionEventDecidable {Atom : Type*} [Fintype Atom] (predict : Atom → Bool) :
    DecidablePred (predictionEvent predict) :=
  fun x => inferInstanceAs (Decidable (predict x.1 = x.2))

/-- Acceptance selects the supplied bit and rejection selects its complement. -/
@[nolint unusedArguments]
def distinguisherPredictor {Atom : Type*} [Fintype Atom]
    (D : Atom × Bool → Bool) (x : Atom × Bool) : Bool :=
  if D x then x.2 else !x.2

/-- Event probabilities depend only on points of nonzero mass. -/
theorem eventMass_congr_of_support {Ω : Type*} [Fintype Ω]
    (μ : FinDist Ω) (E F : Ω → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ x, μ.prob x ≠ 0 → (E x ↔ F x)) : eventMass μ E = eventMass μ F := by
  classical
  simp only [eventMass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hE : E x <;> by_cases hF : F x
  · simp [hE, hF]
  · have hz : μ.prob x = 0 := by
      by_contra hz
      exact hF ((h x hz).mp hE)
    simp [hE, hF, hz]
  · have hz : μ.prob x = 0 := by
      by_contra hz
      exact hE ((h x hz).mpr hF)
    simp [hE, hF, hz]
  · simp [hE, hF]

/-- A predictor that sees only the raw input succeeds with probability one half on a fair
independent challenge bit. -/
theorem fair_predictionEvent {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist (Atom × Bool)) (fair : FairChallenge μ) (predict : Atom → Bool) :
    eventMass μ (predictionEvent predict) = 1 / 2 := by
  classical
  have hfiber (a : Atom) :
      (∑ b : Bool, μ.prob (a, b) * (if predict a = b then (1 : ℝ) else 0)) =
        μ.prob (a, true) := by
    cases hp : predict a <;> simp [fair a]
  have htotal : (∑ a, μ.prob (a, true)) + (∑ a, μ.prob (a, true)) = 1 := by
    calc
      (∑ a, μ.prob (a, true)) + (∑ a, μ.prob (a, true)) =
          ∑ a, (μ.prob (a, true) + μ.prob (a, true)) := by rw [Finset.sum_add_distrib]
      _ = ∑ a, (μ.prob (a, true) + μ.prob (a, false)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [fair a]
      _ = ∑ a, ∑ b : Bool, μ.prob (a, b) := by simp [add_comm]
      _ = ∑ x : Atom × Bool, μ.prob x := by rw [Fintype.sum_prod_type]
      _ = 1 := μ.sum_one
  rw [eventMass_eq_expect_indicator, FinDist.expect, Fintype.sum_prod_type]
  change (∑ a, ∑ b : Bool, μ.prob (a, b) * (if predict a = b then (1 : ℝ) else 0)) = 1 / 2
  rw [show (∑ a, ∑ b : Bool, μ.prob (a, b) * (if predict a = b then (1 : ℝ) else 0)) =
      ∑ a, μ.prob (a, true) from by
    apply Finset.sum_congr rfl
    intro a _
    exact hfiber a]
  linarith

/-- The induced real and ideal acceptance gap is exactly the real prediction advantage. -/
theorem prediction_gap_eq_advantage {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (real ideal : FinDist (Atom × Bool)) (hidden predict : Atom → Bool)
    (hreal : RealChallenge real hidden) (fair : FairChallenge ideal) :
    eventMass real (predictionEvent predict) - eventMass ideal (predictionEvent predict) =
      eventMass real (fun x => predict x.1 = hidden x.1) - 1 / 2 := by
  classical
  rw [fair_predictionEvent ideal fair]
  congr 1
  apply eventMass_congr_of_support
  intro x hx
  constructor
  · intro h
    change predict x.1 = x.2 at h
    exact h.trans (hreal x.1 x.2 hx).symm
  · intro h
    change predict x.1 = x.2
    exact h.trans (hreal x.1 x.2 hx)

/-- In each raw-input fiber, acceptance equals correct prediction of the real hidden bit
and correct prediction of the ideal supplied bit. -/
@[nolint unusedArguments]
theorem distinguisher_gap_fiber {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (real ideal : FinDist (Atom × Bool)) (hidden : Atom → Bool)
    (D : Atom × Bool → Bool) (hreal : RealChallenge real hidden) (a : Atom) :
    (∑ b, real.prob (a, b) * (if D (a, b) then (1 : ℝ) else 0)) -
        (∑ b, ideal.prob (a, b) * (if D (a, b) then (1 : ℝ) else 0)) =
      (∑ b, real.prob (a, b) *
        (if distinguisherPredictor D (a, b) = hidden a then (1 : ℝ) else 0)) -
        ∑ b, ideal.prob (a, b) *
          (if distinguisherPredictor D (a, b) = b then (1 : ℝ) else 0) := by
  classical
  have hcorrect (b : Bool) :
      (if D (a, b) then (1 : ℝ) else 0) =
        (if distinguisherPredictor D (a, b) = b then (1 : ℝ) else 0) := by
    cases hD : D (a, b) <;> cases b <;> simp [hD, distinguisherPredictor]
  have hone (b : Bool) :
      real.prob (a, b) * (if D (a, b) then (1 : ℝ) else 0) =
        real.prob (a, b) *
          (if distinguisherPredictor D (a, b) = hidden a then (1 : ℝ) else 0) := by
    by_cases hz : real.prob (a, b) = 0
    · simp [hz]
    · have hh := hreal a b hz
      cases hD : D (a, b) <;> cases b <;> simp [hD, hh, distinguisherPredictor]
  have hrealSum :
      (∑ b, real.prob (a, b) * (if D (a, b) then (1 : ℝ) else 0)) =
        ∑ b, real.prob (a, b) *
          (if distinguisherPredictor D (a, b) = hidden a then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro b _
    exact hone b
  have hidealSum :
      (∑ b, ideal.prob (a, b) * (if D (a, b) then (1 : ℝ) else 0)) =
        ∑ b, ideal.prob (a, b) *
          (if distinguisherPredictor D (a, b) = b then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro b _
    rw [hcorrect b]
  rw [hrealSum, hidealSum]

/-- A distinguisher's acceptance gap is the gap between real hidden-bit correctness
and ideal supplied-bit correctness. -/
theorem distinguisher_gap_eq_prediction_gap {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (real ideal : FinDist (Atom × Bool)) (hidden : Atom → Bool)
    (D : Atom × Bool → Bool) (hreal : RealChallenge real hidden) :
    eventMass real (fun x => D x = true) - eventMass ideal (fun x => D x = true) =
      eventMass real (fun x => distinguisherPredictor D x = hidden x.1) -
        eventMass ideal (fun x => distinguisherPredictor D x = x.2) := by
  classical
  simp only [eventMass_eq_expect_indicator, FinDist.expect, Fintype.sum_prod_type]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact distinguisher_gap_fiber real ideal hidden D hreal a

/-- The fair law on one Boolean challenge bit. -/
def fairBit : FinDist Bool where
  prob _ := 1 / 2
  nonneg _ := by norm_num
  sum_one := by norm_num [Fintype.sum_bool]

/-- The challenge law that deterministically pairs an input with its hidden bit. -/
@[nolint unusedArguments]
def realBitLaw {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) : FinDist (Atom × Bool) where
  prob x := μ.prob x.1 * (if hidden x.1 = x.2 then (1 : ℝ) else 0)
  nonneg x := mul_nonneg (μ.nonneg _) (by split <;> norm_num)
  sum_one := by
    rw [show (∑ x : Atom × Bool, μ.prob x.1 * (if hidden x.1 = x.2 then (1 : ℝ) else 0)) =
        ∑ a, ∑ b : Bool, μ.prob a * (if hidden a = b then (1 : ℝ) else 0) from
      Fintype.sum_prod_type _]
    calc
      (∑ a, ∑ b : Bool, μ.prob a * (if hidden a = b then (1 : ℝ) else 0)) =
          ∑ a, μ.prob a := by
        apply Finset.sum_congr rfl
        intro a _
        cases hidden a <;> simp
      _ = 1 := μ.sum_one

/-- The fair independent-bit law with the same raw marginal as a real challenge. -/
@[nolint unusedArguments]
def idealBitLaw {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) : FinDist (Atom × Bool) :=
  FinDist.independentPair μ fairBit

/-- The deterministic challenge law is the pushforward that attaches each input's hidden bit. -/
theorem realBitLaw_eq_pushforward {Atom : Type} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) :
    realBitLaw μ hidden = pushforward μ (fun a => (a, hidden a)) := by
  apply FinDist.ext
  rintro ⟨a, b⟩
  rw [pushforward_prob]
  simp only [realBitLaw, Prod.mk.injEq]
  by_cases h : hidden a = b
  · rw [Finset.sum_eq_single a]
    · simp [h]
    · intro x _ hx
      simp [hx]
    · simp
  · simp only [h, ite_false, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : x = a
    · subst x
      simp [h]
    · simp [hx]

/-- The real challenge has exactly the deterministic hidden bit at every positive-mass point. -/
theorem realBitLaw_real {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) : RealChallenge (realBitLaw μ hidden) hidden := by
  intro a b hab
  by_cases h : hidden a = b
  · exact h
  · simp [realBitLaw, h] at hab

/-- The independent challenge is fair on every raw-input fiber. -/
theorem idealBitLaw_fair {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) : FairChallenge (idealBitLaw μ) := by
  intro a
  simp [idealBitLaw, FinDist.independentPair_prob, fairBit]

/-- Deterministic and independent-bit challenges have the same raw-input marginal. -/
theorem realBitLaw_sameRawMarginal {Atom : Type*} [Fintype Atom] [DecidableEq Atom]
    (μ : FinDist Atom) (hidden : Atom → Bool) :
    SameRawMarginal (realBitLaw μ hidden) (idealBitLaw μ) := by
  intro a
  cases hidden a <;>
    simp [realBitLaw, idealBitLaw, FinDist.independentPair_prob, fairBit] <;>
    ring

end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
