module

public import QuantumMachineLearning.Papers.MassiveData26.Model
import Mathlib.Tactic.Ring

/-!

# Transcript accounting for the NOPE simulation

Equations (462) and (466)–(468) of arXiv:2604.07639v2 bound two
different losses in the adaptive simulation. The observable learner state
and the partition cell are sampled in alternating order. Each conditional
law may depend on the complete preceding transcript.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)

noncomputable section
@[expose] public section

/-- The two conditional draws at each completed simulation round. -/
inductive SimulationRounds (X J : Type) [Fintype X] [Fintype J] : ℕ → Type
  | done : SimulationRounds X J 0
  | round {r : ℕ} (message : FinDist X) (cell : X → FinDist J)
      (next : X → J → SimulationRounds X J r) : SimulationRounds X J (r + 1)

/-- The full record of learner states and partition cells. The fixed
length allows a halted simulator to continue with deterministic padding. -/
def SimulationTrace (X J : Type) : ℕ → Type
  | 0 => PUnit
  | r + 1 => X × J × SimulationTrace X J r

instance {X J : Type} [Fintype X] [Fintype J] (r : ℕ) :
    Fintype (SimulationTrace X J r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ r ih =>
    let _ : Fintype (SimulationTrace X J r) := ih
    exact inferInstanceAs (Fintype (X × J × SimulationTrace X J r))

namespace SimulationRounds

variable {X J : Type} [Fintype X] [Fintype J]

/-- Product of the observed learner-state probabilities along a record. -/
def messageMass : {r : ℕ} → SimulationRounds X J r → SimulationTrace X J r → ℝ
  | _, .done, _ => 1
  | _, .round p _ next, (x, j, w) => p.prob x * messageMass (next x j) w

/-- Product of the partition-selection probabilities along a record. -/
def cellMass : {r : ℕ} → SimulationRounds X J r → SimulationTrace X J r → ℝ
  | _, .done, _ => 1
  | _, .round _ q next, (x, j, w) => (q x).prob j * cellMass (next x j) w

/-- Products of partition-selection probabilities are nonnegative. -/
theorem cellMass_nonneg {r : ℕ} (P : SimulationRounds X J r) (w : SimulationTrace X J r) :
    0 ≤ P.cellMass w := by
  induction P with
  | done => exact zero_le_one
  | round p q next ih =>
    obtain ⟨x,j,w⟩ := w
    exact mul_nonneg ((q x).nonneg j) (ih x j w)

/-- Summing only the cell mass gives one for each possible sequence of
learner states, even for histories with dependent cell choices. -/
theorem sum_cellMass {r : ℕ} (P : SimulationRounds X J r) :
    ∑ w : SimulationTrace X J r, P.cellMass w = (Fintype.card X : ℝ) ^ r := by
  induction P with
  | done =>
    change (∑ w : PUnit, (1 : ℝ)) = _
    simp
  | @round r p q next ih =>
    change (∑ w : X × J × SimulationTrace X J r, (q w.1).prob w.2.1 *
      (next w.1 w.2.1).cellMass w.2.2) = _
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ih,
      ← Finset.sum_mul, (q _).sum_one, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, pow_succ, mul_comm]

/-- Products of learner-state probabilities are nonnegative. -/
theorem messageMass_nonneg {r : ℕ} (P : SimulationRounds X J r) (w : SimulationTrace X J r) :
    0 ≤ P.messageMass w := by
  induction P with
  | done => exact zero_le_one
  | round p q next ih =>
    obtain ⟨x,j,w⟩ := w
    exact mul_nonneg (p.nonneg x) (ih x j w)

/-- The total mass of the paired product is one. -/
theorem total_mass {r : ℕ} (P : SimulationRounds X J r) :
    ∑ w, P.messageMass w * P.cellMass w = 1 := by
  induction P with
  | done =>
    change (∑ w : PUnit, (1 : ℝ) * 1) = 1
    simp
  | @round r p q next ih =>
    change (∑ w : X × J × SimulationTrace X J r,
      (p.prob w.1 * (next w.1 w.2.1).messageMass w.2.2) *
      ((q w.1).prob w.2.1 * (next w.1 w.2.1).cellMass w.2.2)) = _
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ x, p.prob x * ∑ j, (q x).prob j *
          ∑ w, (next x j).messageMass w * (next x j).cellMass w := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun w _ => by ring)))
      _ = _ := by simp only [ih, mul_one, (q _).sum_one, p.sum_one]

/-- The law of the complete record under the alternating conditional draws. -/
def law {r : ℕ} (P : SimulationRounds X J r) : FinDist (SimulationTrace X J r) where
  prob w := P.messageMass w * P.cellMass w
  nonneg w := mul_nonneg (P.messageMass_nonneg w) (P.cellMass_nonneg w)
  sum_one := total_mass P

/-- Equation (462). An adaptive record whose learner-state probabilities
have product less than `a` has probability at most `a * |X|^r`. -/
theorem low_message_mass {r : ℕ} (P : SimulationRounds X J r) (a : ℝ) (ha : 0 ≤ a) :
    eventMass P.law (fun w => P.messageMass w < a) ≤ a * (Fintype.card X : ℝ) ^ r := by
  classical
  calc
    _ ≤ ∑ w : SimulationTrace X J r, a * P.cellMass w := by
      rw [eventMass, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro w _
      split
      · rename_i hw
        rw [law]
        exact mul_le_mul_of_nonneg_right hw.le (P.cellMass_nonneg w)
      · exact mul_nonneg ha (P.cellMass_nonneg w)
    _ = _ := by rw [← Finset.mul_sum, sum_cellMass]

/-- For `S` bits of memory, the low-probability learner-state records
in Equation (462) have total probability at most `2^(-b)`. -/
theorem memory_surprisal_tail {r S : ℕ} {J : Type} [Fintype J]
    (P : SimulationRounds (Fin (2 ^ S)) J r) (b : ℕ) :
    eventMass P.law (fun w => P.messageMass w < ((2 : ℝ) ^ (r * S + b))⁻¹) ≤
      ((2 : ℝ) ^ b)⁻¹ := by
  have h := P.low_message_mass (((2 : ℝ) ^ (r * S + b))⁻¹) (by positivity)
  refine h.trans_eq ?_
  rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, mul_comm S r, pow_add,
    mul_inv_rev, mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (r * S) ≠ 0), mul_one]

/-- Assign a nonnegative factor to every cell with conditional mean at
most the specified bound at each reachable round. -/
inductive CellFactors (B : ℝ) : {r : ℕ} → SimulationRounds X J r → Type
  | done : CellFactors B (SimulationRounds.done : SimulationRounds X J 0)
  | round {r : ℕ} {p : FinDist X} {q : X → FinDist J}
      {next : X → J → SimulationRounds X J r}
      (factor : X → J → ℝ) (nonneg : ∀ x j, 0 ≤ factor x j)
      (mean_le : ∀ x, (q x).expect (factor x) ≤ B)
      (tail : ∀ x j, CellFactors B (next x j)) : CellFactors B (.round p q next)

/-- The product of all cell factors in the sampled record. -/
def CellFactors.product {B : ℝ} :
    {r : ℕ} → {P : SimulationRounds X J r} → CellFactors B P → SimulationTrace X J r → ℝ
  | _, _, .done, _ => 1
  | _, _, .round f _ _ tail, (x, j, w) => f x j * (tail x j).product w

/-- The complete product of nonnegative cell factors is nonnegative. -/
theorem CellFactors.product_nonneg {r : ℕ} {B : ℝ} {P : SimulationRounds X J r}
    (F : CellFactors B P) (w : SimulationTrace X J r) : 0 ≤ F.product w := by
  induction F with
  | done => exact zero_le_one
  | round f hn hm tail ih =>
    obtain ⟨x,j,w⟩ := w
    exact mul_nonneg (hn x j) (ih x j w)

/-- Equation (466), allowing an adaptive choice of partition. The
conditional bound at each round multiplies across the complete record. -/
theorem CellFactors.expect_product_le {r : ℕ} {B : ℝ} (hB : 0 ≤ B) {P : SimulationRounds X J r}
    (F : CellFactors B P) : P.law.expect F.product ≤ B ^ r := by
  induction F with
  | done =>
    change (∑ w : PUnit, (1 * 1) * 1) ≤ _
    simp
  | @round r p q next f hn hm tail ih =>
    change (∑ w : X × J × SimulationTrace X J r,
      ((p.prob w.1 * (next w.1 w.2.1).messageMass w.2.2) *
      ((q w.1).prob w.2.1 * (next w.1 w.2.1).cellMass w.2.2)) *
      (f w.1 w.2.1 * (tail w.1 w.2.1).product w.2.2)) ≤ _
    simp only [Fintype.sum_prod_type]
    calc
      _ = ∑ x, p.prob x * ∑ j, ((q x).prob j * f x j) *
          (next x j).law.expect (tail x j).product := by
        simp only [FinDist.expect, law, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun w _ => by ring)))
      _ ≤ ∑ x, p.prob x * ∑ j, ((q x).prob j * f x j) * B ^ r := by
        exact Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih x j)
            (mul_nonneg ((q x).nonneg j) (hn x j)))) (p.nonneg x))
      _ ≤ ∑ x, p.prob x * (B * B ^ r) := by
        refine Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (p.nonneg x))
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hm x) (pow_nonneg hB r)
      _ = _ := by rw [← Finset.sum_mul, p.sum_one, one_mul, pow_succ, mul_comm B]

/-- Equation (468) by the finite Markov inequality. If the per-round
moment is at most two, a complete product beyond `2^(r+b)` has
probability at most `2^(-b)`. -/
theorem CellFactors.partition_surprisal_tail {r : ℕ} {P : SimulationRounds X J r}
    (F : CellFactors 2 P) (b : ℕ) :
    eventMass P.law (fun w => (2 : ℝ) ^ (r + b) < F.product w) ≤ ((2 : ℝ) ^ b)⁻¹ := by
  have hpos : 0 < (2 : ℝ) ^ (r + b) := by positivity
  have hh : eventMass P.law (fun w => (2 : ℝ) ^ (r + b) < F.product w) *
      (2 : ℝ) ^ (r + b) ≤ P.law.expect F.product := by
    rw [eventMass, Finset.sum_filter, Finset.sum_mul, FinDist.expect]
    apply Finset.sum_le_sum
    intro w _
    split
    · rename_i hw
      exact mul_le_mul_of_nonneg_left hw.le (P.law.nonneg w)
    · rw [zero_mul]
      exact mul_nonneg (P.law.nonneg w) (F.product_nonneg w)
  have h := (le_div_iff₀ hpos).2 (hh.trans (F.expect_product_le (by norm_num)))
  refine h.trans_eq ?_
  rw [pow_add, ← div_div, div_self (by positivity), one_div]

end SimulationRounds
end
end
end QuantumMachineLearning.Papers.MassiveData26
