module

public import QuantumMachineLearning.AlignedDiscreteLogLearning.Probability
public import Qatlib.Concepts.HspRecovery.JointDlog.JointBezoutDlogDecoder
public import Mathlib.Data.Nat.Log

/-!

# Amplified cyclic discrete-logarithm recovery

The joint verified decoder recovers a logarithm from `2*n` independent records
with error at most `2^(-n)` whenever the group order is at most `2^n`.  The
same decoded record carries logarithmic Euclidean-division and binary-group-
addition bounds.  Sampling costs are stated in the library's oracle-query and
unitary gate-macro model, not as hardware gate counts.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.AlignedDiscreteLogLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.HspRecovery.BackendAudit
open Qatlib.Concepts.HspRecovery.Distinguisher
open Qatlib.Concepts.HspRecovery.CfOrder
open Qatlib.Concepts.HspRecovery.JointDlog
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped BigOperators

noncomputable section
@[expose] public section

/-- The number of independent Fourier records used by one amplified logarithm solve. -/
def amplifiedSamples (n : ℕ) : ℕ := 2 * n

/-- The target error of one amplified logarithm solve. -/
def solveError (n : ℕ) : ℝ := 1 / (2 ^ n : ℝ)

/-- The classical postprocessing counters charged for one amplified solve. -/
def postprocessingCost (r m : ℕ) : ℕ :=
  m * (2 * (Nat.log 2 r + 1) + 2) + 2 * (Nat.log 2 r + 1)

/-- The explicit power-of-two denominator bound used by the amplified decoder. -/
theorem order_ratio_two_n_le {r n : ℕ} (hr : r ≤ 2 ^ n) :
    (r : ℝ) / (2 ^ (2 * n) : ℝ) ≤ solveError n := by
  have hR : (r : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hr
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have htwo : 2 * n = n + n := by omega
  rw [htwo, pow_add]
  calc
    (r : ℝ) / ((2 ^ n : ℝ) * 2 ^ n) ≤ (2 ^ n : ℝ) / ((2 ^ n : ℝ) * 2 ^ n) :=
      div_le_div_of_nonneg_right hR (mul_pos hpos hpos).le
    _ = solveError n := by
      unfold solveError
      field_simp

/-- The verified joint decoder has success probability at least `1 - 2^(-n)` on `2*n` records. -/
theorem joint_dlog_success_two_n (r : ℕ) [NeZero r] (C : Type)
    [AddCommGroup C] [Fintype C] [DecidableEq C] (g h : C) (d : ZMod r) (n : ℕ)
    (hr : 2 ≤ r) (hn : r ≤ 2 ^ n) (hp : r • g = 0)
    (hinj : Function.Injective (fun x : ZMod r => x.val • g)) (hh : h = d.val • g) :
    1 - solveError n ≤ eventMass
      (independentBlock (cyclicDlogRecordDist r g h) (amplifiedSamples n))
      (fun ω => (jointDlogVerified g h (List.ofFn ω)).1 = some d) := by
  have h := joint_dlog_fresh_actual_verified_success r C g h d (2 * n) hr hp hinj hh
  rw [← independentBlock_event] at h
  have herror := order_ratio_two_n_le hn
  unfold amplifiedSamples solveError at *
  linarith

/-- Every decoded record has exactly `2*n` reads and the stated logarithmic postprocessing bound. -/
theorem joint_dlog_two_n_postprocessing (r : ℕ) [NeZero r] (C : Type)
    [AddCommGroup C] [DecidableEq C] (g h : C) (n : ℕ)
    (ω : Fin (amplifiedSamples n) → ZMod r × ZMod r) :
    (jointDlogVerified g h (List.ofFn ω)).2.1 = amplifiedSamples n ∧
      (jointDlogVerified g h (List.ofFn ω)).2.2.1 +
        (jointDlogVerified g h (List.ofFn ω)).2.2.2 ≤
      postprocessingCost r (amplifiedSamples n) := by
  have h := joint_dlog_actual_verified_correctness_and_work r C g h (List.ofFn ω)
  refine ⟨by simpa using h.1, ?_⟩
  unfold postprocessingCost
  have hdiv := h.2.1
  have hadd := h.2.2.1
  simp only [List.length_ofFn] at hdiv
  omega

/-- The amplified sampling circuit uses `2*n` oracle queries and twice as many unitary gate macros. -/
theorem joint_dlog_two_n_sampling_resources (r : ℕ) [NeZero r] (C : Type)
    [AddCommGroup C] [Fintype C] [DecidableEq C] (n : ℕ) :
    let cs := tableSamplingCircuit (R := C) (cyclicDlogCharacters r) (cyclicDlogSamplingPrepare r)
    QueryCount (List.replicate (amplifiedSamples n) cs).flatten = amplifiedSamples n ∧
      GateCount (List.replicate (amplifiedSamples n) cs).flatten = 2 * amplifiedSamples n := by
  have h := composite_dlog_same_sampling_resource_ledger r C (amplifiedSamples n)
  exact h.2.2

/-- The additive form of the multiplicative units used by the original group model. -/
abbrev CyclicUnits (p : ℕ) := Additive (ZMod p)ˣ

/-- The generator viewed in the additive model of the multiplicative units. -/
def additiveGenerator {p : ℕ} (g : (ZMod p)ˣ) : CyclicUnits p := Additive.ofMul g

/-- Natural scalar multiplication in the additive units is exponentiation in the original group. -/
theorem nsmul_additiveGenerator {p : ℕ} (g : (ZMod p)ˣ) (r : ℕ) :
    r • additiveGenerator g = Additive.ofMul (g ^ r) := by
  exact (ofMul_pow r g).symm

/-- A generator of order `r` satisfies the cyclic decoder's period hypothesis. -/
@[nolint unusedArguments]
theorem cyclic_units_period {p r : ℕ} [NeZero r] (g : (ZMod p)ˣ)
    (hg : orderOf g = r) : r • additiveGenerator g = 0 := by
  rw [nsmul_additiveGenerator, ← hg, pow_orderOf_eq_one]
  rfl

/-- Powers below the generator order give the cyclic decoder's injective exponent labeling. -/
theorem cyclic_units_injective {p r : ℕ} [NeZero r] (g : (ZMod p)ˣ)
    (hg : orderOf g = r) :
    Function.Injective (fun a : ZMod r => a.val • additiveGenerator g) := by
  intro a b hab
  have hpow : g ^ a.val = g ^ b.val := by
    have h := congrArg Additive.toMul hab
    simpa only [nsmul_additiveGenerator, toMul_ofMul] using h
  have ha : a.val < orderOf g := by rw [hg]; exact ZMod.val_lt _
  have hb : b.val < orderOf g := by rw [hg]; exact ZMod.val_lt _
  exact ZMod.val_injective r (pow_injOn_Iio_orderOf ha hb hpow)

/-- The canonical exponent representative has the exact form required by the joint decoder. -/
@[nolint unusedArguments]
theorem cyclic_units_exponent {p r : ℕ} [NeZero r] (g : (ZMod p)ˣ) (e : Fin r) :
    Additive.ofMul (g ^ e.val) = ((e.val : ZMod r).val • additiveGenerator g) := by
  rw [nsmul_additiveGenerator, ZMod.val_natCast, Nat.mod_eq_of_lt e.isLt]

/-- Specialization of amplified recovery to a multiplicative generator and a canonical exponent. -/
theorem cyclic_units_success_two_n {p r : ℕ} [NeZero p] [NeZero r] (g : (ZMod p)ˣ) (e : Fin r)
    (n : ℕ) (hg : orderOf g = r) (hr : 2 ≤ r) (hn : r ≤ 2 ^ n) :
    1 - solveError n ≤ eventMass
      (independentBlock
        (cyclicDlogRecordDist r (additiveGenerator g) (Additive.ofMul (g ^ e.val)))
        (amplifiedSamples n))
      (fun ω => (jointDlogVerified (additiveGenerator g) (Additive.ofMul (g ^ e.val))
        (List.ofFn ω)).1 = some (e.val : ZMod r)) := by
  exact joint_dlog_success_two_n r (CyclicUnits p) (additiveGenerator g)
    (Additive.ofMul (g ^ e.val)) (e.val : ZMod r) n hr hn
    (cyclic_units_period g hg) (cyclic_units_injective g hg) (cyclic_units_exponent g e)

/-- The binary logarithm of the group order is bounded by the public bit parameter. -/
theorem log2_order_le {r n : ℕ} (hn : r ≤ 2 ^ n) : Nat.log 2 r ≤ n := by
  calc
    Nat.log 2 r ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hn
    _ = n := Nat.log_pow Nat.one_lt_two n

/-- The same amplified recovery has explicit polynomial-size postprocessing counters in `n`. -/
theorem cyclic_units_postprocessing_two_n {p r : ℕ} [NeZero r] (g : (ZMod p)ˣ) (e : Fin r)
    (n : ℕ) (hn : r ≤ 2 ^ n) (ω : Fin (amplifiedSamples n) → ZMod r × ZMod r) :
    (jointDlogVerified (additiveGenerator g) (Additive.ofMul (g ^ e.val))
        (List.ofFn ω)).2.1 = amplifiedSamples n ∧
      (jointDlogVerified (additiveGenerator g) (Additive.ofMul (g ^ e.val))
        (List.ofFn ω)).2.2.1 +
      (jointDlogVerified (additiveGenerator g) (Additive.ofMul (g ^ e.val))
        (List.ofFn ω)).2.2.2 ≤
      amplifiedSamples n * (2 * (n + 1) + 2) + 2 * (n + 1) := by
  have h := joint_dlog_two_n_postprocessing r (CyclicUnits p) (additiveGenerator g)
    (Additive.ofMul (g ^ e.val)) n ω
  have hlog := log2_order_le hn
  refine ⟨h.1, h.2.trans ?_⟩
  unfold postprocessingCost
  have hfactor : 2 * (Nat.log 2 r + 1) + 2 ≤ 2 * (n + 1) + 2 := by omega
  have hmul := Nat.mul_le_mul_left (amplifiedSamples n) hfactor
  omega

/-- Independent amplified solves have at most `card I * 2^(-n)` probability of any failure. -/
theorem cyclic_units_failures_le {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} [NeZero p] (r : I → ℕ) [∀ i, NeZero (r i)]
    (g : I → (ZMod p)ˣ) (e : ∀ i, Fin (r i)) (n : ℕ)
    (hg : ∀ i, orderOf (g i) = r i) (hr : ∀ i, 2 ≤ r i) (hn : ∀ i, r i ≤ 2 ^ n) :
    eventMass
      (independent (fun i => independentBlock
        (cyclicDlogRecordDist (r i) (additiveGenerator (g i)) (Additive.ofMul (g i ^ (e i).val)))
        (amplifiedSamples n)))
      (fun ω => ∃ i, (jointDlogVerified (additiveGenerator (g i))
        (Additive.ofMul (g i ^ (e i).val)) (List.ofFn (ω i))).1 ≠ some ((e i).val : ZMod (r i))) ≤
      (Fintype.card I : ℝ) * solveError n := by
  let μ := fun i => independentBlock
    (cyclicDlogRecordDist (r i) (additiveGenerator (g i)) (Additive.ofMul (g i ^ (e i).val)))
    (amplifiedSamples n)
  change eventMass (independent μ) (fun ω => ∃ i, (jointDlogVerified (additiveGenerator (g i))
    (Additive.ofMul (g i ^ (e i).val)) (List.ofFn (ω i))).1 ≠ some ((e i).val : ZMod (r i))) ≤ _
  have hfailure (i : I) :
      eventMass (μ i) (fun ω => (jointDlogVerified (additiveGenerator (g i))
        (Additive.ofMul (g i ^ (e i).val)) (List.ofFn ω)).1 ≠ some ((e i).val : ZMod (r i))) ≤
        solveError n := by
    have hs : 1 - solveError n ≤
        eventMass (μ i) (fun ω => (jointDlogVerified (additiveGenerator (g i))
          (Additive.ofMul (g i ^ (e i).val)) (List.ofFn ω)).1 = some ((e i).val : ZMod (r i))) :=
      cyclic_units_success_two_n (g i) (e i) n (hg i) (hr i) (hn i)
    rw [eventMass_not]
    linarith
  calc
    eventMass (independent μ) (fun ω => ∃ i, (jointDlogVerified (additiveGenerator (g i))
        (Additive.ofMul (g i ^ (e i).val)) (List.ofFn (ω i))).1 ≠ some ((e i).val : ZMod (r i))) ≤
        ∑ i, eventMass (independent μ) (fun ω => (jointDlogVerified (additiveGenerator (g i))
          (Additive.ofMul (g i ^ (e i).val)) (List.ofFn (ω i))).1 ≠
          some ((e i).val : ZMod (r i))) :=
      eventMass_exists_not_le_sum _ _
    _ = ∑ i, eventMass (μ i) (fun ω => (jointDlogVerified (additiveGenerator (g i))
          (Additive.ofMul (g i ^ (e i).val)) (List.ofFn ω)).1 ≠
          some ((e i).val : ZMod (r i))) := by
      apply Finset.sum_congr rfl
      intro i _
      exact independent_eventMass_coord μ i (fun ω =>
        (jointDlogVerified (additiveGenerator (g i))
          (Additive.ofMul (g i ^ (e i).val)) (List.ofFn ω)).1 ≠
            some ((e i).val : ZMod (r i)))
    _ ≤ ∑ _i : I, solveError n := Finset.sum_le_sum fun i _ => hfailure i
    _ = (Fintype.card I : ℝ) * solveError n := by simp

end
end
end QuantumMachineLearning.AlignedDiscreteLogLearning
