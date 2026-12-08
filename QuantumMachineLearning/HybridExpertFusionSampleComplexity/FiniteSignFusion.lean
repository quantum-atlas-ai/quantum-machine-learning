module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite sign experts and paired routers

The regional, shared and routing sectors of the finite lower models are represented
by one active parameter coordinate per input. Repeated use of a coordinate represents
actual parameter sharing. An orientation bit can reverse the sign in the router sector.

-/

open scoped BigOperators

namespace QuantumMachineLearning.HybridExpertFusionSampleComplexity

/-- The real score corresponding to a Boolean sign. -/
@[expose] public def signValue (b : Bool) : ℝ := if b then 1 else -1

/-- The research loss restricted to sign-valued labels. -/
@[expose] public noncomputable def signLoss (score : ℝ) (label : Bool) : ℝ :=
  (1 - signValue label * score) / 2

/-- A sign-table predictor, with a single active address and an input orientation. -/
@[expose] public def predict {X A : Type*} (address : X → A) (orient : X → Bool)
    (parameter : A → Bool) (x : X) : ℝ :=
  signValue (orient x) * signValue (parameter (address x))

/-- Under a fair independent label the conditional population loss is one half. -/
public theorem fairLabel_loss (score : ℝ) :
    (signLoss score false + signLoss score true) / 2 = 1 / 2 := by
  simp only [signLoss, signValue, Bool.false_eq_true, ite_false, ite_true]
  ring

/-- The signed count of one parameter coordinate, including input orientations. -/
@[expose] public def signedCount {X A : Type*} [DecidableEq A] {N : ℕ}
    (address : X → A) (orient : X → Bool) (sample : Fin N → X)
    (label : Fin N → Bool) (a : A) : ℝ :=
  ∑ i, if address (sample i) = a then signValue (label i) * signValue (orient (sample i))
    else 0

/-- The empirical loss of that very predictor on the labelled sample. -/
@[expose] public noncomputable def empiricalLoss {X A : Type*} {N : ℕ}
    (address : X → A) (orient : X → Bool) (parameter : A → Bool)
    (sample : Fin N → X) (label : Fin N → Bool) : ℝ :=
  (∑ i, signLoss (predict address orient parameter (sample i)) (label i)) / (N : ℝ)

/-- Coalescing observations onto the parameter coordinates preserves their oriented scores. -/
public theorem sum_label_mul_predict {X A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (address : X → A) (orient : X → Bool) (parameter : A → Bool)
    (sample : Fin N → X) (label : Fin N → Bool) :
    (∑ i, signValue (label i) * predict address orient parameter (sample i)) =
      ∑ a, signValue (parameter a) * signedCount address orient sample label a := by
  simp only [signedCount, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (address (sample i))]
  · simp [predict]
    ring
  · intro a _ ha
    rw [ite_eq_right (Ne.symm ha), mul_zero]
  · simp

/-- The gain from a sign on any coordinate is bounded by the absolute signed count. -/
public theorem signValue_mul_le_abs (b : Bool) (v : ℝ) : signValue b * v ≤ |v| := by
  cases b with
  | false => simpa [signValue] using neg_le_abs v
  | true => simpa [signValue] using le_abs_self v

/-- The sign table that aligns with all observed signed counts. -/
@[expose] public noncomputable def empiricalOptimizer {A : Type*} (count : A → ℝ) (a : A) :
    Bool := decide (0 ≤ count a)

/-- Alignment obtains the absolute count even when the count is zero. -/
public theorem optimizer_mul_eq_abs {A : Type*} (count : A → ℝ) (a : A) :
    signValue (empiricalOptimizer count a) * count a = |count a| := by
  unfold empiricalOptimizer signValue
  by_cases h : 0 ≤ count a
  · simp [h, abs_of_nonneg h]
  · simp [h, abs_of_neg (lt_of_not_ge h)]

/-- Every predictor's population-minus-empirical gap is the signed sum divided by `2N`. -/
public theorem gap_eq_signed_sum {X A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (hN : 0 < N) (address : X → A) (orient : X → Bool) (parameter : A → Bool)
    (sample : Fin N → X) (label : Fin N → Bool) :
    1 / 2 - empiricalLoss address orient parameter sample label =
      (∑ a, signValue (parameter a) * signedCount address orient sample label a) /
        (2 * (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [← sum_label_mul_predict address orient parameter sample label]
  unfold empiricalLoss signLoss
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- The exact finite uniform gap is achieved by an actual sign table, and upper bounds all
other tables. This applies to shared addresses and to oriented router pairs. -/
public theorem finite_gap_attained {X A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (hN : 0 < N) (address : X → A) (orient : X → Bool) (sample : Fin N → X)
    (label : Fin N → Bool) :
    (∃ parameter : A → Bool,
      1 / 2 - empiricalLoss address orient parameter sample label =
        (∑ a, |signedCount address orient sample label a|) / (2 * (N : ℝ))) ∧
    (∀ parameter : A → Bool,
      1 / 2 - empiricalLoss address orient parameter sample label ≤
        (∑ a, |signedCount address orient sample label a|) / (2 * (N : ℝ))) := by
  constructor
  · refine ⟨empiricalOptimizer (signedCount address orient sample label), ?_⟩
    rw [gap_eq_signed_sum hN]
    simp_rw [optimizer_mul_eq_abs]
  · intro parameter
    rw [gap_eq_signed_sum hN]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => signValue_mul_le_abs _ _)
      (by positivity)

/-- In the routing sector each independently chosen bit orients a two-input pair. -/
@[expose] public def pairedRoute {A : Type*} (parameter : A → Bool) (x : A × Bool) : Bool :=
  (x.2 == parameter x.1)

/-- Each pair sends precisely one input to each fixed expert, for every learned route. -/
public theorem pairedRoute_compl {A : Type*} (parameter : A → Bool) (a : A) :
    pairedRoute parameter (a, false) = !(pairedRoute parameter (a, true)) := by
  unfold pairedRoute
  cases parameter a <;> rfl

end QuantumMachineLearning.HybridExpertFusionSampleComplexity
