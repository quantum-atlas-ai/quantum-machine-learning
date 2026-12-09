import QuantumMachineLearning.QuantumParameterGeneration.BayesTransfer

set_option autoImplicit false
open scoped BigOperators
open Qatlib.QuantumParameterGeneration.BayesTransfer

section CompleteTypes
variable {Y : Type*} [Fintype Y]

example (p m h : Y → ℝ) (hmass : ∑ y, (p y + m y) = 1) :
    (∑ y, ((1 + h y) / 2 * p y + (1 - h y) / 2 * m y)) =
      1 / 2 + (∑ y, h y * (p y - m y)) / 2 :=
  accuracy_formula p m h hmass

example (p m : Y → ℝ) (hmass : ∑ y, (p y + m y) = 1) :
    (∑ y, max (p y) (m y)) = 1 / 2 + (∑ y, |p y - m y|) / 2 :=
  optimalAccuracy_formula p m hmass

example (p m h : Y → ℝ) :
    (∑ y, max (p y) (m y)) -
        (∑ y, ((1 + h y) / 2 * p y + (1 - h y) / 2 * m y)) =
      (∑ y, (|p y - m y| - h y * (p y - m y))) / 2 :=
  excessRisk_formula p m h

example (p m h : Y → ℝ) (hh : ∀ y, |h y| ≤ 1) :
    0 ≤ (∑ y, max (p y) (m y)) -
      (∑ y, ((1 + h y) / 2 * p y + (1 - h y) / 2 * m y)) :=
  excessRisk_nonneg p m h hh

example (p m v h : Y → ℝ) (hh : ∀ y, |h y| ≤ 1) :
    (∑ y, max (p y) (m y)) -
        (∑ y, ((1 + h y) / 2 * p y + (1 - h y) / 2 * m y)) ≤
      (∑ y, |p y - m y - v y|) + (∑ y, (|v y| - h y * v y)) / 2 :=
  excessRisk_le_approx_proxy p m v h hh

example (p m v h : Y → ℝ) (hh : ∀ y, |h y| ≤ 1)
    (hopt : ∀ y, h y * v y = |v y|) :
    (∑ y, max (p y) (m y)) -
        (∑ y, ((1 + h y) / 2 * p y + (1 - h y) / 2 * m y)) ≤
      ∑ y, |p y - m y - v y| :=
  excessRisk_le_proxy p m v h hh hopt

example (p m v : Y → ℝ) :
    (∑ y, max (p y) (m y)) -
        (∑ y, ((1 + signRule v y) / 2 * p y + (1 - signRule v y) / 2 * m y)) ≤
      ∑ y, |p y - m y - v y| :=
  signRule_excessRisk_le p m v

example (p m h : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hm : ∀ y, 0 ≤ m y)
    (hmass : ∑ y, (p y + m y) = 1) (hh : ∀ y, |h y| ≤ 1) :
    0 ≤ (∑ y, ((1 + h y) / 2 * p y + (1 - h y) / 2 * m y)) ∧
      (∑ y, ((1 + h y) / 2 * p y + (1 - h y) / 2 * m y)) ≤ 1 :=
  accuracy_bounds p m h hp hm hmass hh

end CompleteTypes

private noncomputable def diagPlus (b : Bool) : ℝ := if b then 0 else 1 / 2
private noncomputable def diagMinus (b : Bool) : ℝ := if b then 1 / 2 else 0

example : (∀ b, 0 ≤ diagPlus b) ∧ (∀ b, 0 ≤ diagMinus b) ∧
    (∑ b : Bool, (diagPlus b + diagMinus b)) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro b; cases b <;> norm_num [diagPlus]
  · intro b; cases b <;> norm_num [diagMinus]
  · norm_num [diagPlus, diagMinus, Fintype.sum_bool]

-- Equal intrinsic gains do not control the risk of transferring a classifier.
example :
    optimalAccuracy diagPlus diagMinus - max (∑ b, diagPlus b) (∑ b, diagMinus b) = 1 / 2 ∧
    optimalAccuracy diagMinus diagPlus - max (∑ b, diagMinus b) (∑ b, diagPlus b) = 1 / 2 ∧
    accuracy diagPlus diagMinus (signRule (fun b => diagMinus b - diagPlus b)) = 0 ∧
    excessRisk diagPlus diagMinus (signRule (fun b => diagMinus b - diagPlus b)) = 1 := by
  norm_num [optimalAccuracy, accuracy, excessRisk, signRule, diagPlus, diagMinus, Fintype.sum_bool]

-- A zero-proxy tie and a zero-probability observation are legal; the bound is sharp.
example :
    excessRisk (fun _ : Bool => 0) (fun b => if b then 0 else 1) (signRule (fun _ => 0)) = 1 ∧
    (∑ b : Bool, |(0 : ℝ) - (if b then 0 else 1) - 0|) = 1 := by
  norm_num [excessRisk, optimalAccuracy, accuracy, signRule, Fintype.sum_bool]

#print axioms accuracy_formula
#print axioms optimalAccuracy_formula
#print axioms excessRisk_formula
#print axioms excessRisk_nonneg
#print axioms excessRisk_le_approx_proxy
#print axioms excessRisk_le_proxy
#print axioms signRule_excessRisk_le
#print axioms optimalAccuracy_attained
#print axioms accuracy_bounds

example {Y : Type*} [Fintype Y] (p m : Y → ℝ) :
    (∑ y, ((1 + signRule (fun z => p z - m z) y) / 2 * p y +
      (1 - signRule (fun z => p z - m z) y) / 2 * m y)) = ∑ y, max (p y) (m y) :=
  optimalAccuracy_attained p m
