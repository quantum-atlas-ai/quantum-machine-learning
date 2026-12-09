import QuantumMachineLearning.QuantumParameterGeneration.IntervalRegret

set_option autoImplicit false
open scoped BigOperators
open Qatlib.QuantumParameterGeneration.BayesTransfer

-- Full consumer types are stated independently of the implementation.
example (a h : ℝ) (hh : |h| ≤ 1) : 0 ≤ (|a| - h * a) / 2 :=
  pointLoss_nonneg a h hh

example (l u a h : ℝ) (hla : l ≤ a) (hau : a ≤ u) (hh : |h| ≤ 1) :
    (|a| - h * a) / 2 ≤ max ((|l| - h * l) / 2) ((|u| - h * u) / 2) :=
  pointLoss_le_boxLoss l u a h hla hau hh

example (l u h : ℝ) (hlu : l ≤ u) :
    ∃ a : ℝ, l ≤ a ∧ a ≤ u ∧
      (|a| - h * a) / 2 = max ((|l| - h * l) / 2) ((|u| - h * u) / 2) :=
  boxLoss_attained l u h hlu

example (l u : ℝ) :
    |if 0 ≤ l then (1 : ℝ) else if u ≤ 0 then -1 else (u + l) / (u - l)| ≤ 1 :=
  intervalRule_abs_le_one l u

example (l u : ℝ) (hlu : l ≤ u) :
    max ((|l| - intervalRule l u * l) / 2)
        ((|u| - intervalRule l u * u) / 2) =
      (if 0 ≤ l then 0 else if u ≤ 0 then 0 else -l * u / (u - l)) :=
  intervalRule_boxLoss l u hlu

example (l u h : ℝ) (hh : |h| ≤ 1) :
    (if 0 ≤ l then 0 else if u ≤ 0 then 0 else -l * u / (u - l)) ≤
      max ((|l| - h * l) / 2) ((|u| - h * u) / 2) :=
  intervalValue_le_boxLoss l u h hh

example {Y : Type*} [Fintype Y] (qp qm l u h : Y → ℝ)
    (hl : ∀ y, l y ≤ qp y - qm y) (hu : ∀ y, qp y - qm y ≤ u y)
    (hh : ∀ y, |h y| ≤ 1) :
    optimalAccuracy qp qm - accuracy qp qm h ≤
      ∑ y, max ((|l y| - h y * l y) / 2) ((|u y| - h y * u y) / 2) :=
  excessRisk_le_box qp qm l u h hl hu hh

example {Y : Type*} [Fintype Y] (qp qm l u : Y → ℝ)
    (hl : ∀ y, l y ≤ qp y - qm y) (hu : ∀ y, qp y - qm y ≤ u y) :
    optimalAccuracy qp qm - accuracy qp qm (fun y => intervalRule (l y) (u y)) ≤
      ∑ y, (if 0 ≤ l y then 0 else if u y ≤ 0 then 0 else -l y * u y / (u y - l y)) :=
  excessRisk_intervalRule qp qm l u hl hu

-- A smaller robust certificate does not imply smaller true pointwise regret.
example : boxLoss (-3 / 10) (1 / 2) (intervalRule (-3 / 10) (1 / 2)) <
    boxLoss (-3 / 10) (1 / 2) 1 := by
  norm_num [boxLoss, pointLoss, intervalRule]

example : pointLoss (1 / 5) 1 = 0 ∧
    pointLoss (1 / 5) (intervalRule (-3 / 10) (1 / 2)) = 3 / 40 := by
  norm_num [pointLoss, intervalRule]

example : intervalRule 0 0 = 1 ∧ intervalValue 0 0 = 0 := by
  norm_num [intervalRule, intervalValue]

example : intervalRule (-1) 0 = -1 ∧ intervalValue (-1) 0 = 0 := by
  norm_num [intervalRule, intervalValue]

#print axioms pointLoss_nonneg
#print axioms pointLoss_le_boxLoss
#print axioms boxLoss_attained
#print axioms intervalRule_abs_le_one
#print axioms intervalRule_boxLoss
#print axioms intervalValue_le_boxLoss
#print axioms excessRisk_le_box
#print axioms excessRisk_intervalRule


example {Y : Type*} [Fintype Y] (qp qm h : Y → ℝ)
    (hp : ∀ y, 0 ≤ qp y) (hm : ∀ y, 0 ≤ qm y)
    (hmass : ∑ y, (qp y + qm y) = 1) (hh : ∀ y, |h y| ≤ 1) :
    optimalAccuracy qp qm - accuracy qp qm h ≤ 1 :=
  excessRisk_le_one qp qm h hp hm hmass hh

example {Y : Type*} [Fintype Y] (qp qm l u h : Y → ℝ)
    (hp : ∀ y, 0 ≤ qp y) (hm : ∀ y, 0 ≤ qm y) (hmass : ∑ y, (qp y + qm y) = 1)
    (hl : ∀ y, l y ≤ qp y - qm y) (hu : ∀ y, qp y - qm y ≤ u y)
    (hh : ∀ y, |h y| ≤ 1) :
    optimalAccuracy qp qm - accuracy qp qm h ≤ min 1
      (∑ y, max ((|l y| - h y * l y) / 2) ((|u y| - h y * u y) / 2)) :=
  excessRisk_le_capped_box qp qm l u h hp hm hmass hl hu hh

example {Y : Type*} [Fintype Y] (qp qm l u : Y → ℝ)
    (hp : ∀ y, 0 ≤ qp y) (hm : ∀ y, 0 ≤ qm y) (hmass : ∑ y, (qp y + qm y) = 1)
    (hl : ∀ y, l y ≤ qp y - qm y) (hu : ∀ y, qp y - qm y ≤ u y) :
    optimalAccuracy qp qm - accuracy qp qm (fun y => intervalRule (l y) (u y)) ≤
      min 1 (∑ y, (if 0 ≤ l y then 0 else if u y ≤ 0 then 0 else -l y * u y / (u y - l y))) :=
  excessRisk_intervalRule_capped qp qm l u hp hm hmass hl hu

-- Without normalization, even nonnegative joint masses can have regret above one.
example : excessRisk (fun _ : Fin 1 => (2 : ℝ)) (fun _ => 0) (fun _ => -1) = 2 := by
  norm_num [excessRisk, optimalAccuracy, accuracy]

#print axioms excessRisk_le_one
#print axioms excessRisk_le_capped_box
#print axioms excessRisk_intervalRule_capped
