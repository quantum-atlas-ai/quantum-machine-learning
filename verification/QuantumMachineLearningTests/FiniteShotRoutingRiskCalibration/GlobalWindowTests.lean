module

import QuantumMachineLearning.FiniteShotRoutingRiskCalibration.GlobalWindowPrefix

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QuantumMachineLearning.FiniteShotQuantumExpertRouting
open BernoulliPolicy
open QuantumMachineLearning.FiniteShotRoutingRiskCalibration

/-- Windows are cut from the common small-report leaves by actual numbers of queries to
one address. The hypothesis for each good world charges actual measurements on this
same interleaved tree. A single common-reference error budget pays all the windows. -/
example {I J : Type} [Fintype J] (t : AuditTree I) (i : I)
    (q : I → ℝ) (p : J → I → ℝ) (hq : ∀ x, 0 < q x ∧ q x < 1)
    (hp : ∀ j x, 0 < p j x ∧ p j x < 1) (lo hi : J → ℕ) (K L δ : ℝ)
    (g : J → ℝ) (h : ℝ) (hg : ∀ j, 0 < g j ∧ g j ≤ 1/4) (hh : 0 ≤ h)
    (hsmall : ∀ j, h ≤ g j) (halign : ∀ j, p j i = 1/2-g j) (href : q i = 1/2+h)
    (hsame : ∀ j x, x ≠ i → p j x = q x) :
    let A := Finset.univ.filter (fun z : Fin t.records.length => t.lowReport z)
    let tally := fun z : Fin t.records.length => (t.records.get z).1.countP (fun a => a.1 == i)
    let W := fun j => A.filter (fun z => lo j < tally z ∧ tally z ≤ hi j)
    (∀ j, 1/2 ≤ ∑ z ∈ W j, (t.leafLaw (p j) (hp j)).prob z) →
    (∀ j, 24*(g j)^2*AuditTree.charge (p j) (fun x => if x=i then 1 else 0) t ≤ K) →
    boundedWindowOverlap W A L →
    0 ≤ L → (∑ z ∈ A, (t.leafLaw q hq).prob z) ≤ δ →
    (Fintype.card J : ℝ) * (Real.exp (-2*K)/4) ≤ L*δ := by
  intro A tally W hm hcharge hcover hL hA
  have hpos (j : J) (z : Fin t.records.length) : 0 < (t.leafLaw (p j) (hp j)).prob z :=
    AuditTree.mass_pos (p j) (hp j) (t.records.get z).1
  have hqpos (z : Fin t.records.length) : 0 < (t.leafLaw q hq).prob z :=
    AuditTree.mass_pos q hq (t.records.get z).1
  have hkl (j : J) : FiniteInformationDivergence.kl (t.leafLaw (p j) (hp j)) (t.leafLaw q hq) ≤ K :=
    (AuditTree.forced_margin_kl t i (p j) q (hp j) hq (g j) h (hg j).1 (hg j).2 hh
      (hsmall j) (halign j) href (hsame j)).trans (hcharge j)
  exact global_window_sum (t.leafLaw q hq) (fun j => t.leafLaw (p j) (hp j))
    hpos hqpos W A K L δ hm hkl hcover hL hA

#print axioms transported_window
#print axioms global_window_sum
#print axioms AuditTree.leafLaw_kl_charge
#print axioms AuditTree.asymmetric_bitKL
#print axioms AuditTree.forced_margin_kl

/-- The window begins at the actual integer cutoff of the critical proof. Control of the
two global report probabilities and the paid cost suffice for its good-world mass. -/
example {I : Type} (t : AuditTree I) (i : I) (p q : I → ℝ)
    (hp : ∀ x, 0 < p x ∧ p x < 1) (hq : ∀ x, 0 < q x ∧ q x < 1)
    (g h : ℝ) (hg : 0 < g) (hgmax : g ≤ 1/4) (hh : 0 ≤ h) (hle : h ≤ g)
    (halign : p i = 1/2-g) (href : q i = 1/2+h) (hsame : ∀ x, x ≠ i → p x = q x)
    (b : ℕ) (hsound : AuditTree.resultMean q (fun _ f => if f then 1 else 0) t ≤ 1/8)
    (hgood : 7/8 ≤ AuditTree.resultMean p (fun _ f => if f then 1 else 0) t)
    (hcost : AuditTree.charge p (fun x => if x=i then 1 else 0) t ≤ ((b:ℝ)+1)/8) :
    1/2 ≤ AuditTree.resultMean p (fun w f =>
      if f ∧ ⌊1/(4096*g^2)⌋₊ < AuditTree.visits i w ∧ AuditTree.visits i w ≤ b then 1 else 0) t := by
  apply AuditTree.window_power t i p hp _ b hgood _ hcost
  apply AuditTree.early_report t i p q hp hq g h hg hgmax hh hle halign href hsame _ _ hsound
  calc
    _ ≤ 24*g^2*(1/(4096*g^2)) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)
    _ ≤ 1/128 := by field_simp [hg.ne']; nlinarith

#print axioms AuditTree.early_report
#print axioms AuditTree.expected_visits
#print axioms AuditTree.window_power
