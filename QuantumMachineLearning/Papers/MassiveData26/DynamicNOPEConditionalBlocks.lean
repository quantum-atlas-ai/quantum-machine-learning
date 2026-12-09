module

public import QuantumMachineLearning.Papers.MassiveData26.DynamicNOPEOrder
public import QuantumMachineLearning.Papers.MassiveData26.BalancedHardPrior

/-!

# Dynamic block laws at a fixed hidden class

The XOR label is fair for a nonempty bank. Conditioning the joint random block
on this label gives the block law used for independent repeated blocks with
the same hidden class. The balanced mixture recovers the original joint law.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist independentSampleLaw independentSampleLaw_expect_prod)
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfacesExt (observe observe_expect)
open scoped BigOperators Classical

noncomputable section
@[expose] public section

namespace NOPE

variable {N b A L : ℕ} (task : NOPE N N b)

/-- Each copy starts from a fair label, independently of how its oracle is drawn. -/
theorem dynamicCopyLaw_label_sign (p : Bool → FinDist task.Oracle) (A : ℕ) :
    (task.dynamicCopyLaw p A).expect (fun z => xorBitSign z.1) = 0 := by
  simp only [dynamicCopyLaw, finiteMixtureLaw_expect, observe_expect, FinDist.expect_const]
  norm_num [uniformLaw, FinDist.expect, xorBitSign]

/-- The product of the copy signs has zero expectation when there is a copy. -/
theorem dynamicRandomBlockLaw_label_sign [Nonempty (Fin L)] (p : Bool → FinDist task.Oracle) :
    (task.dynamicRandomBlockLaw p A L).expect (fun z => xorBitSign z.1) = 0 := by
  simp only [dynamicRandomBlockLaw, observe_expect, conditionalPairLaw_expect, FinDist.expect_const,
    dynamicBankLaw, xorBitSign_record]
  rw [independentSampleLaw_expect_prod (fun _ => task.dynamicCopyLaw p A)
    (fun _ z => xorBitSign z.1)]
  exact Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary (Fin L)))
    (task.dynamicCopyLaw_label_sign p A)

/-- Both values of the hidden XOR label have mass one half. -/
theorem dynamicRandomBlockLaw_label_mass [Nonempty (Fin L)] (p : Bool → FinDist task.Oracle) (γ : Bool) :
    classMass (task.dynamicRandomBlockLaw p A L) Prod.fst γ = 1 / 2 := by
  let μ := task.dynamicRandomBlockLaw p A L
  have hsplit : ∀ z, classWeight μ Prod.fst false z + classWeight μ Prod.fst true z = μ.prob z := by
    rintro ⟨z, input⟩
    cases z <;> simp [classWeight]
  have hsum : classMass μ Prod.fst false + classMass μ Prod.fst true = 1 := by
    simp only [classMass, ← Finset.sum_add_distrib, hsplit, μ.sum_one]
  have hdifference : (μ.expect fun z => xorBitSign z.1) =
      classMass μ Prod.fst false - classMass μ Prod.fst true := by
    simp only [FinDist.expect, classMass, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨z, input⟩ _
    cases z <;> simp [classWeight, xorBitSign]
  have hzero : (μ.expect fun z => xorBitSign z.1) = 0 := task.dynamicRandomBlockLaw_label_sign p
  cases γ <;> change classMass μ Prod.fst _ = 1 / 2 <;> linarith only [hsum, hdifference, hzero]

/-- The observable stream in a genuine dynamic block conditioned on its hidden class. -/
def dynamicConditionalBlockLaw (p : Bool → FinDist task.Oracle) (A L : ℕ) [Nonempty (Fin L)]
    (γ : Bool) : FinDist (Fin (A * N) → task.DynamicSample L) :=
  observe (conditionOnLabel (task.dynamicRandomBlockLaw p A L) Prod.fst γ
    (by rw [task.dynamicRandomBlockLaw_label_mass p γ]; norm_num)) Prod.snd

/-- An expectation over the joint block equals the balanced average of its two
fixed-class stream expectations. -/
theorem dynamicRandomBlockLaw_expect_classes [Nonempty (Fin L)] (p : Bool → FinDist task.Oracle)
    (f : Bool × (Fin (A * N) → task.DynamicSample L) → ℝ) :
    (task.dynamicRandomBlockLaw p A L).expect f =
      ((task.dynamicConditionalBlockLaw p A L false).expect (fun z => f (false, z)) +
       (task.dynamicConditionalBlockLaw p A L true).expect (fun z => f (true, z))) / 2 := by
  simp only [dynamicConditionalBlockLaw, observe_expect]
  simp only [FinDist.expect, conditionOnLabel, task.dynamicRandomBlockLaw_label_mass, ← Finset.sum_add_distrib]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  rintro ⟨γ, input⟩ _
  cases γ <;> simp [classWeight]
  all_goals ring

end NOPE
end
end
end QuantumMachineLearning.Papers.MassiveData26
