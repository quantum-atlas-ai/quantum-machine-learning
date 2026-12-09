module

public import QuantumMachineLearning.Papers.MassiveData26.ForrelationGaussianChainCharacter
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# Time differentiation of the independent Gaussian Forrelation links

A time partial changes exactly one link factor. For a list of
distinct times, the mixed partial replaces each corresponding
factor by the derivative of Lemma 4.1. Expanding the product of
sums gives the two tuples of chosen coordinates in (5.15).
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open MeasureTheory ProbabilityTheory Matrix

noncomputable section
@[expose] public section

local notation "Row" => EuclideanSpace ℝ

/-- The single-link time derivative, expressed by Lemma 4.1. -/
def forrelationGaussianLinkDerivative {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) (t : ℝ) : ℝ :=
  (1 + t)⁻¹ * ∑ a ∈ S j.castSucc, ∑ b ∈ S j.succ, H a b *
    ∫ x, forrelationSmoothedBlockMixed H (S j.castSucc) (S j.succ) a b (Real.sqrt t • x)
      ∂(stdGaussian (Row (Fin N)))

private theorem link_hasDerivAt {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (forrelationGaussianLinkMean H S j) (forrelationGaussianLinkDerivative H S j t) t :=
  forrelation_gaussian_block_character_interpolation H horth (S j.castSucc) (S j.succ) ht

/-- Iterate partial derivatives with respect to the listed time coordinates. -/
def forrelationTimeDerivatives {k : ℕ} (f : (Fin k → ℝ) → ℝ) :
    List (Fin k) → (Fin k → ℝ) → ℝ
  | [] => f
  | j :: rest => fun t => deriv (fun s => forrelationTimeDerivatives f rest (Function.update t j s)) (t j)

/-- The product of link factors with the factors in `D` differentiated. -/
def forrelationGaussianChainPartialProduct {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (D : Finset (Fin k)) (t : Fin k → ℝ) : ℝ :=
  ∏ j, if j ∈ D then forrelationGaussianLinkDerivative H S j (t j) else forrelationGaussianLinkMean H S j (t j)

private theorem partial_product_hasDerivAt {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (D : Finset (Fin k)) (t : Fin k → ℝ)
    (j : Fin k) (hj : j ∉ D) (ht : 0 < t j) :
    HasDerivAt (fun s => forrelationGaussianChainPartialProduct H S D (Function.update t j s))
      (forrelationGaussianChainPartialProduct H S (insert j D) t) (t j) := by
  let f (i : Fin k) (z : ℝ) :=
    if i ∈ D then forrelationGaussianLinkDerivative H S i z else forrelationGaussianLinkMean H S i z
  let C := ∏ i ∈ Finset.univ.erase j, f i (t i)
  have hval (s : ℝ) : forrelationGaussianChainPartialProduct H S D (Function.update t j s) =
      C * forrelationGaussianLinkMean H S j s := by
    change (∏ i, f i (Function.update t j s i)) = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rw [Function.update_self, show f j s = forrelationGaussianLinkMean H S j s by simp [f, hj]]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hder : forrelationGaussianChainPartialProduct H S (insert j D) t =
      C * forrelationGaussianLinkDerivative H S j (t j) := by
    unfold forrelationGaussianChainPartialProduct
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    simp only [Finset.mem_insert_self, ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_insert, (Finset.mem_erase.mp hi).1, false_or, f]
  rw [funext hval, hder]
  exact (link_hasDerivAt H horth S j ht).const_mul C

/-- Distinct partials of the independent-row expectation give the
product of the corresponding differentiated link factors. -/
theorem forrelation_gaussian_chain_time_derivatives {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (order : List (Fin k))
    (horder : order.Nodup) (t : Fin k → ℝ) (ht : ∀ j ∈ order, 0 < t j) :
    forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) order t =
      forrelationGaussianChainPartialProduct H S order.toFinset t := by
  induction order generalizing t with
  | nil =>
    simpa only [forrelationTimeDerivatives, forrelationGaussianChainPartialProduct, List.toFinset_nil,
      Finset.notMem_empty, ite_false] using forrelation_gaussian_chain_character_mean_factor H S t
  | cons j rest ih =>
    obtain ⟨hj, hrest⟩ := List.nodup_cons.mp horder
    have he (s : ℝ) :
        forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) rest (Function.update t j s) =
          forrelationGaussianChainPartialProduct H S rest.toFinset (Function.update t j s) :=
      ih hrest _ (fun i hi => by
        have hin : i ≠ j := by
          intro h
          subst i
          exact hj hi
        rw [Function.update_of_ne hin]
        exact ht i (List.mem_cons.mpr (Or.inr hi)))
    simp only [forrelationTimeDerivatives, List.toFinset_cons]
    rw [funext he]
    exact (partial_product_hasDerivAt H horth S rest.toFinset t j (by simpa using hj)
      (ht j (List.mem_cons.mpr (Or.inl rfl)))).deriv

/-- The mixed time derivative commutes with any finite linear combination
of chain character expectations. -/
theorem forrelation_gaussian_chain_time_derivatives_sum {N k L : ℕ}
    (H : Matrix (Fin N) (Fin N) ℝ) (horth : Hᵀ * H = 1)
    (S : Fin L → Fin (k + 1) → Finset (Fin N)) (w : Fin L → ℝ) (order : List (Fin k))
    (horder : order.Nodup) (t : Fin k → ℝ) (ht : ∀ j ∈ order, 0 < t j) :
    forrelationTimeDerivatives (fun s => ∑ i, w i * forrelationGaussianChainCharacterMean H (S i) s) order t =
      ∑ i, w i * forrelationGaussianChainPartialProduct H (S i) order.toFinset t := by
  induction order generalizing t with
  | nil =>
    simp only [forrelationTimeDerivatives, forrelationGaussianChainPartialProduct, List.toFinset_nil,
      Finset.notMem_empty, ite_false, forrelation_gaussian_chain_character_mean_factor]
  | cons j rest ih =>
    obtain ⟨hj, hrest⟩ := List.nodup_cons.mp horder
    have he (s : ℝ) :
        forrelationTimeDerivatives (fun z => ∑ i, w i * forrelationGaussianChainCharacterMean H (S i) z)
          rest (Function.update t j s) =
        ∑ i, w i * forrelationGaussianChainPartialProduct H (S i) rest.toFinset (Function.update t j s) :=
      ih hrest _ (fun l hl => by
        have hne : l ≠ j := fun h => hj (h ▸ hl)
        rw [Function.update_of_ne hne]
        exact ht l (List.mem_cons.mpr (Or.inr hl)))
    simp only [forrelationTimeDerivatives, List.toFinset_cons]
    rw [funext he]
    exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
      (partial_product_hasDerivAt H horth (S i) rest.toFinset t j (by simpa using hj)
        (ht j (List.mem_cons.mpr (Or.inl rfl)))).const_mul (w i))).deriv

/-- The two coordinates chosen from the adjacent blocks of a link. -/
abbrev ForrelationLinkChoice {N k : ℕ} (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) :=
  {a : Fin N // a ∈ S j.castSucc} × {b : Fin N // b ∈ S j.succ}

/-- The summand for one link and its two chosen coordinates in (5.15). -/
def forrelationGaussianLinkTerm {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) (t : ℝ) (a b : Fin N) : ℝ :=
  (H a b / (1 + t)) *
    ∫ x, forrelationSmoothedBlockMixed H (S j.castSucc) (S j.succ) a b (Real.sqrt t • x)
      ∂(stdGaussian (Row (Fin N)))

/-- Each tuple's product of single-link expectations is a single
expectation over the original Gaussian record. The chosen coordinates
may differ between the two links incident to a shared block. -/
theorem forrelation_gaussian_link_terms_integral {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (a b : Fin k → Fin N) :
    (∏ j, forrelationGaussianLinkTerm H S j (t j) (a j) (b j)) =
      (∏ j, H (a j) (b j) / (1 + t j)) *
        ∫ record : Fin k → Row (Fin N),
          ∏ j : Fin k, forrelationSmoothedBlockMixed H (S j.castSucc) (S j.succ)
            (a j) (b j) (forrelationScaledRows t record j)
          ∂(Measure.pi fun _ : Fin k => stdGaussian (Row (Fin N))) := by
  simp only [forrelationGaussianLinkTerm, Finset.prod_mul_distrib]
  congr 1
  exact (integral_fintype_prod_eq_prod (fun j x =>
    forrelationSmoothedBlockMixed H (S j.castSucc) (S j.succ) (a j) (b j) (Real.sqrt (t j) • x))).symm

private theorem link_derivative_sum {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (S : Fin (k + 1) → Finset (Fin N)) (j : Fin k) (t : ℝ) :
    forrelationGaussianLinkDerivative H S j t =
      ∑ ab : ForrelationLinkChoice S j, forrelationGaussianLinkTerm H S j t ab.1.val ab.2.val := by
  rw [Fintype.sum_prod_type]
  unfold forrelationGaussianLinkDerivative
  simp only [Finset.mul_sum]
  rw [← Finset.sum_attach (S j.castSucc)]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_attach (S j.succ)]
  apply Finset.sum_congr rfl
  intro b _
  unfold forrelationGaussianLinkTerm
  rw [div_eq_mul_inv]
  ring

/-- The full mixed time derivative is the tuple expansion (5.15),
on the same independent-row law as the rounded positive distribution. -/
theorem forrelation_gaussian_chain_full_derivative {N k : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (horth : Hᵀ * H = 1) (S : Fin (k + 1) → Finset (Fin N)) (t : Fin k → ℝ) (ht : ∀ j, 0 < t j) :
    forrelationTimeDerivatives (forrelationGaussianChainCharacterMean H S) (List.finRange k) t =
      ∑ a : (j : Fin k) → ForrelationLinkChoice S j,
        ∏ j, forrelationGaussianLinkTerm H S j (t j) (a j).1.val (a j).2.val := by
  rw [forrelation_gaussian_chain_time_derivatives H horth S _ (List.nodup_finRange k)
    t (fun j _ => ht j)]
  have hall : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  simp only [forrelationGaussianChainPartialProduct, hall, Finset.mem_univ, ite_true, link_derivative_sum]
  exact Fintype.prod_sum _

end
end
end QuantumMachineLearning.Papers.MassiveData26
