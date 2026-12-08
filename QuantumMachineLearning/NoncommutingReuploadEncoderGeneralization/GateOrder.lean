module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
set_option warningAsError true

/-!
# Propagation of the actual Fourier coefficients of a moved gate bank

For a finite upload expansion and a list of input-independent maps the
commutator telescopes in the algebra of the maps. A single marked gate
contributes its measured coefficient defect, with each other factor charged
exactly once. This statement also applies to transfer matrices.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- Weighted sum of norms of the Fourier coefficients of the paired order
difference; the finite index may also be an uncollected list of frequencies. -/
@[expose] public noncomputable def orderMass {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (upload : ι → A) (g : A) : ℝ :=
  ∑ j, weight j * ‖g * upload j - upload j * g‖

/-- Local defect at each position is multiplied by the norms of all other
gates. The recursive expression also covers zero operators and repeated gates. -/
@[expose] public noncomputable def bankDefects (d : A → ℝ) : List A → ℝ
  | [] => 0
  | g :: gs => ‖g‖ * bankDefects d gs + d g * (gs.map fun a => ‖a‖).prod

/-- The uncollected norm product bounds the norm of the composed gates. -/
private theorem bankNorm (gs : List A) : ‖gs.prod‖ ≤ (gs.map fun a => ‖a‖).prod := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    change ‖g * gs.prod‖ ≤ ‖g‖ * _
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

/-- The actual difference of the two products, summed across all upload modes,
is controlled by a single insertion of the local commutator at every position. -/
public theorem orderMass_bank_le {ι : Type*} [Fintype ι] (weight : ι → ℝ)
    (hw : ∀ j, 0 ≤ weight j) (upload : ι → A) (gs : List A) :
    orderMass weight upload gs.prod ≤ bankDefects (orderMass weight upload) gs := by
  induction gs with
  | nil => simp [orderMass, bankDefects]
  | cons g gs ih =>
    have hp (j : ι) : weight j * ‖(g * gs.prod) * upload j - upload j * (g * gs.prod)‖ ≤
        ‖g‖ * (weight j * ‖gs.prod * upload j - upload j * gs.prod‖) +
        (weight j * ‖g * upload j - upload j * g‖) * (gs.map fun a => ‖a‖).prod := by
      have idn : (g * gs.prod) * upload j - upload j * (g * gs.prod) =
        g * (gs.prod * upload j - upload j * gs.prod) + (g * upload j - upload j * g) * gs.prod := by
        noncomm_ring
      rw [idn]
      have hn : ‖g * (gs.prod * upload j - upload j * gs.prod) +
          (g * upload j - upload j * g) * gs.prod‖ ≤
          ‖g‖ * ‖gs.prod * upload j - upload j * gs.prod‖ +
          ‖g * upload j - upload j * g‖ * (gs.map fun a => ‖a‖).prod :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (bankNorm gs) (norm_nonneg _))))
      calc
        _ ≤ weight j * _ := mul_le_mul_of_nonneg_left hn (hw j)
        _ = _ := by ring
    calc
      _ ≤ ∑ j, (‖g‖ * (weight j * ‖gs.prod * upload j - upload j * gs.prod‖) +
              (weight j * ‖g * upload j - upload j * g‖) * (gs.map fun a => ‖a‖).prod) :=
        Finset.sum_le_sum fun j _ => hp j
      _ = ‖g‖ * orderMass weight upload gs.prod +
            orderMass weight upload g * (gs.map fun a => ‖a‖).prod := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        rfl
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg g)) le_rfl

omit [NormOneClass A] in
/-- A bank commuting coefficientwise with the upload has exactly zero
order-difference mass, independently of its norm or its length. -/
public theorem orderMass_bank_zero {ι : Type*} [Fintype ι] (weight : ι → ℝ)
    (upload : ι → A) (gs : List A) (h : ∀ g ∈ gs, ∀ j, Commute g (upload j)) :
    orderMass weight upload gs.prod = 0 := by
  have c (j : ι) : Commute gs.prod (upload j) := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      exact (h g (by simp) j).mul_left (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
  simp [orderMass, fun j => (c j).eq]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
