module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.SameResetFamily

set_option autoImplicit false
set_option warningAsError true

/-!
# Nonvanishing signal with all m controls coupled

All gates have the same trained total budget divided by m. The m encoder
rows are still selected independently. At unit budget every control has
positive coupling. The complete interleaved Born signal exceeds 1−exp(−1)
at every positive width, while counting full-state centers still costs 2^m.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Matrix
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- Every control has positive write probability when the trained budget is
positive. Both uploads reuse all m individually fitted rows. -/
@[expose] public noncomputable def denseBank {m : ℕ} (v : EuclideanSpace ℝ ι)
    (θ : ResetSettings m) (j : Fin m) : ResetGate (EuclideanSpace ℝ ι) :=
  ⟨(θ.1:ℝ)/m,(θ.2 j:ℝ) • v,(θ.2 j:ℝ) • v⟩

/-- The physically allowed probability and row constraints hold throughout
this predeclared class. -/
public theorem denseBank_legal {m : ℕ} (hm : 0<m) (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1)
    (θ : ResetSettings m) (j : Fin m) :
    (denseBank v θ j).probability ∈ Set.Icc 0 1 ∧ ‖(denseBank v θ j).first‖≤Real.pi/2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨⟨div_nonneg θ.1.property.1 (Nat.cast_nonneg m),?_⟩,?_⟩
  · change (θ.1:ℝ)/m≤1
    exact (div_le_iff₀ (zero_lt_one.trans_le hm')).mpr (by simpa using θ.1.property.2.trans hm')
  · simpa [denseBank,norm_smul,hv,Real.norm_eq_abs,abs_of_nonneg (θ.2 j).property.1] using (θ.2 j).property.2

omit [Fintype ι] in
/-- The sum of all individual gate strengths is precisely the fitted budget
for every width. -/
public theorem denseBank_budget {m : ℕ} (hm : 0<m) (v : EuclideanSpace ℝ ι) (θ : ResetSettings m) :
    (∑ j, (denseBank v θ j).probability) = θ.1 := by
  simp [denseBank]
  field_simp

/-- Exact true Born signal of the dense unit-budget bank. The same full
model trained over all settings permits this signal at every m>0. -/
public theorem denseBank_signal {m : ℕ} (hm : 0<m) (v : EuclideanSpace ℝ ι) (hv : ‖v‖=1) :
    let gs := denseBank v (binarySetting (fun _ : Fin m => true))
    let w := List.finRange m
    1-Real.exp (-1) ≤ indexedBorn gs w 0 - indexedBorn gs w v := by
  intro gs w
  have zeros (js : List (Fin m)) : resetScore false 0 (js.map gs) = 1 := by
    induction js with
    | nil => rfl
    | cons i js ih => simp [resetScore,ih]
  have ones (js : List (Fin m)) :
      resetScore false v (js.map gs) = (1-1/(m:ℝ))^js.length := by
    induction js with
    | nil => simp [resetScore]
    | cons i js ih =>
      simp only [List.map_cons,resetScore,ih]
      simp [gs,denseBank,binarySetting,real_inner_smul_left,hv,pow_succ,mul_comm]
  rw [indexedBorn_score,indexedBorn_score,zeros,ones]
  have h := Real.one_sub_div_pow_le_exp_neg (t := 1) (n := m) (by exact_mod_cast hm)
  simpa [w] using sub_le_sub_left h 1

/-- The full-state cover counts the same preparations even when every
control couples with equal budget instead of choosing one active write. -/
public theorem denseBank_cover {m : ℕ} {C : Type} [Fintype C] (v : EuclideanSpace ℝ ι)
    (hv : ‖v‖=1) (c : C → Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ)
    (cover : ∀ θ, ∃ a, (preparedDensity (fun j => inner ℝ (denseBank v θ j).first v)-c a).traceNorm < 1/2) :
    2^m ≤ Fintype.card C := by
  apply binary_cover_count c
  intro b
  have he : preparedDensity (fun j => inner ℝ (denseBank v (binarySetting b) j).first v) = binaryPreparation b := by
    unfold binaryPreparation
    congr 1
    funext j
    cases h : b j <;> simp [denseBank,binarySetting,h,real_inner_smul_left,hv]
  simpa [he] using cover (binarySetting b)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
