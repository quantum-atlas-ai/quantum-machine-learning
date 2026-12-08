module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.MeasuredRisk

set_option autoImplicit false
set_option warningAsError true

/-!
# Weighted Fourier certificates for complex functions of the occurrence angles

Certificates retain the exact finite list, radius, and degree. Addition and
multiplication propagate these data before taking a supremum over the angle
class. The elementary sine and cosine each cost precisely one exponential
weight regardless of whether the data rows are later tied.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped Classical
variable {m : ℕ}

/-- Complex evaluation, to be measured in either quadrature at the end. -/
@[expose] public noncomputable def occEval (p : OccurrenceAtoms m) (z : Fin m → ℝ) : ℂ :=
  (p.map fun a => a.1*rotationPhase (dotAngle a.2 z)).sum

/-- Uniform degree-limited mass certificate on the symbolic angle space. -/
@[expose] public def Expands (t : ℝ) (D : ℕ) (M : ℝ) (f : (Fin m → ℝ) → ℂ) : Prop :=
  ∃ p : OccurrenceAtoms m, (∀ z, occEval p z = f z) ∧ occurrenceMass t p ≤ M ∧
    ∀ a ∈ p, occurrenceDegree a.2 ≤ D

/-- Degree and mass slack can always be increased. -/
public theorem Expands.weaken {t M B : ℝ} {D E : ℕ} {f : (Fin m → ℝ) → ℂ}
    (h : Expands t D M f) (hm : M≤B) (hd : D≤E) : Expands t E B f := by
  obtain ⟨p,he,ha,hp⟩ := h
  exact ⟨p,he,ha.trans hm,fun a hin => (hp a hin).trans (by exact_mod_cast hd)⟩

/-- Constant functions have exact mass equal to their modulus. -/
public theorem expands_const (m : ℕ) (t : ℝ) (a : ℂ) :
    Expands t 0 ‖a‖ (fun _ : Fin m → ℝ => a) := by
  refine ⟨[(a,0)],?_,?_,?_⟩
  · simp [occEval,dotAngle,rotationPhase]
  · simp [occurrenceMass,occurrenceDegree]
  · intro u hu; obtain rfl := List.mem_singleton.mp hu; simp [occurrenceDegree]

/-- Sums are represented by concatenation of the two finite frequency lists. -/
public theorem Expands.add {t A B : ℝ} {D : ℕ} {f g : (Fin m → ℝ) → ℂ}
    (h : Expands t D A f) (k : Expands t D B g) : Expands t D (A+B) (fun z => f z+g z) := by
  obtain ⟨p,e₁,m₁,d₁⟩ := h
  obtain ⟨q,e₂,m₂,d₂⟩ := k
  refine ⟨p++q,?_,?_,?_⟩
  · intro z; simpa [occEval] using congrArg₂ (·+·) (e₁ z) (e₂ z)
  · simpa [occurrenceMass] using add_le_add m₁ m₂
  · intro a ha; exact (List.mem_append.mp ha).elim (d₁ a) (d₂ a)

/-- Multiplication by any complex constant preserves frequencies. -/
public theorem Expands.scale {t A : ℝ} {D : ℕ} {f : (Fin m → ℝ) → ℂ}
    (h : Expands t D A f) (c : ℂ) : Expands t D (‖c‖*A) (fun z => c*f z) := by
  obtain ⟨p,he,hm,hd⟩ := h
  let q := p.map fun a => (c*a.1,a.2)
  refine ⟨q,?_,?_,?_⟩
  · intro z
    change occEval q z = c*f z
    rw [← he z]
    simp only [occEval,q,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]
  · have eq : occurrenceMass t q = ‖c‖*occurrenceMass t p := by
      simp only [occurrenceMass,q,List.map_map,Function.comp_def,norm_mul,mul_assoc,List.sum_map_mul_left]
    exact eq.trans_le (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
  · intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha; exact hd b hb

/-- Multiplication of a term with an entire list is a frequency translation. -/
@[expose] public noncomputable def shiftAtoms (a : ℂ × (Fin m → ℤ)) (p : OccurrenceAtoms m) :
    OccurrenceAtoms m := p.map fun b => (a.1*b.1, a.2+b.2)

private theorem shift_formula (a : ℂ × (Fin m → ℤ)) (p : OccurrenceAtoms m) (z : Fin m → ℝ) :
    occEval (shiftAtoms a p) z = (a.1*rotationPhase (dotAngle a.2 z))*occEval p z := by
  have phase (ν : Fin m → ℤ) : rotationPhase (dotAngle (a.2+ν) z) =
      rotationPhase (dotAngle a.2 z)*rotationPhase (dotAngle ν z) := by
    simp [dotAngle,add_mul,Finset.sum_add_distrib,rotationPhase,Complex.exp_add]
  induction p with
  | nil => simp [occEval,shiftAtoms]
  | cons b p ih =>
    change (a.1*b.1)*rotationPhase _ + occEval (shiftAtoms a p) z = _*(_ + occEval p z)
    rw [phase,ih]
    ring

private theorem degree_add (a b : Fin m → ℤ) :
    occurrenceDegree (a+b) ≤ occurrenceDegree a+occurrenceDegree b := by
  simp only [occurrenceDegree,Pi.add_apply,Int.cast_add,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => abs_add_le _ _

private theorem shift_cost {t : ℝ} (ht : 0≤t) (a : ℂ × (Fin m → ℤ)) (p : OccurrenceAtoms m) :
    occurrenceMass t (shiftAtoms a p) ≤ (‖a.1‖*Real.exp (t*occurrenceDegree a.2))*occurrenceMass t p := by
  induction p with
  | nil => simp [occurrenceMass,shiftAtoms]
  | cons b p ih =>
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (degree_add a.2 b.2) ht)
    rw [mul_add,Real.exp_add] at he
    change ‖a.1*b.1‖*Real.exp _ + occurrenceMass t (shiftAtoms a p) ≤ _*(_+occurrenceMass t p)
    rw [norm_mul,mul_add]
    refine add_le_add ?_ ih
    calc
      _ ≤ (‖a.1‖*‖b.1‖)*(Real.exp (t*occurrenceDegree a.2)*Real.exp (t*occurrenceDegree b.2)) :=
        mul_le_mul_of_nonneg_left he (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring

/-- Fourier products add maximum degrees and multiply mass budgets. -/
public theorem Expands.mul {t A B : ℝ} {D E : ℕ} {f g : (Fin m → ℝ) → ℂ}
    (ht : 0≤t) (h : Expands t D A f) (k : Expands t E B g) :
    Expands t (D+E) (A*B) (fun z => f z*g z) := by
  obtain ⟨p,ep,mp,dp⟩ := h
  obtain ⟨q,eq,mq,dq⟩ := k
  let product := fun (l : OccurrenceAtoms m) => l.flatMap fun a => shiftAtoms a q
  refine ⟨product p,?_,?_,?_⟩
  · intro z
    change occEval (product p) z = f z*g z
    rw [← ep z,← eq z]
    clear ep mp dp
    induction p with
    | nil => simp [product,occEval]
    | cons a l ih =>
      have add (p q : OccurrenceAtoms m) : occEval (p++q) z = occEval p z+occEval q z := by simp [occEval]
      change occEval (shiftAtoms a q ++ product l) z = (_ + occEval l z)*occEval q z
      rw [add,shift_formula,ih]; ring
  · have nn (v : OccurrenceAtoms m) : 0≤occurrenceMass t v := by
      apply List.sum_nonneg; intro a ha; obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have cost (v : OccurrenceAtoms m) : occurrenceMass t (product v) ≤ occurrenceMass t v*occurrenceMass t q := by
      induction v with
      | nil => simp [product,occurrenceMass]
      | cons a l ih =>
        simpa [product,occurrenceMass,add_mul] using add_le_add (shift_cost ht a q) ih
    exact (cost p).trans (mul_le_mul mp mq (nn q) ((nn p).trans mp))
  · intro a ha
    obtain ⟨b,hb,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    exact (degree_add _ _).trans (by simpa using add_le_add (dp b hb) (dq c hc))

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
