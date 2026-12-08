module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.AbsoluteContraction
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-!
# Scalar complexity of a trainable single-hidden-layer ReLU encoder

The Euclidean input ball, hidden row norm and output absolute row sum are
charged explicitly; the hidden width and input dimension do not enter.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A valid normalized hidden row, including the zero row. -/
public abbrev BallRow (E : Type*) [NormedAddCommGroup E] := {w : E // ‖w‖ ≤ 1}

instance : Nonempty (BallRow E) := ⟨⟨0,by simp⟩⟩

/-- Evaluate a linear hidden unit before activation. -/
@[expose] public noncomputable def rawRow (x : E) (w : BallRow E) : ℝ := inner ℝ (w:E) x

/-- Pointwise boundedness of the linear encoder on the unit ball. -/
public theorem rawRow_abs (x : E) (hx : ‖x‖≤1) (w : BallRow E) : |rawRow x w| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans (by simpa using mul_le_mul w.2 hx (norm_nonneg _) zero_le_one)

/-- An absolute signed linear supremum on the actual Euclidean record is
bounded by its empirical second moment, independently of the input dimension. -/
public theorem absoluteWidth_raw {n : ℕ} (x : Fin n → E) :
    absoluteWidth (fun i => rawRow (x i)) ≤ Real.sqrt (∑ i, ‖x i‖^2) := by
  let V := fun (σ : Fin n → Bool) => ∑ i, fairSign (σ i) • x i
  have point (σ : Fin n → Bool) :
      signTop (fun w : BallRow E => |∑ i, fairSign (σ i)*rawRow (x i) w|) ≤ ‖V σ‖ := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨w,rfl⟩
    change |∑ i, fairSign (σ i)*inner ℝ (w:E) (x i)| ≤ _
    rw [← show inner ℝ (w:E) (V σ) = ∑ i, fairSign (σ i)*inner ℝ (w:E) (x i) by
      simp [V, inner_sum, real_inner_smul_right]]
    have hw := mul_le_mul_of_nonneg_right w.2 (norm_nonneg (V σ))
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [one_mul] using hw)
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun σ : Fin n → Bool => ‖V σ‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Fintype.expect_one,V,signed_sum_norm_second_moment] at h
  refine (Finset.expect_le_expect (s := Finset.univ) (fun σ _ => point σ)).trans ?_
  exact le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm)
    (Real.sqrt_nonneg _)

/-- The hidden layer is a finite list whose length may vary during training.
The output has zero bias, an absolute coefficient sum at most r, and each
hidden row of Euclidean norm at most one. -/
public abbrev ReluAngle (E : Type*) [NormedAddCommGroup E] (r : ℝ) :=
  {l : List (ℝ × BallRow E) // (l.map fun a => |a.1|).sum ≤ r}

/-- The actual scalar output before a Pauli-angle upload. -/
@[expose] public noncomputable def reluValue {r : ℝ} (x : E) (f : ReluAngle E r) : ℝ :=
  (f.1.map fun a => a.1 * max 0 (rawRow x a.2)).sum

/-- A signed linear combination of hidden activations is bounded by the
absolute coefficient sum times the common bound on a single unit. -/
private theorem mix_abs {P : Type*} (l : List (ℝ × P)) (f : P → ℝ) {K : ℝ}
    (h : ∀ w, |f w| ≤ K) :
    |(l.map fun a => a.1*f a.2).sum| ≤ (l.map fun a => |a.1|).sum * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,add_mul]
    exact (abs_add_le _ _).trans (add_le_add ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (h _) (abs_nonneg _))) ih)

/-- The network's pointwise amplitude is bounded on the whole unit ball, for
every possible hidden width and every tied-parameter specialization. -/
public theorem reluValue_abs {r : ℝ} (x : E) (hx : ‖x‖≤1) (f : ReluAngle E r) :
    |reluValue x f| ≤ r := by
  have hb (w : BallRow E) : |max 0 (rawRow x w)| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le zero_le_one (le_abs_self _ |>.trans (rawRow_abs x hx w))
  simpa [reluValue] using (mix_abs f.1 _ hb).trans (mul_le_mul_of_nonneg_right f.2 zero_le_one)

/-- Width-free absolute signed complexity of the entire neural encoder on the
actual input record. Dividing by n gives at most 2r/sqrt(n) on unit-norm data. -/
public theorem absoluteWidth_relu {n : ℕ} (x : Fin n → E) (hx : ∀ i, ‖x i‖≤1) {r : ℝ} (hr : 0≤r) :
    absoluteWidth (fun i => @reluValue E _ _ r (x i)) ≤ 2*r*Real.sqrt (∑ i, ‖x i‖^2) := by
  let : Nonempty (ReluAngle E r) := ⟨⟨[], by simpa using hr⟩⟩
  let act : Fin n → BallRow E → ℝ := fun i (w : BallRow E) => max 0 (rawRow (x i) w)
  have ha (i) (w : BallRow E) : |act i w| ≤ 1 := by
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le zero_le_one ((le_abs_self _).trans (rawRow_abs _ (hx i) w))
  have hsign (σ : Fin n → Bool) (w : BallRow E) :
      |∑ i, fairSign (σ i)*act i w| ≤ signTop (fun z => |∑ i, fairSign (σ i)*act i z|) := by
    refine le_csSup ?_ ⟨w,rfl⟩
    refine ⟨∑ _ : Fin n, (1:ℝ),?_⟩
    rintro _ ⟨z,rfl⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    cases h : σ i <;> simpa [h,fairSign] using ha i z
  have hsum (l : List (ℝ × BallRow E)) (σ : Fin n → Bool) :
      (∑ i, fairSign (σ i)*(l.map (fun a => a.1*act i a.2)).sum) =
        (l.map fun a => a.1*(∑ i, fairSign (σ i)*act i a.2)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
  have hwidth : absoluteWidth (fun i => @reluValue E _ _ r (x i)) ≤ r*absoluteWidth act := by
    unfold absoluteWidth
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro σ _
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨f,rfl⟩
    change |∑ i, fairSign (σ i)*(f.1.map fun a => a.1*act i a.2).sum| ≤ _
    rw [hsum]
    exact (mix_abs f.1 _ (hsign σ)).trans (mul_le_mul_of_nonneg_right f.2
      ((abs_nonneg _).trans (hsign σ (Classical.ofNonempty : BallRow E))))
  have lip (a b : ℝ) : |max 0 a-max 0 b| ≤ |a-b| := by
    simpa using abs_max_sub_max_le_max (0:ℝ) a 0 b
  have hc := absoluteWidth_contraction (fun i => rawRow (x i)) zero_le_one
    (fun i => rawRow_abs _ (hx i)) (max 0) (by simp) lip
  calc
    _ ≤ r * absoluteWidth act := hwidth
    _ ≤ r * (2 * absoluteWidth (fun i => rawRow (x i))) := mul_le_mul_of_nonneg_left hc hr
    _ ≤ r * (2 * Real.sqrt (∑ i, ‖x i‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (absoluteWidth_raw x) (by norm_num)) hr
    _ = _ := by ring

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
