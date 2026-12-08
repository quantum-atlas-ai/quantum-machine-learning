module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.NonlinearFourier
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.OccurrenceComplexity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

set_option autoImplicit false
set_option warningAsError true

/-!
# Integer occurrence frequencies decode to signed repetitions of actual encoder rows

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open scoped BigOperators

/-- Expand an integer coefficient into precisely its absolute number of signed occurrences. -/
@[expose] public def copies {H : Type*} (a : ℤ × H) : List (Bool × H) :=
  match a.1 with
  | .ofNat k => List.replicate k (true,a.2)
  | .negSucc k => List.replicate (k+1) (false,a.2)

/-- The length of a signed integer expansion is its absolute degree. -/
private theorem copies_length {H : Type*} (z : ℤ) (h : H) :
    (copies (z,h)).length = z.natAbs := by cases z <;> simp [copies]

/-- Signed copies give the original angle multiplied by its signed integer frequency. -/
private theorem copies_sum {H : Type*} (z : ℤ) (h : H) (v : H → ℝ) :
    ((copies (z,h)).map fun a => fairSign a.1 * v a.2).sum = (z:ℝ)*v h := by
  cases z <;> simp [copies,fairSign,nsmul_eq_mul]
  all_goals ring

/-- The ordered expansion of all occurrence frequencies. -/
@[expose] public def wordRows {H : Type*} {m : ℕ} (ν : Fin m → ℤ) (row : Fin m → H) :
    List (Bool × H) := (List.ofFn fun j => (ν j,row j)).flatMap copies

/-- Fixed-position words evaluate to the exact original dot product. -/
public theorem wordRows_sum {H : Type*} {m : ℕ} (ν : Fin m → ℤ) (row : Fin m → H) (v : H → ℝ) :
    ((wordRows ν row).map fun a => fairSign a.1*v a.2).sum = ∑ j, (ν j:ℝ) * v (row j) := by
  have h (l : List (ℤ × H)) : ((l.flatMap copies).map fun a => fairSign a.1*v a.2).sum =
      (l.map fun a => (a.1:ℝ)*v a.2).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rcases a with ⟨z,a⟩
      simp [ih,copies_sum]
  rw [wordRows,h,List.map_ofFn,Fin.sum_ofFn]
  rfl

/-- Decoding an integer-frequency vector retains its degree without charging
the ambient number of encoder parameters. -/
public theorem wordRows_degree {H : Type*} {m : ℕ} (ν : Fin m → ℤ) (row : Fin m → H) :
    ((wordRows ν row).length : ℝ) = occurrenceDegree ν := by
  have h (l : List (ℤ × H)) : ((l.flatMap copies).length : ℝ) =
      (l.map fun a => |(a.1:ℝ)|).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rcases a with ⟨z,a⟩
      simp only [List.flatMap_cons, List.length_append, Nat.cast_add, ih, copies_length,
        List.map_cons, List.sum_cons]
      simp
  rw [wordRows,h,List.map_ofFn,Fin.sum_ofFn,occurrenceDegree]
  rfl

/-- Actual permitted row choices substitute the same scalar function whenever
a symbolic occurrence is repeated. -/
@[expose] public def toWords {H : Type*} {m : ℕ} (row : Fin m → H) (p : OccurrenceAtoms m) :
    List (WordAtom H) := p.map fun a =>
  let w := wordRows a.2 row
  ⟨a.1,w.length,w.get⟩

/-- Decoded sine and cosine atoms recover the measured occurrence polynomial
on every input, including non-affine scalar row functions. -/
public theorem wordScore_occurrence {X H : Type*} {m : ℕ} (row : Fin m → H)
    (p : OccurrenceAtoms m) (v : X → H → ℝ) (x : X) :
    wordScore v (toWords row p) x = occurrenceScore p (fun j => v x (row j)) := by
  have hphase (ν : Fin m → ℤ) :
      (∑ j : Fin (wordRows ν row).length,
        fairSign ((wordRows ν row).get j).1 * v x ((wordRows ν row).get j).2) =
        ∑ j, (ν j:ℝ)*v x (row j) := by
    rw [← Fin.sum_ofFn]
    have eqn := List.ofFn_getElem_eq_map (wordRows ν row) (fun a => fairSign a.1 * v x a.2)
    exact (congrArg List.sum eqn).trans (wordRows_sum ν row (v x))
  induction p with
  | nil => simp [toWords,wordScore,occurrenceScore]
  | cons a p ih =>
    change atomScore v _ x + wordScore v (toWords row p) x = (_ + _ : ℂ).re
    rw [ih,Complex.add_re]
    congr 1
    simp only [atomScore,hphase]
    simp [rotationPhase,Complex.mul_re,Complex.exp_re,Complex.exp_im]

/-- The decaying geometric weight in the word theorem gives precisely the
exponential Fourier mass in the formal occurrence-angle coordinates. -/
public theorem wordMass_occurrence {H : Type*} {m : ℕ} (row : Fin m → H) (p : OccurrenceAtoms m)
    (t : ℝ) : wordMass (Real.exp (-t)) (toWords row p) = occurrenceMass t p := by
  induction p with
  | nil => simp [wordMass,toWords,occurrenceMass]
  | cons a p ih =>
    change ‖a.1‖/Real.exp (-t)^(wordRows a.2 row).length + wordMass _ (toWords row p) =
      ‖a.1‖ * Real.exp (t*occurrenceDegree a.2) + occurrenceMass t p
    rw [ih,Real.exp_neg,inv_pow,div_inv_eq_mul,← Real.exp_nat_mul,wordRows_degree,mul_comm t]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
