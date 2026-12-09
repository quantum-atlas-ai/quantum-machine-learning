import QuantumMachineLearning.QuantumParameterGeneration.PairSpinKernel

/-! Independent literal consumers of the pair-block / full-record interface. -/
set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open scoped Classical

example {ι : Type*} [Fintype ι] (a b c u v w : ι → ℝ) :
    (∑ s : ι → Bool × Bool,
      (∏ i, (1+a i*kernelSpin (s i).1+b i*kernelSpin (s i).2+
        c i*kernelSpin (s i).1*kernelSpin (s i).2)) *
      (∏ i, (1+u i*kernelSpin (s i).1+v i*kernelSpin (s i).2+
        w i*kernelSpin (s i).1*kernelSpin (s i).2))) /
      (4:ℝ)^Fintype.card ι =
        ∏ i, (1+a i*u i+b i*v i+c i*w i) :=
  pairProductWeight_inner a b c u v w

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c : ι → ℝ)
    (h : ∀ i, 0 ≤ 1+a i+b i+c i ∧ 0 ≤ 1+a i-b i-c i ∧
      0 ≤ 1-a i+b i-c i ∧ 0 ≤ 1-a i-b i+c i) :
    (∀ x, 0 ≤ pairRecordProb e a b c x) ∧ (∑ x, pairRecordProb e a b c x = 1) :=
  pairRecordProb_is_law e a b c h

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) :
    (∑ x, (pairRecordProb e a b c x-pairRecordProb e u v w x)^2) =
      ((∏ i, (1+a i*a i+b i*b i+c i*c i)) -
        2*(∏ i, (1+a i*u i+b i*v i+c i*w i)) +
        (∏ i, (1+u i*u i+v i*v i+w i*w i))) /
      ((4:ℝ)^Fintype.card ι*Fintype.card Y) :=
  pairRecordProb_sq_dist e a b c u v w

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) (f : X → ℝ) :
    (∑ x, f x*(pairRecordProb e a b c x-pairRecordProb e u v w x))^2 ≤
      ((∑ x, (f x)^2)/((4:ℝ)^Fintype.card ι*Fintype.card Y)) *
      ((∏ i, (1+a i*a i+b i*b i+c i*c i)) -
        2*(∏ i, (1+a i*u i+b i*v i+c i*w i)) +
        (∏ i, (1+u i*u i+v i*v i+w i*w i))) :=
  pairRecordProb_readout_sq_le e a b c u v w f

-- Zero informative blocks retain the entire uniform nuisance alphabet.
example (a b c : Fin 0 → ℝ) (x : (Fin 0 → Bool × Bool) × Fin 3) :
    pairRecordProb (Equiv.refl _) a b c x = (1/3:ℝ) := by
  simp [pairRecordProb,pairProductWeight,pairRecordScale]

-- Boundary law with perfect positive correlation: two of four masses are zero.
example : pairSpinAdmissible 0 0 1 := by norm_num [pairSpinAdmissible]
example : pairSpinWeight 0 0 1 (false,true) = 0 := by
  norm_num [pairSpinWeight,kernelSpin]
example : pairSpinWeight 0 0 1 (false,false) = 2 := by
  norm_num [pairSpinWeight,kernelSpin]

#print axioms pairProductWeight_inner
#print axioms pairProductWeight_sq_dist
#print axioms pairRecordProb_is_law
#print axioms pairRecordProb_sq_dist
#print axioms pairSpinWeight_factorized
#print axioms pairRecordProb_readout_sq_le
end Qatlib.QuantumParameterGeneration
