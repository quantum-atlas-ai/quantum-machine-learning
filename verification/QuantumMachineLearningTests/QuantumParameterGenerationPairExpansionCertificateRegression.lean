import QuantumMachineLearning.QuantumParameterGeneration.PairExpansionCertificate

/-! Literal consumers of the signed expansion, endpoint formulas, and original record scale. -/
set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical

example {ι : Type*} (s : Finset ι) (B h d H D : ι → ℝ)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hh : ∀ i ∈ s, |h i| ≤ H i) (hD : ∀ i ∈ s, d i ≤ D i) :
    |(∏ i ∈ s, (B i + 2 * h i + d i)) -
        2 * (∏ i ∈ s, (B i + h i)) + ∏ i ∈ s, B i| ≤
      (∏ i ∈ s, (B i + 2 * H i + D i)) -
        2 * (∏ i ∈ s, (B i + H i)) + ∏ i ∈ s, B i :=
  productExpansion_abs_le s B h d H D hB hd hh hD

example (la ra lb rb lc rc a b c u v w : ℝ)
    (ha : la ≤ a ∧ a ≤ ra) (hb : lb ≤ b ∧ b ≤ rb) (hc : lc ≤ c ∧ c ≤ rc) :
    |u * (a - u) + v * (b - v) + w * (c - w)| ≤
      max |min (u * (la - u)) (u * (ra - u)) +
          min (v * (lb - v)) (v * (rb - v)) + min (w * (lc - w)) (w * (rc - w))|
        |max (u * (la - u)) (u * (ra - u)) +
          max (v * (lb - v)) (v * (rb - v)) + max (w * (lc - w)) (w * (rc - w))| ∧
      (a - u) ^ 2 + (b - v) ^ 2 + (c - w) ^ 2 ≤
        max ((la - u) ^ 2) ((ra - u) ^ 2) +
          max ((lb - v) ^ 2) ((rb - v) ^ 2) + max ((lc - w) ^ 2) ((rc - w) ^ 2) :=
  pairBox_local_bounds la ra lb rb lc rc a b c u v w ha hb hc

example {ι : Type*} [Fintype ι] (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |u i * (a i - u i) + v i * (b i - v i) + w i * (c i - w i)| ≤ H i)
    (hd : ∀ i, (a i - u i) ^ 2 + (b i - v i) ^ 2 + (c i - w i) ^ 2 ≤ D i) :
    (∏ i, (1 + a i * a i + b i * b i + c i * c i)) -
      2 * (∏ i, (1 + a i * u i + b i * v i + c i * w i)) +
      (∏ i, (1 + u i * u i + v i * v i + w i * w i)) ≤
    (∏ i, (1 + u i ^ 2 + v i ^ 2 + w i ^ 2 + 2 * H i + D i)) -
      2 * (∏ i, (1 + u i ^ 2 + v i ^ 2 + w i ^ 2 + H i)) +
      ∏ i, (1 + u i ^ 2 + v i ^ 2 + w i ^ 2) :=
  pairKernelContrast_le_expansion a b c u v w H D hh hd

-- Empty, one-block, and two-block interfaces are not excluded by hidden cardinality assumptions.
example (u v w H D : Fin 0 → ℝ) : pairExpansionBound u v w H D = 0 := by
  norm_num [pairExpansionBound]

example (u v w H D : Fin 1 → ℝ) : pairExpansionBound u v w H D = D 0 := by
  simp [pairExpansionBound]
  ring

example (u v w H D : Fin 2 → ℝ) :
    pairExpansionBound u v w H D =
      pairFitEnergy (u 0) (v 0) (w 0) * D 1 +
      pairFitEnergy (u 1) (v 1) (w 1) * D 0 +
      2 * H 0 * H 1 + 2 * H 0 * D 1 + 2 * H 1 * D 0 + D 0 * D 1 := by
  simp [pairExpansionBound, Fin.prod_univ_succ]
  ring

-- The fitted value 2 lies outside [0,1]; only truth membership is required.
example : |pairLinearError (1 / 2) 0 0 2 0 0| ≤ pairBoxH 0 1 0 0 0 0 2 0 0 ∧
    pairSquaredError (1 / 2) 0 0 2 0 0 ≤ pairBoxD 0 1 0 0 0 0 2 0 0 :=
  pairBox_local_bounds 0 1 0 0 0 0 (1 / 2) 0 0 2 0 0
    (by norm_num) (by norm_num) (by norm_num)

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |u i * (a i - u i) + v i * (b i - v i) + w i * (c i - w i)| ≤ H i)
    (hd : ∀ i, (a i - u i) ^ 2 + (b i - v i) ^ 2 + (c i - w i) ^ 2 ≤ D i) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
      (Fintype.card X : ℝ)) ≤
      Real.sqrt ((∏ i, (1 + u i ^ 2 + v i ^ 2 + w i ^ 2 + 2 * H i + D i)) -
        2 * (∏ i, (1 + u i ^ 2 + v i ^ 2 + w i ^ 2 + H i)) +
        ∏ i, (1 + u i ^ 2 + v i ^ 2 + w i ^ 2)) /
        ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) :=
  pairRecordProb_rms_le_expansion e a b c u v w H D hh hd

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤
      Real.sqrt (pairBoxExpansionBound la ra lb rb lc rc u v w) /
        ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) :=
  pairRecordProb_rms_le_boxExpansion e la ra lb rb lc rc a b c u v w ha hb hc

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (f : X → ℝ) (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    (∑ x, f x * (pairRecordProb e a b c x - pairRecordProb e u v w x)) ^ 2 ≤
      ((∑ x, (f x) ^ 2) / ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y)) *
        pairBoxExpansionBound la ra lb rb lc rc u v w :=
  pairRecordProb_readout_sq_le_boxExpansion e la ra lb rb lc rc a b c u v w f ha hb hc

-- Literal squared normalization consumed by the numerical rms2 comparison.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) :
    ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) ^ 2 *
      ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) = pairKernelContrast a b c u v w :=
  pairRecordProb_scaled_mean_sq_eq e a b c u v w

example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |u i * (a i - u i) + v i * (b i - v i) + w i * (c i - w i)| ≤ H i)
    (hd : ∀ i, (a i - u i) ^ 2 + (b i - v i) ^ 2 + (c i - w i) ^ 2 ≤ D i) :
    ((4 : ℝ) ^ Fintype.card ι * Fintype.card Y) *
      Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤ Real.sqrt (pairExpansionBound u v w H D) :=
  pairRecordProb_scaled_rms_le_expansion e a b c u v w H D hh hd

-- Safe minimum must be justified by two bounds on the same kernel.
example {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w H D : ι → ℝ) (Q : ℝ)
    (hh : ∀ i, |pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)| ≤ H i)
    (hd : ∀ i, pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i) ≤ D i)
    (hQ : pairKernelContrast a b c u v w ≤ Q) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤
      Real.sqrt (min Q (pairExpansionBound u v w H D)) / pairRecordScale ι Y :=
  pairRecordProb_rms_le_of_kernel_le e a b c u v w _
    (pairKernelContrast_le_safeMin a b c u v w H D Q hh hd hQ)

#print axioms productExpansion_abs_le
#print axioms pairBox_local_bounds
#print axioms pairKernelContrast_abs_le_expansion
#print axioms pairRecordProb_rms_le_boxExpansion
#print axioms pairRecordProb_readout_sq_le_boxExpansion
#print axioms pairRecordProb_scaled_mean_sq_eq
#print axioms pairRecordProb_scaled_rms_le_expansion

end Qatlib.QuantumParameterGeneration
