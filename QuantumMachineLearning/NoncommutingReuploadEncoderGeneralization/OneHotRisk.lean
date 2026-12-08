module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.ConditionalOverlap
public import QuantumMachineLearning.HybridNeuralEncoderGeneralization.TrainingOnlyObstruction

set_option autoImplicit false
set_option warningAsError true

/-!
# Uniform-population risk for the strongly coupled two-upload circuit

The coordinate selected by a one-hot input can occupy any control wire.
The fitted diagonal encoder assigns angle zero to visited coordinates and
angle π/2 to the others; the loss is the positive part of the target Y score.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open QuantumMachineLearning.HybridNeuralEncoderGeneralization

/-- The exact product of the conditional-overlap factors on a one-hot input,
with the same diagonal angle row used in both encoding layers. -/
@[expose] public noncomputable def strongScore {m : ℕ} (row : Fin m → ℝ) (i : Fin m) : ℝ :=
  (∏ j : Fin m, factor (if j = i then row i else 0) (if j = i then row i else 0)
    (Real.pi / 2) (Real.pi / 2)).im

/-- In even width the other controls contribute an odd number of minus signs,
independently of the position of the active wire. -/
public theorem strongScore_eq (k : ℕ) (row : Fin (2*k+2) → ℝ) (i : Fin (2*k+2)) :
    strongScore row i = Real.sin (row i) ^ 2 := by
  classical
  let f := fun j : Fin (2*k+2) =>
    factor (if j = i then row i else 0) (if j = i then row i else 0)
      (Real.pi / 2) (Real.pi / 2)
  have hprod : (∏ j ∈ Finset.univ.erase i, f j) =
      (List.replicate (2*k+1) (factor 0 0 (Real.pi/2) (Real.pi/2))).prod := by
    calc
      _ = ∏ _j ∈ Finset.univ.erase i, factor 0 0 (Real.pi/2) (Real.pi/2) := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [f, (Finset.mem_erase.mp hj).1]
      _ = _ := by
        rw [Finset.prod_const, List.prod_replicate, Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
  change (∏ j, f j).im = _
  rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i), hprod]
  simpa [f] using oneHotReadout k (row i)

/-- The trained diagonal row has Euclidean operator norm at most π/2 because
all its individual entries belong to this fixed interval. -/
@[expose] public noncomputable def fittedAngle {m N : ℕ} (sample : Fin N → Fin m) (i : Fin m) : ℝ :=
  if i ∈ seen sample then 0 else Real.pi / 2

/-- Every chosen row coefficient satisfies the same predeclared angle bound. -/
public theorem fittedAngle_mem {m N : ℕ} (sample : Fin N → Fin m) (i : Fin m) :
    fittedAngle sample i ∈ Set.Icc 0 (Real.pi / 2) := by
  unfold fittedAngle
  split <;> constructor <;> first | exact le_rfl | positivity

/-- Positive-part loss of the fitted target Y score is the unseen-atom indicator. -/
public theorem fittedLoss_eq (k N : ℕ) (sample : Fin N → Fin (2*k+2)) (i : Fin (2*k+2)) :
    max 0 (strongScore (fittedAngle sample) i) =
      (if i ∈ seen sample then 0 else 1) := by
  rw [strongScore_eq]
  by_cases h : i ∈ seen sample <;> simp [fittedAngle, h, Real.sin_pi_div_two]

/-- For every ordered training sequence, including repetitions, the bounded
positive-part loss interpolates, while the uniform population risk is at least
one minus the sample count divided by the circuit width. -/
public theorem fitted_risks (k N : ℕ) (sample : Fin N → Fin (2*k+2)) :
    (∑ j, max 0 (strongScore (fittedAngle sample) (sample j))) / (N : ℝ) = 0 ∧
    1 - (N : ℝ) / (2*k+2 : ℕ) ≤
      (∑ i, max 0 (strongScore (fittedAngle sample) i)) / (2*k+2 : ℕ) := by
  have hl (i : Fin (2*k+2)) :
      max 0 (strongScore (fittedAngle sample) i) =
        positiveLoss (score sample (oneHot i)) := by
    rw [fittedLoss_eq, loss_oneHot]
  simp_rw [hl]
  exact ⟨empiricalRisk_eq_zero sample,
    populationRisk_lower sample (by omega)⟩

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
