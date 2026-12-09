module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaPermutationTrace
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!

# Haar pure-state moments on the unit sphere

Harrow's Proposition 6, equation (7), in the tensor tuple basis.
Polar coordinates factor the known complex Gaussian tensor entry into
an angular integral and a common radial scalar. Taking the trace
determines the scalar for every tensor order.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open MeasureTheory
open scoped ComplexConjugate ENNReal Pointwise
open Qatlib.Foundations.ProbabilityCore.Concentration.ComplexShift (density)

noncomputable section
@[expose] public section

/-- Normalized complex state vectors, parametrized by the Euclidean unit sphere. -/
abbrev PcaUnitSphere (d : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1)

/-- Identify complex coordinate tuples with their Euclidean normed space. -/
def pcaCoordinateEquiv (d : ℕ) :
    (Fin d → ℂ) ≃L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℂ)).symm

/-- Transport the product plane volume to the Euclidean coordinate space. -/
def pcaCoordinateVolume (d : ℕ) : Measure (EuclideanSpace ℂ (Fin d)) :=
  Measure.map (pcaCoordinateEquiv d) volume

private instance pcaCoordinateVolumeHaar (d : ℕ) : (pcaCoordinateVolume d).IsAddHaarMeasure :=
  (pcaCoordinateEquiv d).isAddHaarMeasure_map volume

private theorem sphere_mass_ne_zero (d : ℕ) [NeZero d] :
    (pcaCoordinateVolume d).toSphere Set.univ ≠ 0 := by
  rw [ne_eq, Measure.measure_univ_eq_zero]
  exact (pcaCoordinateVolume d).toSphere_ne_zero

/-- The probability law of the direction of an isotropic complex vector. -/
def pcaHaarPureStates (d : ℕ) : Measure (PcaUnitSphere d) :=
  ((pcaCoordinateVolume d).toSphere Set.univ)⁻¹ • (pcaCoordinateVolume d).toSphere

instance pcaHaarPureStates_probability (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (pcaHaarPureStates d) := by
  constructor
  rw [pcaHaarPureStates, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (sphere_mass_ne_zero d) (measure_ne_top _ _)

/-- An entry of the tensor power of the rank-one operator of a pure vector. -/
def pcaPureTensorEntry {d j : ℕ} (x y : Fin j → Fin d) (z : EuclideanSpace ℂ (Fin d)) : ℂ :=
  (∏ i, z (x i)) * conj (∏ i, z (y i))

private theorem continuous_pcaPureTensorEntry {d j : ℕ} (x y : Fin j → Fin d) :
    Continuous (pcaPureTensorEntry x y) := by
  unfold pcaPureTensorEntry
  fun_prop

private theorem pcaPureTensorEntry_smul {d j : ℕ} (x y : Fin j → Fin d)
    (r : ℝ) (z : EuclideanSpace ℂ (Fin d)) :
    pcaPureTensorEntry x y (r • z) = pcaPureTensorEntry x y z * (r : ℂ) ^ (2 * j) := by
  simp only [pcaPureTensorEntry, PiLp.smul_apply, Complex.real_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_mul, map_pow, Complex.conj_ofReal]
  rw [two_mul, pow_add]
  ring

private theorem pca_density_radial {d : ℕ} (z : EuclideanSpace ℂ (Fin d)) :
    (∏ i, (density (z i) : ℂ)) =
      ((Real.pi⁻¹ ^ d * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_prod]
  congr 1
  unfold density
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.sum_neg_distrib, EuclideanSpace.norm_sq_eq]
  simp only [Complex.normSq_eq_norm_sq]

private def pcaRadialFactor (d j : ℕ) : ℂ :=
  ∫ r : Set.Ioi (0 : ℝ), ((((r : ℝ) ^ (2 * j) * Real.pi⁻¹ ^ d) *
    Real.exp (-(r : ℝ) ^ 2) : ℝ) : ℂ)
      ∂Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℂ (Fin d)) - 1)

private theorem pca_gaussian_polar_entry {d j : ℕ} [NeZero d] (x y : Fin j → Fin d) :
    (∑ σ : Equiv.Perm (Fin j), pcaPermutationOperator σ) x y =
      (∫ z : PcaUnitSphere d, pcaPureTensorEntry x y z.val ∂(pcaCoordinateVolume d).toSphere) *
        pcaRadialFactor d j := by
  let E := EuclideanSpace ℂ (Fin d)
  let μ := pcaCoordinateVolume d
  let f (z : E) := pcaPureTensorEntry x y z *
    ((Real.pi⁻¹ ^ d * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)
  let g (z : PcaUnitSphere d) := pcaPureTensorEntry x y z.val
  let h (r : Set.Ioi (0 : ℝ)) : ℂ :=
    ((((r : ℝ) ^ (2 * j) * Real.pi⁻¹ ^ d) * Real.exp (-(r : ℝ) ^ 2) : ℝ) : ℂ)
  have hf (z : E) : f z = pcaPureTensorEntry x y z * ∏ i, (density (z i) : ℂ) := by
    rw [pca_density_radial]
  have hcone (z : PcaUnitSphere d) (r : Set.Ioi (0 : ℝ)) :
      f ((r : ℝ) • z.val) = g z * h r := by
    have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
    simp only [f, g, h, pcaPureTensorEntry_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos r.property, hz, mul_one, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  calc
    _ = ∫ z : Fin d → ℂ, f (pcaCoordinateEquiv d z) := by
      rw [← pca_gaussian_tensor_entry_permutations]
      simp only [hf, pcaPureTensorEntry]
      rfl
    _ = ∫ z : E, f z ∂μ := by
      exact (integral_map_equiv (pcaCoordinateEquiv d).toHomeomorph.toMeasurableEquiv f).symm
    _ = ∫ z : ({0}ᶜ : Set E), f z.val ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ p, g p.1 * h p.2 ∂μ.toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)]
      congr 1
      funext z
      have hz := hcone (homeomorphUnitSphereProd E z).1 (homeomorphUnitSphereProd E z).2
      rw [← homeomorphUnitSphereProd_symm_apply_coe, Homeomorph.symm_apply_apply] at hz
      exact hz
    _ = _ := integral_prod_mul g h

private theorem pcaPureTensorEntry_trace {d j : ℕ} (z : PcaUnitSphere d) :
    (∑ x : Fin j → Fin d, pcaPureTensorEntry x x z.val) = 1 := by
  have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  simp only [pcaPureTensorEntry, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin j) (i : Fin d) => z.val i * conj (z.val i))]
  have hs : (∑ i, z.val i * conj (z.val i)) = 1 := by
    simp only [mul_comm (z.val _) (conj (z.val _)), ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, hz,
      one_pow, Complex.ofReal_one]
  simp [hs]

private theorem pca_radial_normalization (d j : ℕ) [NeZero d] :
    ((d.ascFactorial j : ℕ) : ℂ) =
      ((pcaCoordinateVolume d).toSphere.real Set.univ : ℂ) * pcaRadialFactor d j := by
  rw [show (d.ascFactorial j : ℂ) =
    (∑ σ : Equiv.Perm (Fin j), (pcaPermutationOperator σ :
      Matrix (Fin j → Fin d) (Fin j → Fin d) ℂ)).trace by
      simpa only [Fintype.card_fin] using (pca_permutation_sum_trace (I := Fin d) j).symm,
    Matrix.trace]
  simp only [Matrix.diag_apply, pca_gaussian_polar_entry, ← Finset.sum_mul]
  congr 1
  rw [← integral_finsetSum]
  · simp only [pcaPureTensorEntry_trace, integral_const, Complex.real_smul, mul_one]
  · intro x _
    exact ((continuous_pcaPureTensorEntry x x).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The exact Haar pure-state tensor moment at arbitrary dimension and order.
The denominator is the ascending factorial in (E14) and Harrow's equation (7). -/
theorem pca_haar_tensor_entry {d j : ℕ} [NeZero d] (x y : Fin j → Fin d) :
    (∫ z : PcaUnitSphere d, pcaPureTensorEntry x y z.val ∂pcaHaarPureStates d) =
      (∑ σ : Equiv.Perm (Fin j), pcaPermutationOperator σ) x y / (d.ascFactorial j : ℂ) := by
  let μ := pcaCoordinateVolume d
  let m : ℝ := μ.toSphere.real Set.univ
  have hm : m ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨sphere_mass_ne_zero d, measure_ne_top _ _⟩
  have hn : (d.ascFactorial j : ℂ) ≠ 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    exact_mod_cast (Nat.ascFactorial_pos n j).ne'
  rw [pcaHaarPureStates, integral_smul_measure, ENNReal.toReal_inv, pca_gaussian_polar_entry]
  change ((m⁻¹ : ℝ) : ℂ) *
    (∫ z : PcaUnitSphere d, pcaPureTensorEntry x y z.val ∂μ.toSphere) = _
  rw [Complex.ofReal_inv]
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  apply (eq_div_iff hn).2
  rw [pca_radial_normalization d j]
  change (m : ℂ)⁻¹ * _ * ((m : ℂ) * pcaRadialFactor d j) = _
  field_simp
  ring

/-- Restrict an ambient isometry to the unit sphere. -/
def pcaSphereEquiv {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d)) :
    PcaUnitSphere d ≃ PcaUnitSphere d :=
  Equiv.subtypeEquiv U.toEquiv (fun z => by
    simp only [mem_sphere_zero_iff_norm]
    change ‖z‖ = 1 ↔ ‖U z‖ = 1
    rw [U.norm_map])

private theorem pcaSphereEquiv_measurable {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d)) :
    Measurable (pcaSphereEquiv U) :=
  (U.continuous.measurable.comp measurable_subtype_coe).subtype_mk

/-- The normalized sphere law is invariant under real-linear isometries
of the ambient complex space, in particular under complex unitaries. -/
theorem pca_haar_pure_states_map_isometry {d : ℕ}
    (U : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d)) :
    Measure.map (pcaSphereEquiv U) (pcaHaarPureStates d) = pcaHaarPureStates d := by
  have hsphere : Measure.map (pcaSphereEquiv U) (pcaCoordinateVolume d).toSphere =
      (pcaCoordinateVolume d).toSphere := by
    let μ := pcaCoordinateVolume d
    have hU : MeasurePreserving U μ μ := by
      refine ⟨U.continuous.measurable, ?_⟩
      rw [Measure.isAddLeftInvariant_eq_smul μ volume, Measure.map_smul, U.measurePreserving.map_eq]
      exact U.continuous.measurable.aemeasurable
    ext s hs
    rw [Measure.map_apply (pcaSphereEquiv_measurable U) hs,
      μ.toSphere_apply' (hs.preimage (pcaSphereEquiv_measurable U)), μ.toSphere_apply' hs]
    have hc : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (pcaSphereEquiv U ⁻¹' s)) =
        U ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
      ext z
      constructor
      · rintro ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨pcaSphereEquiv U p, hp, rfl⟩, (U.map_smul r p.val).symm⟩
      · intro hz
        change U z ∈ Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s) at hz
        obtain ⟨r, hr, _, ⟨p, hp, rfl⟩, hpz⟩ := hz
        have hpre : pcaSphereEquiv U.symm p ∈ pcaSphereEquiv U ⁻¹' s := by
          change pcaSphereEquiv U (pcaSphereEquiv U.symm p) ∈ s
          rw [show pcaSphereEquiv U (pcaSphereEquiv U.symm p) = p from
            Subtype.ext (U.apply_symm_apply p.val)]
          exact hp
        refine ⟨r, hr, _, ⟨pcaSphereEquiv U.symm p, hpre, rfl⟩, U.injective ?_⟩
        change U (r • U.symm p.val) = U z
        rw [U.map_smul, U.apply_symm_apply]
        exact hpz
    have hm (B : Set (EuclideanSpace ℂ (Fin d))) : μ (U ⁻¹' B) = μ B := by
      calc
        _ = (Measure.map U μ) B := (U.toMeasurableEquiv.measurableEmbedding.map_apply μ B).symm
        _ = _ := by rw [hU.map_eq]
    rw [hc, hm]
  rw [pcaHaarPureStates, Measure.map_smul, hsphere]
  exact (pcaSphereEquiv_measurable U).aemeasurable

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
