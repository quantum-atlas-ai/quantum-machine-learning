module

public import QuantumMachineLearning.Papers.LearningExperiments21.PcaHaarMoments
public import QuantumMachineLearning.Papers.LearningExperiments21.PcaProjectiveMomentTransfer
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!

# A finite representative of the Haar moments used by PCA

The vector of all matrix entries through the copy budget has a compact
range. Its integral is a finite convex combination of values on the
unit sphere. This lets the adaptive transcript model consume the
actual Haar moments with one common pure-state prior.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.LearningExperiments21

open MeasureTheory Matrix Convexity
open scoped ComplexConjugate ComplexOrder
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

noncomputable section
@[expose] public section

private theorem sum_on_embedding {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommMonoid M]
    (e : ι ↪ κ) (f : κ → M) (hf : ∀ i, (¬ ∃ j, e j = i) → f i = 0) :
    (∑ i, f i) = ∑ j, f (e j) := by
  classical
  calc
    _ = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      exact hf i (fun ⟨j, hj⟩ => hi (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, hj⟩))
    _ = _ := Finset.sum_map _ _ _

private theorem compact_convex_range {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : X → E) (hf : Continuous f) : IsCompact (convexHull ℝ (Set.range f)) := by
  classical
  let N := Module.finrank ℝ E + 1
  let F (p : StdSimplex ℝ (Fin N) × (Fin N → X)) : E :=
    ∑ i, p.1.weights i • f (p.2 i)
  have hF : Continuous F := by
    unfold F
    fun_prop
  suffices h : convexHull ℝ (Set.range f) = Set.range F by
    rw [h]
    exact isCompact_range hF
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨ι, hι, v, w, hv, haff, hw, hw₁, heq⟩ := eq_pos_convex_span_of_mem_convexHull hx
    let _ := hι
    have hcard : Fintype.card ι ≤ N := haff.card_le_finrank_succ.trans
      (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let e : ι ↪ Fin N := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    choose z hz using fun i => hv (Set.mem_range_self i)
    let w' := Function.extend e w (fun _ => 0)
    let z' := Function.extend e z (fun _ => Classical.arbitrary X)
    have hw_at (i : ι) : w' (e i) = w i := e.injective.extend_apply _ _ _
    have hz_at (i : ι) : z' (e i) = z i := e.injective.extend_apply _ _ _
    have hw_out (i : Fin N) (hi : ¬ ∃ j, e j = i) : w' i = 0 :=
      Function.extend_apply' _ _ _ hi
    have hw_pos (i : Fin N) : 0 ≤ w' i := by
      by_cases hi : ∃ j, e j = i
      · obtain ⟨j, rfl⟩ := hi
        rw [hw_at]
        exact (hw j).le
      · rw [hw_out i hi]
    have hw_sum : (∑ i, w' i) = 1 := by
      rw [sum_on_embedding e w' hw_out]
      simpa only [hw_at] using hw₁
    let W : StdSimplex ℝ (Fin N) :=
      ⟨Finsupp.equivFunOnFinite.symm w', hw_pos, by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact hw_sum⟩
    refine ⟨(W, z'), ?_⟩
    change (∑ i, w' i • f (z' i)) = x
    rw [sum_on_embedding e _ (fun i hi => by rw [hw_out i hi, zero_smul])]
    simpa only [hw_at, hz_at, hz] using heq
  · rintro x ⟨⟨w, z⟩, rfl⟩
    exact mem_convexHull_of_exists_fintype (fun i => w.weights i) (f ∘ z)
      w.weights_nonneg (by
        rw [← Finsupp.sum_fintype w.weights (fun _ v => v) (by simp)]
        exact w.total) (fun _ => Set.mem_range_self _) rfl

private theorem finite_mean {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → E) (hf : Continuous f) :
    ∃ (Z : Type) (_ : Fintype Z) (prior : FinDist Z) (node : Z → X),
      (∑ z, prior.prob z • f (node z)) = ∫ x, f x ∂μ := by
  have hi : Integrable f μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconv : (∫ x, f x ∂μ) ∈ convexHull ℝ (Set.range f) :=
    (convex_convexHull ℝ _).integral_mem (compact_convex_range f hf).isClosed
      (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self x)) hi
  obtain ⟨Z, hZ, w, v, hnon, hsum, hv, h⟩ := mem_convexHull_iff_exists_fintype.mp hconv
  let _ := hZ
  choose z hz using hv
  refine ⟨Z, hZ, ⟨w, hnon, hsum⟩, z, ?_⟩
  simpa only [hz] using h

private theorem pca_haar_floor_factorial {d : ℕ} (hd : 0 < d) (j : ℕ) :
    (d : ℝ) ^ j / (d.ascFactorial j : ℝ) = pcaHaarOverlapFloor d j := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hprod : (d : ℝ) ^ j / (d.ascFactorial j : ℝ) =
      ∏ i : Fin j, (d : ℝ) / ((d : ℝ) + (i.val : ℝ)) := by
    rw [Nat.ascFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
    push_cast
    rw [Finset.prod_div_distrib]
    simp
  rw [hprod]
  cases j with
  | zero => simp [pcaHaarOverlapFloor]
  | succ j =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, div_self hd', one_mul, pcaHaarOverlapFloor,
      Nat.add_one_sub_one, Fin.val_succ]
    apply Finset.prod_congr rfl
    intro i _
    have hp : 0 < (d : ℝ) + ((i.val + 1 : ℕ) : ℝ) := by positivity
    field_simp

/-- The density matrix of the pure vector supplied by the sphere law. -/
def pcaSphereProjector {d : ℕ} (z : PcaUnitSphere d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec (fun i => z.val i) (star (fun i => z.val i))

/-- Each vector in the prior supplies a positive semidefinite projector. -/
theorem pcaSphereProjector_pos {d : ℕ} (z : PcaUnitSphere d) :
    (pcaSphereProjector z).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- Each sphere projector has trace one. -/
theorem pcaSphereProjector_trace {d : ℕ} (z : PcaUnitSphere d) :
    (pcaSphereProjector z).trace = 1 := by
  have hz : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  simp only [pcaSphereProjector, Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum,
    ← EuclideanSpace.norm_sq_eq, hz, one_pow, Complex.ofReal_one]

private abbrev HaarEntry (d t : ℕ) :=
  Σ j : Fin (t + 1), (Fin j.val → Fin d) × (Fin j.val → Fin d)

/-- For each copy budget a single finitely supported law of pure states
matches the actual Haar tensor moments at every order up to the budget. -/
theorem pca_exists_haar_moment_prior (d t : ℕ) [NeZero d] :
    ∃ (Z : Type) (_ : Fintype Z) (prior : FinDist Z) (node : Z → PcaUnitSphere d),
      PcaProjectiveMomentMatch prior (fun z => pcaSphereProjector (node z)) t := by
  let F (z : PcaUnitSphere d) (k : HaarEntry d t) :=
    pcaPureTensorEntry k.2.1 k.2.2 z.val
  have hF : Continuous F := by
    apply continuous_pi
    intro k
    unfold F pcaPureTensorEntry
    fun_prop
  have hN : Nonempty (PcaUnitSphere d) :=
    nonempty_of_isProbabilityMeasure (pcaHaarPureStates d)
  let _ := hN
  obtain ⟨Z, hZ, prior, node, heq⟩ := finite_mean (pcaHaarPureStates d) F hF
  let _ := hZ
  refine ⟨Z, hZ, prior, node, ?_⟩
  intro j hj
  ext x y
  let k : HaarEntry d t := ⟨⟨j, Nat.lt_succ_of_le hj⟩, (x, y)⟩
  have hi : Integrable F (pcaHaarPureStates d) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp := congrFun heq k
  have hentry :
      (∑ z, (prior.prob z : ℂ) * pcaPureTensorEntry x y (node z).val) =
        ∫ z : PcaUnitSphere d, pcaPureTensorEntry x y z.val ∂pcaHaarPureStates d := by
    have hproj : (∫ p, F p k ∂pcaHaarPureStates d) =
        (∫ p, F p ∂pcaHaarPureStates d) k :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HaarEntry d t => ℂ) k).integral_comp_comm hi
    rw [← hproj] at hp
    simpa only [F, k, Finset.sum_apply, Pi.smul_apply, Complex.real_smul] using hp
  have hscale (z : PcaUnitSphere d) :
      pcaTensorProduct (fun _ : Fin j => (d : ℂ) • pcaSphereProjector z) x y =
        (d : ℂ) ^ j * pcaPureTensorEntry x y z.val := by
    simp only [pcaTensorProduct, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, pcaSphereProjector,
      Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, pcaPureTensorEntry, map_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hscale]
  calc
    _ = (d : ℂ) ^ j * (∑ z, (prior.prob z : ℂ) * pcaPureTensorEntry x y (node z).val) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = _ := by
      rw [hentry, pca_haar_tensor_entry, ← pca_haar_floor_factorial (Nat.pos_of_ne_zero (NeZero.ne d)),
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_natCast, Matrix.sum_apply]
      ring

end
end
end QuantumMachineLearning.Papers.LearningExperiments21
