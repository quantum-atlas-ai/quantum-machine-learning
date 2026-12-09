module

public import QuantumMachineLearning.Papers.MassiveData26.DiagonalPhaseSketch
public import Qatlib.Concepts.MixedFidelity.FidelityMetric.RankOneTraceNormBound
public import Qatlib.Papers.BddNormSDP12.MainResults.SourceDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!

# Diamond error of a diagonal phase sketch

This is the finite channel step of Theorem D.12 of arXiv:2604.07639v2.
The mean phase error controls the two linear terms. The second-order
term is bounded on rank-one inputs using the coordinate variances.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.MixedFidelity.FidelityMetric (traceNorm_rankOne_le)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ReferenceError.RefTraceError (tensorLeft_smul tensorLeft_sum)
open Qatlib.Concepts.SchattenDiamond.DiamondNorm (finiteDiamondNorm diamond_traceNorm_sum_le diamond_tensorLeft_map_sub)
open Qatlib.Foundations.PhaseGeometry.PhaseTaylor
open Qatlib.Foundations.PureStateMath (Operator)
open Qatlib.Papers.BddNormSDP12.MainResults.SourceDuality
  (UnitJoint rankOneSup rankOneValue finiteDiamondNorm_eq_rankOneSup)

noncomputable section
@[expose] public section

private def squareMass {J : Type} [Fintype J] (u : J → ℂ) : ℝ :=
  ∑ j, Complex.normSq (u j)

private def outer {J : Type} (u v : J → ℂ) : Matrix J J ℂ :=
  Matrix.vecMulVec u (star v)

private theorem squareMass_nonneg {J : Type} [Fintype J] (u : J → ℂ) :
    0 ≤ squareMass u :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem unitJoint_squareMass {D : ℕ} (u : UnitJoint D) : squareMass u.1 = 1 := by
  have h : ((squareMass u.1 : ℝ) : ℂ) = ∑ a, star (u.1 a) * u.1 a := by
    rw [squareMass, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => Complex.normSq_eq_conj_mul_self
  exact_mod_cast h.trans u.2

private theorem weighted_outer_traceNorm_le {X J : Type} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FinDist X) (u v : X → J → ℂ) :
    (∑ x, (p.prob x : ℂ) • outer (u x) (v x)).traceNorm ≤
      (p.expect (fun x => squareMass (u x)) + p.expect (fun x => squareMass (v x))) / 2 := by
  refine (diamond_traceNorm_sum_le Finset.univ _).trans ?_
  calc
    _ ≤ ∑ x, p.prob x * ((squareMass (u x) + squareMass (v x)) / 2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (p.nonneg x)]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg x)
      refine (traceNorm_rankOne_le (u x) (v x)).trans ?_
      change Real.sqrt (squareMass (u x) * squareMass (v x)) ≤ _
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg (add_nonneg (squareMass_nonneg (u x))
        (squareMass_nonneg (v x))) (by norm_num), ?_⟩
      nlinarith [sq_nonneg (squareMass (u x) - squareMass (v x))]
    _ = _ := by
      unfold FinDist.expect
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring

/-- Averaging conjugations by the diagonal phases is the actual channel
of the fresh classical record after its storage is discarded. -/
def diagonalPhaseMixture {X : Type} [Fintype X] {D : ℕ} (p : FinDist X)
    (angle : X → Fin D → ℝ) : Operator D →ₗ[ℂ] Operator D :=
  ∑ x, (p.prob x : ℂ) • conjBranch (diagonal (fun i => phase (angle x i)))

private theorem diagonalPhaseMixture_rankOne {X : Type} [Fintype X] {D : ℕ}
    (p : FinDist X) (f : X → Fin D → ℂ) (c : Fin D → ℂ)
    (u v : Fin D × Fin D → ℂ) :
    tensorLeft ((∑ x, (p.prob x : ℂ) • conjBranch (diagonal (f x))) -
        conjBranch (diagonal c)) (outer u v) =
      let d (x : X) (i : Fin D) := f x i - c i
      let e (i : Fin D) := ∑ x, (p.prob x : ℂ) * d x i
      let scaled (w : Fin D → ℂ) (s : Fin D × Fin D → ℂ) := fun a => w a.1 * s a
      outer (scaled e u) (scaled c v) + outer (scaled c u) (scaled e v) +
        ∑ x, (p.prob x : ℂ) • outer (scaled (d x) u) (scaled (d x) v) := by
  rw [diamond_tensorLeft_map_sub, tensorLeft_sum]
  simp only [tensorLeft_smul]
  ext a b
  let weight (x : X) : ℂ := p.prob x
  let d (x : X) (i : Fin D) := f x i - c i
  let base (k : Fin D → ℂ) := (k a.1 * u a) * star (k b.1 * v b)
  let forward (x : X) := (d x a.1 * u a) * star (c b.1 * v b)
  let backward (x : X) := (c a.1 * u a) * star (d x b.1 * v b)
  let quadratic (x : X) := base (d x)
  have hmass : (∑ x, weight x) = 1 := by
    change (∑ x, (p.prob x : ℂ)) = 1
    exact_mod_cast p.sum_one
  let block : Operator D := fun i j => outer u v (i, a.2) (j, b.2)
  have hleft (k : Fin D → ℂ) :
      tensorLeft (conjBranch (diagonal k)) (outer u v) a b = base k := by
    change ((diagonal k * block) * (diagonal k)ᴴ) a.1 b.1 = base k
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [block, outer, Matrix.vecMulVec_apply, Pi.star_apply, base, star_mul]
    ring
  have hpoint (x : X) : base (f x) - base c = forward x + backward x + quadratic x := by
    simp only [base, forward, backward, quadratic, d, star_mul, star_sub]
    ring
  have hforward :
      ∑ x, weight x * forward x =
        ((∑ x, weight x * d x a.1) * u a) * star (c b.1 * v b) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by dsimp only [forward]; ring
  have hbackward :
      ∑ x, weight x * backward x =
        (c a.1 * u a) * star ((∑ x, weight x * d x b.1) * v b) := by
    simp only [star_mul, Complex.star_def, map_sum, map_mul, weight, Complex.conj_ofReal]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [backward, star_mul, Complex.star_def]
      ring
  calc
    _ = (∑ x, weight x * base (f x)) - base c := by
      simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hleft, weight]
    _ = ∑ x, weight x * (base (f x) - base c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    _ = (∑ x, weight x * forward x) + (∑ x, weight x * backward x) +
        ∑ x, weight x * quadratic x := by
      simp only [hpoint, mul_add, Finset.sum_add_distrib]
    _ = _ := by
      rw [hforward, hbackward]
      simp only [outer, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, quadratic, base, weight, d]

/-- The physical mixture of the diagonal unitary channels has diamond
error at most twice the largest coordinate variance of the random angles. -/
theorem diagonalPhaseMixture_diamond_le {X : Type} [Fintype X] {D : ℕ} (p : FinDist X)
    (angle : X → Fin D → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hvar : ∀ i, p.variance (fun x => angle x i) ≤ v) :
    finiteDiamondNorm (diagonalPhaseMixture p angle -
      conjBranch (diagonal (fun i => phase (p.expect (fun x => angle x i))))) ≤
        ENNReal.ofReal (2 * v) := by
  let f (x : X) (i : Fin D) := phase (angle x i)
  let c (i : Fin D) := phase (p.expect (fun x => angle x i))
  let d (x : X) (i : Fin D) := f x i - c i
  let e (i : Fin D) := ∑ x, (p.prob x : ℂ) * d x i
  let scale (w : Fin D → ℂ) (u : Fin D × Fin D → ℂ) := fun a => w a.1 * u a
  have hmean (i : Fin D) : ‖e i‖ ≤ v / 2 := by
    have hmass : (∑ x, (p.prob x : ℂ)) = 1 := by exact_mod_cast p.sum_one
    have he : e i = (∑ x, (p.prob x : ℂ) * f x i) - c i := by
      simp only [e, d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    rw [he]
    exact (phase_expect_error p (fun x => angle x i)).trans
      (div_le_div_of_nonneg_right (hvar i) (by norm_num))
  have hsecond (i : Fin D) : p.expect (fun x => Complex.normSq (d x i)) ≤ v := by
    refine le_trans ?_ (hvar i)
    unfold FinDist.expect FinDist.variance
    apply Finset.sum_le_sum
    intro x _
    refine mul_le_mul_of_nonneg_left ?_ (p.nonneg x)
    change Complex.normSq (d x i) ≤ (angle x i - p.expect (fun x => angle x i)) ^ 2
    rw [Complex.normSq_eq_norm_sq, ← sq_abs (angle x i - p.expect (fun x => angle x i))]
    exact pow_le_pow_left₀ (norm_nonneg _) (chord_le_arc _ _) 2
  have hunit (z : UnitJoint D) : squareMass (scale c z.1) = 1 := by
    simpa only [squareMass, scale, Complex.normSq_eq_norm_sq, c, norm_mul, norm_phase, one_mul] using
      unitJoint_squareMass z
  have heffective (z : UnitJoint D) : squareMass (scale e z.1) ≤ (v / 2) ^ 2 := by
    calc
      _ ≤ ∑ i : Fin D × Fin D, (v / 2) ^ 2 * Complex.normSq (z.1 i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (e i.1)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hmean i.1) 2)
          (Complex.normSq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← squareMass, unitJoint_squareMass, mul_one]
  have hscatter (z : UnitJoint D) : p.expect (fun x => squareMass (scale (d x) z.1)) ≤ v := by
    calc
      _ = ∑ i : Fin D × Fin D, p.expect (fun x => Complex.normSq (d x i.1)) *
          Complex.normSq (z.1 i) := by
        simp only [FinDist.expect, squareMass, scale, Complex.normSq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul, mul_assoc]
      _ ≤ ∑ i : Fin D × Fin D, v * Complex.normSq (z.1 i) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hsecond i.1) (Complex.normSq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← squareMass, unitJoint_squareMass, mul_one]
  rw [finiteDiamondNorm_eq_rankOneSup]
  refine iSup_le fun u => iSup_le fun w => ENNReal.ofReal_le_ofReal ?_
  change (tensorLeft (diagonalPhaseMixture p angle - conjBranch (diagonal c))
    (outer u.1 w.1)).traceNorm ≤ 2 * v
  unfold diagonalPhaseMixture
  rw [diagonalPhaseMixture_rankOne p f c u.1 w.1]
  change (outer (scale e u.1) (scale c w.1) + outer (scale c u.1) (scale e w.1) +
    ∑ x, (p.prob x : ℂ) • outer (scale (d x) u.1) (scale (d x) w.1)).traceNorm ≤ _
  have hleft : (outer (scale e u.1) (scale c w.1)).traceNorm ≤ v / 2 := by
    refine (traceNorm_rankOne_le _ _).trans ?_
    change Real.sqrt (squareMass (scale e u.1) * squareMass (scale c w.1)) ≤ _
    rw [hunit, mul_one, Real.sqrt_le_iff]
    exact ⟨by positivity, heffective u⟩
  have hright : (outer (scale c u.1) (scale e w.1)).traceNorm ≤ v / 2 := by
    refine (traceNorm_rankOne_le _ _).trans ?_
    change Real.sqrt (squareMass (scale c u.1) * squareMass (scale e w.1)) ≤ _
    rw [hunit, one_mul, Real.sqrt_le_iff]
    exact ⟨by positivity, heffective w⟩
  have hquad := weighted_outer_traceNorm_le p (fun x => scale (d x) u.1) (fun x => scale (d x) w.1)
  calc
    _ ≤ (_ + _) + _ :=
      (Matrix.traceNorm_add_le _ _).trans
        (add_le_add (Matrix.traceNorm_add_le _ _) le_rfl)
    _ ≤ v / 2 + v / 2 + v :=
      add_le_add (add_le_add hleft hright) (hquad.trans (by linarith [hscatter u, hscatter w]))
    _ = _ := by ring

private theorem diagonal_phase_list_product {X I : Type} [Fintype I] [DecidableEq I]
    (record : List X) (increment : X → I → ℝ) :
    (record.map (fun x => diagonal (fun i => phase (increment x i)))).prod =
      diagonal (fun i => phase ((record.map (fun x => increment x i)).sum)) := by
  induction record with
  | nil => simp [← Matrix.diagonal_one]
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, Matrix.diagonal_mul_diagonal,
      phase_add]

/-- Apply the commuting rotations from a particular record in list order. -/
def diagonalPhaseRecord {X I : Type} [Fintype I] [DecidableEq I] {L : ℕ}
    (payoff : X → I → ℝ) (record : Fin L → X) : Matrix I I ℂ :=
  ((List.ofFn record).map (fun x => diagonal (fun i => phase (payoff x i / (L : ℝ))))).prod

theorem diagonalPhaseRecord_eq {X I : Type} [Fintype I] [DecidableEq I] {L : ℕ}
    (payoff : X → I → ℝ) (record : Fin L → X) :
    diagonalPhaseRecord payoff record =
      diagonal (fun i => phase (FinDist.avg (fun x => payoff x i) record)) := by
  unfold diagonalPhaseRecord
  rw [diagonal_phase_list_product]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply, Finset.sum_div, FinDist.avg]

/-- With independent samples, the ordered rotation record implements a
channel whose full diamond error decreases inversely with record length. -/
theorem iid_diagonalPhaseRecord_diamond_le {X : Type} [Fintype X] [DecidableEq X]
    {D L : ℕ} (hL : 0 < L) (p : FinDist X) (payoff : X → Fin D → ℝ)
    {v : ℝ} (hv : 0 ≤ v) (hvar : ∀ i, p.variance (fun x => payoff x i) ≤ v) :
    finiteDiamondNorm ((∑ w : Fin L → X, (p.probOf w : ℂ) •
      conjBranch (diagonalPhaseRecord payoff w)) -
        conjBranch (diagonal (fun i => phase (p.expect (fun x => payoff x i))))) ≤
      ENNReal.ofReal (2 * (v / (L : ℝ))) := by
  let law : FinDist (Fin L → X) := independentSampleLaw (fun _ => p)
  let angle (w : Fin L → X) (i : Fin D) := FinDist.avg (fun x => payoff x i) w
  have hlaw (w : Fin L → X) : law.prob w = p.probOf w := rfl
  have hmean (i : Fin D) : law.expect (fun w => angle w i) = p.expect (fun x => payoff x i) :=
    p.expect_avg _ hL
  have havgVar (i : Fin D) : law.variance (fun w => angle w i) ≤ v / (L : ℝ) := by
    rw [FinDist.variance, hmean i]
    exact (le_of_eq (p.expect_avg_sub_sq (fun x => payoff x i) hL)).trans
      (div_le_div_of_nonneg_right (hvar i) (by positivity))
  have h := diagonalPhaseMixture_diamond_le law angle
    (div_nonneg hv (by positivity : 0 ≤ (L : ℝ))) havgVar
  simpa only [diagonalPhaseMixture, hmean, hlaw, angle, diagonalPhaseRecord_eq] using h

/-- Finite execution of the point phase-oracle sketch of D.12. A single
rotation is performed for each observed address, and the mixed execution
has diamond error at most 2 pmax t² / L. -/
theorem point_oracle_stream_diamond_error {D L : ℕ} (hL : 0 < L) (p : FinDist (Fin D))
    (signal : Fin D → ℝ) (t pmax : ℝ) (hpmax : 0 ≤ pmax)
    (hp : ∀ i, p.prob i ≤ pmax) (hs : ∀ i, |signal i| ≤ 1) :
    let payoff (x i : Fin D) := if x = i then t * signal i else 0
    finiteDiamondNorm ((∑ w : Fin L → Fin D, (p.probOf w : ℂ) •
      conjBranch (diagonalPhaseRecord payoff w)) -
        conjBranch (diagonal (fun i => phase (t * p.prob i * signal i)))) ≤
      ENNReal.ofReal (2 * pmax * t ^ 2 / (L : ℝ)) := by
  let payoff (x i : Fin D) := if x = i then t * signal i else 0
  obtain ⟨hmeanRaw, hvar⟩ := point_phase_payoff_moments p signal t pmax hp hs
  have hmean (i : Fin D) : p.expect (fun x => payoff x i) = t * p.prob i * signal i := hmeanRaw i
  change finiteDiamondNorm ((∑ w : Fin L → Fin D, (p.probOf w : ℂ) •
    conjBranch (diagonalPhaseRecord payoff w)) -
      conjBranch (diagonal (fun i => phase (t * p.prob i * signal i)))) ≤ _
  simpa only [hmean, ← mul_div_assoc, mul_assoc] using
    iid_diagonalPhaseRecord_diamond_le hL p payoff (mul_nonneg hpmax (sq_nonneg t)) hvar

end
end
end QuantumMachineLearning.Papers.MassiveData26
