module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.SupportedUpload

set_option autoImplicit false
set_option warningAsError true

/-!
# Exact Fourier norm of a complete on-site upload layer

The whole layer has one rotation per declared wire. Iterating its exact
three-band decomposition charges only the active support cardinality. The
coordinate labels can coincide across wires, so the argument covers tying.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Foundations.MatrixAlgebra.TensorSupport
open scoped Matrix.Norms.L2Operator Classical

variable {W : Type} [Fintype W] [DecidableEq W] {m : ℕ}

/-- Weighted mass of the actual register-valued terms. -/
@[expose] public noncomputable def opMass (t : ℝ) (p : OpAtoms (WireMatrix W) m) : ℝ :=
  (p.map (opWeight t)).sum

/-- A record of operators all supported on S. -/
@[expose] public def termsOn (S : Finset W) (p : OpAtoms (WireMatrix W) m) : Prop :=
  ∀ a ∈ p, a.1 ∈ onSupport S

/-- Backward schedule of actual rotations on a list of wires. -/
@[expose] public noncomputable def uploadLayout
    (bands : ∀ w : W, WireBands W w) (j : W → Fin m) (ws : List W) :
    List (CircuitStep (WireMatrix W) m) :=
  ws.map fun w => .rotate (j w) (bands w).p (bands w).q

/-- Applying one upload to all terms retains their common support. -/
private theorem stepOn {S : Finset W} {ws : W} (b : WireBands W ws) (j : Fin m)
    (p : OpAtoms (WireMatrix W) m) (h : termsOn S p) :
    termsOn S (p.flatMap (expandAtom (.rotate j b.p b.q))) := by
  intro y hy
  obtain ⟨a,ha,hy⟩ := List.mem_flatMap.mp hy
  exact b.support j a y (h a ha) hy

/-- Exact linear iteration of the one-wire coefficient bound over a list. -/
private theorem stepMass {S : Finset W} {w : W} (b : WireBands W w) (j : Fin m)
    (t : ℝ) (ht : 0≤t) (p : OpAtoms (WireMatrix W) m) (h : termsOn S p) :
    opMass t (p.flatMap (expandAtom (.rotate j b.p b.q))) ≤
      (if w ∈ S then 1+2*Real.exp t else 1)*opMass t p := by
  induction p with
  | nil => simp [opMass]
  | cons a p ih =>
    rw [List.flatMap_cons]
    have hm := b.mass j t ht a (h a (by simp))
    have hi := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    simpa [opMass,mul_add] using add_le_add hm hi

/-- After a full layer every output coefficient is still supported on S. -/
public theorem uploadLayout_support (bands : ∀ w : W, WireBands W w) (j : W → Fin m)
    (ws : List W) (S : Finset W) (p : OpAtoms (WireMatrix W) m) (h : termsOn S p) :
    termsOn S (expandCircuit (uploadLayout bands j ws) p) := by
  induction ws generalizing p with
  | nil => exact h
  | cons w ws ih => exact ih _ (stepOn (bands w) (j w) p h)

/-- On the actual (uncollected) expansion the full layer costs at most one
factor 1+2 exp(t) for each distinct uploaded wire in the observable support.
The bound uses neither the ambient width nor distinct angle coordinates. -/
public theorem uploadLayout_mass (bands : ∀ w : W, WireBands W w) (j : W → Fin m)
    (ws : List W) (unique : ws.Nodup) (S : Finset W) (t : ℝ) (ht : 0≤t)
    (p : OpAtoms (WireMatrix W) m) (h : termsOn S p) :
    opMass t (expandCircuit (uploadLayout bands j ws) p) ≤
      (1+2*Real.exp t)^S.card * opMass t p := by
  let C := 1+2*Real.exp t
  have oneC : 1 ≤ C := by dsimp [C]; linarith [Real.exp_pos t]
  have masspos : 0 ≤ opMass t p := by
    apply List.sum_nonneg
    intro u hu
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
    exact mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have loop (vs : List W) (q : OpAtoms (WireMatrix W) m) (hq : termsOn S q) :
      opMass t (expandCircuit (uploadLayout bands j vs) q) ≤
        C^(vs.filter (· ∈ S)).length * opMass t q := by
    induction vs generalizing q with
    | nil => simp [uploadLayout,expandCircuit]
    | cons w vs ih =>
      have h1 := stepMass (bands w) (j w) t ht q hq
      have h2 := ih _ (stepOn (bands w) (j w) q hq)
      have c0 : 0 ≤ C^(vs.filter (· ∈ S)).length := pow_nonneg (zero_le_one.trans oneC) _
      refine h2.trans ((mul_le_mul_of_nonneg_left h1 c0).trans_eq ?_)
      by_cases hw : w ∈ S <;> simp [hw,C,pow_succ,mul_assoc]
  have small : (ws.filter (· ∈ S)).length ≤ S.card := by
    rw [← List.toFinset_card_of_nodup (unique.filter _)]
    exact Finset.card_le_card (by intro x hx; simpa using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2)
  exact (loop ws p h).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ oneC small) masspos)

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
