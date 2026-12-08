module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

/-!
# Weighted Fourier expansion of the controlled-rotation score

The readout is the computational-basis marginal over control words with
the exact squared amplitudes of the prepared controls. Each selected control
adds its signed rotation angle to the target before the Pauli-Z measurement.

-/

namespace QuantumMachineLearning.HybridNeuralEncoderGeneralization

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit-modulus scalar phase associated with a real angle. -/
@[expose] public noncomputable def rotationPhase (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

/-- The phase of a sum of angles is the product of their phases. -/
theorem rotationPhase_add (s t : ℝ) :
    rotationPhase (s + t) = rotationPhase s * rotationPhase t := by
  simp only [rotationPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- A real angle does not change the modulus of the phase. -/
theorem norm_rotationPhase (t : ℝ) : ‖rotationPhase t‖ = 1 := by
  simp [rotationPhase, Complex.norm_exp, Complex.mul_re]

/-- A phase changes from one by at most the absolute angle. -/
theorem norm_rotationPhase_sub_one (t : ℝ) : ‖rotationPhase t - 1‖ ≤ |t| := by
  simpa [rotationPhase, mul_comm] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t))

/-- A plane-wave expansion lists the complex coefficient and real frequency
of each atom, allowing repeated frequencies. -/
public abbrev FourierAtoms (E : Type*) := List (ℂ × E)

/-- Evaluation of a finite uncollected Fourier expansion. -/
@[expose] public noncomputable def evalFourier (p : FourierAtoms E) (x : E) : ℂ :=
  (p.map fun a => a.1 * rotationPhase ⟪a.2, x⟫).sum

/-- The exponentially weighted coefficient mass, before collecting coincident frequencies. -/
@[expose] public noncomputable def fourierMass (R : ℝ) (p : FourierAtoms E) : ℝ :=
  (p.map fun a => ‖a.1‖ * Real.exp (R * ‖a.2‖)).sum

/-- Multiply all pairs of atoms by multiplying coefficients and adding frequencies. -/
noncomputable def mulFourier (p q : FourierAtoms E) : FourierAtoms E :=
  p.flatMap fun a => q.map fun b => (a.1 * b.1, a.2 + b.2)

/-- List sums distribute over left scalar multiplication. -/
theorem list_sum_map_mul_left {α A : Type*} [Semiring A] (l : List α)
    (f : α → A) (s : A) : (l.map fun a => s * f a).sum = s * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, mul_add]

/-- Pointwise domination implies domination of finite list sums. -/
theorem list_sum_map_mono {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

omit [InnerProductSpace ℝ E] in
/-- The mass of any finite expansion is nonnegative. -/
public theorem fourierMass_nonneg (R : ℝ) (p : FourierAtoms E) : 0 ≤ fourierMass R p := by
  have h : ((p.map fun _ => (0 : ℝ)).sum) = 0 := by induction p <;> simp_all
  simpa [h, fourierMass] using list_sum_map_mono p (fun _ => 0)
    (fun a => ‖a.1‖ * Real.exp (R * ‖a.2‖)) (fun a _ => by positivity)

/-- Convolution of the atom lists multiplies their evaluated plane-wave sums. -/
theorem eval_mulFourier (p q : FourierAtoms E) (x : E) :
    evalFourier (mulFourier p q) x = evalFourier p x * evalFourier q x := by
  induction p with
  | nil => simp [mulFourier, evalFourier]
  | cons a p ih =>
    have h (b : ℂ × E) :
        (a.1 * b.1) * rotationPhase ⟪a.2 + b.2, x⟫ =
          (a.1 * rotationPhase ⟪a.2, x⟫) * (b.1 * rotationPhase ⟪b.2, x⟫) := by
      rw [inner_add_left, rotationPhase_add]
      ring
    simp only [mulFourier, List.flatMap_cons, evalFourier, List.map_append, List.sum_append,
      List.map_map, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih]
    change ((q.map fun b => (a.1 * b.1) * rotationPhase ⟪a.2 + b.2, x⟫).sum + _) =
      (a.1 * rotationPhase ⟪a.2, x⟫) * (q.map fun b => b.1 * rotationPhase ⟪b.2, x⟫).sum + _
    simp_rw [h, list_sum_map_mul_left]

omit [InnerProductSpace ℝ E] in
/-- The frequency triangle inequality makes the weighted mass submultiplicative. -/
theorem mass_mulFourier {R : ℝ} (hR : 0 ≤ R) (p q : FourierAtoms E) :
    fourierMass R (mulFourier p q) ≤ fourierMass R p * fourierMass R q := by
  induction p with
  | nil => simp [mulFourier, fourierMass]
  | cons a p ih =>
    have h (b : ℂ × E) :
        ‖a.1 * b.1‖ * Real.exp (R * ‖a.2 + b.2‖) ≤
          (‖a.1‖ * Real.exp (R * ‖a.2‖)) * (‖b.1‖ * Real.exp (R * ‖b.2‖)) := by
      rw [norm_mul]
      calc
        _ ≤ (‖a.1‖ * ‖b.1‖) * Real.exp (R * (‖a.2‖ + ‖b.2‖)) := by
          gcongr
          exact norm_add_le a.2 b.2
        _ = _ := by rw [mul_add R, Real.exp_add]; ring
    have ht := list_sum_map_mono q _ _ (fun b _ => h b)
    rw [list_sum_map_mul_left] at ht
    simp only [mulFourier, List.flatMap_cons, fourierMass, List.map_append, List.sum_append,
      List.map_map, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    exact add_le_add ht ih

/-- A control contributes its encoded linear frequency and its trainable signed gate angle. -/
public abbrev ControlledRotation (E : Type*) := E × ℝ

/-- Sum of the absolute controlled angles, with arbitrary signed angles on separate controls. -/
@[expose] public noncomputable def couplingMass (controls : List (ControlledRotation E)) : ℝ :=
  (controls.map fun control => |control.2|).sum

/-- The exact expectation over independent computational-basis control words.
The base term is the Pauli-Z expectation on the rotated target. Each control
has amplitudes `cos (z/2)` and `sin (z/2)` and shifts the target angle on branch one. -/
public noncomputable def controlledPauliZ (target : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => Real.cos (target / 2) ^ 2 - Real.sin (target / 2) ^ 2
  | (z, gate) :: rest =>
      Real.cos (z / 2) ^ 2 * controlledPauliZ target rest +
        Real.sin (z / 2) ^ 2 * controlledPauliZ (target + gate) rest

/-- The empty control word reads only the prepared target. -/
public theorem controlledPauliZ_nil (target : ℝ) :
    controlledPauliZ target [] =
      Real.cos (target / 2) ^ 2 - Real.sin (target / 2) ^ 2 := by
  rw [controlledPauliZ]

/-- Splitting the first Born control bit gives the readout recursion. -/
public theorem controlledPauliZ_cons (target : ℝ) (c : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    controlledPauliZ target (c :: rest) =
      Real.cos (c.1 / 2) ^ 2 * controlledPauliZ target rest +
        Real.sin (c.1 / 2) ^ 2 * controlledPauliZ (target + c.2) rest := by
  obtain ⟨z, gate⟩ := c
  rfl

/-- Pauli-Z readout lies in the observable's unit interval for every list of controls. -/
public theorem abs_controlledPauliZ_le_one (target : ℝ) (controls : List (ℝ × ℝ)) :
    |controlledPauliZ target controls| ≤ 1 := by
  induction controls generalizing target with
  | nil =>
    rw [controlledPauliZ]
    have hsum := Real.sin_sq_add_cos_sq (target / 2)
    have hsin : 0 ≤ Real.sin (target / 2) ^ 2 := sq_nonneg _
    have hcos : 0 ≤ Real.cos (target / 2) ^ 2 := sq_nonneg _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  | cons c rest ih =>
    rw [controlledPauliZ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos (c.1 / 2))),
      abs_of_nonneg (sq_nonneg (Real.sin (c.1 / 2)))]
    calc
      _ ≤ Real.cos (c.1 / 2) ^ 2 * 1 + Real.sin (c.1 / 2) ^ 2 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (ih target) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (ih (target + c.2)) (sq_nonneg _))
      _ = _ := by simp

/-- Real computational-basis amplitudes of the one-wire prepared state. -/
public noncomputable def ryPrepared (t : ℝ) : ℝ × ℝ :=
  (Real.cos (t / 2), Real.sin (t / 2))

/-- Action of the real two-by-two rotation matrix for an R_y gate. -/
public noncomputable def ryAction (gate : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (gate / 2) * v.1 - Real.sin (gate / 2) * v.2,
    Real.sin (gate / 2) * v.1 + Real.cos (gate / 2) * v.2)

/-- The target angle is shifted by the actual one-wire rotation matrix. -/
public theorem ryAction_prepared (gate t : ℝ) : ryAction gate (ryPrepared t) =
    ryPrepared (t + gate) := by
  unfold ryAction ryPrepared
  rw [show (t + gate) / 2 = t / 2 + gate / 2 by ring, Real.cos_add, Real.sin_add]
  congr 1 <;> ring

/-- Final target basis amplitudes for every computational-basis control word.
The left branch keeps the target, and the right branch applies its controlled
R_y matrix. The control preparation amplitude multiplies both target entries. -/
public noncomputable def controlledBasisOutput (target : ℝ × ℝ) :
    List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => [target]
  | (z, gate) :: rest =>
    ((controlledBasisOutput target rest).map fun v =>
      ((ryPrepared z).1 * v.1, (ryPrepared z).1 * v.2)) ++
    ((controlledBasisOutput (ryAction gate target) rest).map fun v =>
      ((ryPrepared z).2 * v.1, (ryPrepared z).2 * v.2))

/-- The branchwise formula equals the signed Born weight of the explicit
controlled-gate computational-basis output. -/
public theorem controlledPauliZ_eq_basisContrast (target : ℝ) (controls : List (ℝ × ℝ)) :
    controlledPauliZ target controls =
      ((controlledBasisOutput (ryPrepared target) controls).map
        fun v => v.1 ^ 2 - v.2 ^ 2).sum := by
  induction controls generalizing target with
  | nil => simp [controlledPauliZ, controlledBasisOutput, ryPrepared]
  | cons c rest ih =>
    rw [controlledPauliZ, controlledBasisOutput, ryAction_prepared,
      List.map_append, List.sum_append, List.map_map, List.map_map,
      ih target, ih (target + c.2)]
    have h (w : ℝ) (v : ℝ × ℝ) :
        (w * v.1) ^ 2 - (w * v.2) ^ 2 = w ^ 2 * (v.1 ^ 2 - v.2 ^ 2) := by ring
    simp [Function.comp_def, h, list_sum_map_mul_left, ryPrepared]

/-- Complex expectation factor from the two control amplitudes and its controlled angle. -/
public noncomputable def controlPhase (z gate : ℝ) : ℂ :=
  ((Real.cos (z / 2) ^ 2 : ℝ) : ℂ) +
    ((Real.sin (z / 2) ^ 2 : ℝ) : ℂ) * rotationPhase gate

/-- The Pauli-Z measurement of the conditioned target is the real part of the
target phase times the separate factors for the independent controls. -/
public theorem controlledPauliZ_phase (target : ℝ) (controls : List (ℝ × ℝ)) :
    controlledPauliZ target controls =
      (rotationPhase target * (controls.map fun c => controlPhase c.1 c.2).prod).re := by
  induction controls generalizing target with
  | nil =>
    simp only [controlledPauliZ, List.map_nil, List.prod_nil, mul_one, rotationPhase,
      Complex.exp_ofReal_mul_I_re]
    calc
      _ = Real.cos (2 * (target / 2)) := (Real.cos_two_mul' (target / 2)).symm
      _ = _ := by congr 1; ring
  | cons c rest ih =>
    rw [controlledPauliZ, ih target, ih (target + c.2), rotationPhase_add]
    simp only [List.map_cons, List.prod_cons]
    rw [show rotationPhase target *
      (controlPhase c.1 c.2 * (rest.map fun c => controlPhase c.1 c.2).prod) =
        ((Real.cos (c.1 / 2) ^ 2 : ℝ) : ℂ) *
          (rotationPhase target * (rest.map fun c => controlPhase c.1 c.2).prod) +
        ((Real.sin (c.1 / 2) ^ 2 : ℝ) : ℂ) *
          (rotationPhase target * rotationPhase c.2 *
            (rest.map fun c => controlPhase c.1 c.2).prod) by unfold controlPhase; ring]
    simp only [Complex.add_re, Complex.re_ofReal_mul]

/-- The three atoms for a single control, at zero and at the two signed frequencies. -/
noncomputable def controlAtoms (offset : ℝ) (c : ControlledRotation E) : FourierAtoms E :=
  [((1 + rotationPhase c.2) / 2, 0),
    ((1 - rotationPhase c.2) / 4 * rotationPhase offset, c.1),
    ((1 - rotationPhase c.2) / 4 * rotationPhase (-offset), -c.1)]

/-- A control's three atoms reproduce the complex contribution of the exact control probabilities. -/
theorem eval_controlAtoms (offset : ℝ) (c : ControlledRotation E) (x : E) :
    evalFourier (controlAtoms offset c) x = controlPhase (offset + ⟪c.1, x⟫) c.2 := by
  let z := offset + ⟪c.1, x⟫
  have hcos : rotationPhase z + rotationPhase (-z) = (2 : ℂ) * Real.cos z := by
    simpa [rotationPhase] using (Complex.two_cos (z : ℂ)).symm
  have hcos' : (Real.cos z : ℂ) =
      2 * ((Real.cos (z / 2) ^ 2 : ℝ) : ℂ) - 1 := by
    exact_mod_cast (show Real.cos z = 2 * Real.cos (z / 2) ^ 2 - 1 by
      rw [← Real.cos_two_mul]; congr 1; ring)
  have hsum : ((Real.cos (z / 2) ^ 2 : ℝ) : ℂ) +
      ((Real.sin (z / 2) ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast (show Real.cos (z / 2) ^ 2 + Real.sin (z / 2) ^ 2 = 1 by
      rw [add_comm]; exact Real.sin_sq_add_cos_sq (z / 2))
  have hzero : rotationPhase 0 = 1 := by simp [rotationPhase]
  simp only [evalFourier, controlAtoms, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero, inner_zero_left, inner_neg_left, hzero, mul_one]
  rw [mul_assoc, ← rotationPhase_add, mul_assoc, ← rotationPhase_add, ← neg_add]
  change (_ + (_ * rotationPhase z + _ * rotationPhase (-z))) = controlPhase z c.2
  rw [← mul_add, hcos, hcos']
  unfold controlPhase
  rw [show ((Real.sin (z / 2) ^ 2 : ℝ) : ℂ) = 1 - ((Real.cos (z / 2) ^ 2 : ℝ) : ℂ) by
    linear_combination hsum]
  ring

omit [InnerProductSpace ℝ E] in
/-- A control contributes at most one plus an exponentially weighted half-angle
increment to the Fourier mass. -/
theorem mass_controlAtoms {R r : ℝ} (hR : 0 ≤ R) (offset : ℝ)
    (c : ControlledRotation E) (hc : ‖c.1‖ ≤ r) :
    fourierMass R (controlAtoms offset c) ≤ 1 + Real.exp (R * r) * |c.2| / 2 := by
  have h₀ : ‖(1 + rotationPhase c.2) / 2‖ ≤ 1 := by
    rw [norm_div]
    have h := norm_add_le (1 : ℂ) (rotationPhase c.2)
    rw [norm_one, norm_rotationPhase] at h
    norm_num at h ⊢
    linarith
  have h₁ : ‖1 - rotationPhase c.2‖ ≤ |c.2| := by
    rw [norm_sub_rev]
    exact norm_rotationPhase_sub_one c.2
  have hb : ‖1 - rotationPhase c.2‖ * Real.exp (R * ‖c.1‖) ≤
      |c.2| * Real.exp (R * r) := by
    gcongr
  simp only [fourierMass, controlAtoms, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, add_zero, norm_zero, mul_zero, Real.exp_zero, mul_one,
    norm_mul, norm_div, norm_rotationPhase, norm_neg]
  rw [norm_div] at h₀
  norm_num at h₀ ⊢
  nlinarith only [h₀, hb]

omit [InnerProductSpace ℝ E] in
/-- Fourier expansion of the product of all control factors. -/
noncomputable def allControlAtoms (offset : ℝ) :
    List (ControlledRotation E) → FourierAtoms E
  | [] => [(1, 0)]
  | c :: rest => mulFourier (controlAtoms offset c) (allControlAtoms offset rest)

/-- Evaluating the recursively convolved control atoms gives the physical product formula. -/
theorem eval_allControlAtoms (offset : ℝ) (controls : List (ControlledRotation E)) (x : E) :
    evalFourier (allControlAtoms offset controls) x =
      (controls.map fun c => controlPhase (offset + ⟪c.1, x⟫) c.2).prod := by
  induction controls with
  | nil => simp [allControlAtoms, evalFourier, rotationPhase]
  | cons c rest ih => simp only [allControlAtoms, eval_mulFourier, ih, eval_controlAtoms,
      List.map_cons, List.prod_cons]

omit [InnerProductSpace ℝ E] in
/-- The Fourier mass of all controls is bounded by an exponential of their total coupling. -/
theorem mass_allControlAtoms {R r : ℝ} (hR : 0 ≤ R) (offset : ℝ)
    (controls : List (ControlledRotation E)) (h : ∀ c ∈ controls, ‖c.1‖ ≤ r) :
    fourierMass R (allControlAtoms offset controls) ≤
      Real.exp (Real.exp (R * r) * couplingMass controls / 2) := by
  induction controls with
  | nil => simp [fourierMass, allControlAtoms, couplingMass]
  | cons c rest ih =>
    have hfactor := mass_controlAtoms hR offset c (h c (by simp))
    have hrest := ih fun b hb => h b (by simp [hb])
    calc
      _ ≤ fourierMass R (controlAtoms offset c) * fourierMass R (allControlAtoms offset rest) :=
        mass_mulFourier hR _ _
      _ ≤ (1 + Real.exp (R * r) * |c.2| / 2) *
          Real.exp (Real.exp (R * r) * couplingMass rest / 2) := by
        gcongr
        exact fourierMass_nonneg R _
      _ ≤ Real.exp (Real.exp (R * r) * |c.2| / 2) *
          Real.exp (Real.exp (R * r) * couplingMass rest / 2) :=
        mul_le_mul_of_nonneg_right (show 1 + _ ≤ _ by rw [add_comm]; exact Real.add_one_le_exp _)
          (Real.exp_nonneg _)
      _ = _ := by
        rw [← Real.exp_add]
        simp only [couplingMass, List.map_cons, List.sum_cons]
        congr 1
        ring

/-- The real hybrid prediction, with a trainable affine head applied to the
controlled-rotation Pauli-Z readout. -/
@[expose] public noncomputable def controlledRotationScore (offset targetGate : ℝ) (targetWeight : E)
    (controls : List (ControlledRotation E)) (slope bias : ℝ) (x : E) : ℝ :=
  slope * controlledPauliZ (offset + targetGate + ⟪targetWeight, x⟫)
    (controls.map fun c => (offset + ⟪c.1, x⟫, c.2)) + bias

/-- The jointly trained score uses the exact Born contrast after the target
gate acts on the encoded target, with all control matrices applied on their own branches. -/
public theorem controlledRotationScore_eq_basisContrast (offset targetGate : ℝ) (targetWeight : E)
    (controls : List (ControlledRotation E)) (slope bias : ℝ) (x : E) :
    controlledRotationScore offset targetGate targetWeight controls slope bias x =
      slope * ((controlledBasisOutput
        (ryAction targetGate (ryPrepared (offset + ⟪targetWeight, x⟫)))
        (controls.map fun c => (offset + ⟪c.1, x⟫, c.2))).map
          fun v => v.1 ^ 2 - v.2 ^ 2).sum + bias := by
  rw [controlledRotationScore, ryAction_prepared,
    show offset + ⟪targetWeight, x⟫ + targetGate =
      offset + targetGate + ⟪targetWeight, x⟫ by ring, controlledPauliZ_eq_basisContrast]

/-- The exact controlled-rotation score admits a finite Fourier expansion whose
mass depends on the gate angles only through their absolute sum. The bias adds
one constant atom, and the slope is applied to the unit-modulus target atom. -/
public theorem controlledRotationScore_fourier {R r : ℝ} (hR : 0 ≤ R)
    (offset targetGate : ℝ) (targetWeight : E) (ht : ‖targetWeight‖ ≤ r)
    (controls : List (ControlledRotation E)) (h : ∀ c ∈ controls, ‖c.1‖ ≤ r)
    (slope bias : ℝ) :
    ∃ p : FourierAtoms E, (∀ x,
      controlledRotationScore offset targetGate targetWeight controls slope bias x =
        (evalFourier p x).re) ∧
      fourierMass R p ≤ |bias| + |slope| * Real.exp (R * r) *
        Real.exp (Real.exp (R * r) * couplingMass controls / 2) := by
  let target : FourierAtoms E :=
    [((slope : ℂ) * rotationPhase (offset + targetGate), targetWeight)]
  let body := mulFourier target (allControlAtoms offset controls)
  refine ⟨((bias : ℂ), (0 : E)) :: body, ?_, ?_⟩
  · intro x
    have h₀ : rotationPhase 0 = 1 := by simp [rotationPhase]
    unfold controlledRotationScore
    rw [controlledPauliZ_phase]
    simp only [List.map_map, evalFourier, List.map_cons, List.sum_cons,
      inner_zero_left, h₀, mul_one, Complex.add_re, Complex.ofReal_re]
    change _ = bias + (evalFourier body x).re
    rw [show evalFourier body x = evalFourier target x *
      evalFourier (allControlAtoms offset controls) x from eval_mulFourier _ _ _,
      eval_allControlAtoms, rotationPhase_add]
    simp only [target, evalFourier, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, mul_assoc, Complex.re_ofReal_mul]
    exact add_comm _ _
  · have ht' : fourierMass R target ≤ |slope| * Real.exp (R * r) := by
      simp only [target, fourierMass, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_rotationPhase, mul_one]
      gcongr
    change ‖(bias : ℂ)‖ * Real.exp (R * ‖(0 : E)‖) + fourierMass R body ≤ _
    simp only [Complex.norm_real, Real.norm_eq_abs, norm_zero, mul_zero, Real.exp_zero, mul_one]
    refine add_le_add_right ((mass_mulFourier hR target _).trans ?_) _
    gcongr
    · exact fourierMass_nonneg R _
    · exact mass_allControlAtoms hR offset controls h

end QuantumMachineLearning.HybridNeuralEncoderGeneralization
