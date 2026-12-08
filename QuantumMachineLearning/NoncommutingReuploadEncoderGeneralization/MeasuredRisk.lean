module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.NonlinearRisk
public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.SymbolicReadout
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-!
# Uniform population risk of the measured ordered channel circuit

The finite occurrence-degree cutoff follows from the gate layout. Statistical
selection operates on the actual Heisenberg trace readout, with exactly the
coefficient mass computed by symbolic propagation through the selected gates.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {m : ℕ}

/-- Count each actual single-wire upload once; a whole layer may contain
many such uploads without adding a degree-count factor to the risk bound. -/
@[expose] public def stepDegree : CircuitStep A m → ℕ
  | .gate _ => 0
  | .rotate _ _ _ => 1

/-- A single integer shift increases the total absolute frequency by at most
the absolute size of that shift, regardless of frequency cancellation. -/
public theorem degree_shift (ν : Fin m → ℤ) (j : Fin m) (s : ℤ) :
    occurrenceDegree (shiftFrequency ν j s) ≤ occurrenceDegree ν + |(s:ℝ)| := by
  simp only [occurrenceDegree,shiftFrequency,Int.cast_add]
  calc
    _ ≤ ∑ i, (|(ν i:ℝ)| + |((if i=j then s else 0 : ℤ):ℝ)|) :=
      Finset.sum_le_sum fun i _ => abs_add_le _ _
    _ = _ := by
      simp [Finset.sum_add_distrib, apply_ite abs]

/-- Local expansion preserves frequencies at a channel and adds at most one
at a single upload, also for modes represented by zero operator coefficients. -/
private theorem degree_atom (g : CircuitStep A m) (a y : A × (Fin m → ℤ))
    (h : y ∈ expandAtom g a) : occurrenceDegree y.2 ≤ occurrenceDegree a.2 + stepDegree g := by
  cases g with
  | gate dual =>
    simp only [expandAtom,List.mem_singleton] at h
    simp [h,stepDegree]
  | rotate j p q =>
    simp only [expandAtom,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · simp [stepDegree]
    · simpa [stepDegree] using degree_shift a.2 j 1
    · simpa [stepDegree] using degree_shift a.2 j (-1)

/-- The finite circuit layout gives the required common degree bound for
all terms after passing through all remaining trainable channels. -/
private theorem degree_propagation (s : List (CircuitStep A m)) (p : OpAtoms A m) (K : ℝ)
    (hp : ∀ a ∈ p, occurrenceDegree a.2 ≤ K) (y : A × (Fin m → ℤ)) (hy : y ∈ expandCircuit s p) :
    occurrenceDegree y.2 ≤ K + ((s.map stepDegree).sum : ℕ) := by
  induction s generalizing K p with
  | nil => simpa using hp y hy
  | cons g s ih =>
    have hc (a : A × (Fin m → ℤ)) (ha : a ∈ p.flatMap (expandAtom g)) :
        occurrenceDegree a.2 ≤ K + stepDegree g := by
      obtain ⟨z,hz,ha⟩ := List.mem_flatMap.mp ha
      exact (degree_atom g z a ha).trans (add_le_add (hp z hz) le_rfl)
    have h := ih _ (K + stepDegree g) hc hy
    simpa [add_assoc] using h

/-- The actual measured Fourier list cannot contain a term whose degree
exceeds the number of upload gates in the layout. -/
public theorem measuredAtoms_degree (state : A →ₗ[ℂ] ℂ) (s : List (CircuitStep A m)) (o : A)
    (a : ℂ × (Fin m → ℤ)) (h : a ∈ measuredAtoms state s o) :
    occurrenceDegree a.2 ≤ ((s.map stepDegree).sum : ℕ) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  simpa using degree_propagation s [(o,0)] 0
    (by intro a h; obtain rfl := List.mem_singleton.mp h; simp [occurrenceDegree]) z hz

/-- Uniform risk of the jointly trained model and its nonlinear encoder on any finite
labeled law. The quantum score in the event is evaluated directly by actual
channel adjoints, two spectral factors per rotation, and the state functional.
Only a uniform gate-coefficient certificate and a scalar row-class width are
required, in addition to the stated data, loss and layout constraints. -/
public theorem measured_population_risk {X H Θ : Type} [Fintype X] [DecidableEq X]
    [Nonempty H] [Nonempty Θ] {n D : ℕ} (hn : 0<n) (law : FinDist X)
    (val : X → H → ℝ) (row : Θ → Fin m → H)
    (state : A →ₗ[ℂ] ℂ) (s : Θ → List (CircuitStep A m)) (o : A)
    {t B M W : ℝ} (ht : 0<t) (hB : 0≤B) (hM : 0≤M) (hv : ∀ z h, |val z h| ≤ M)
    (hm : ∀ θ, occurrenceMass t (measuredAtoms state (s θ) o) ≤ B)
    (hd : ∀ θ, ((s θ).map stepDegree).sum ≤ D)
    (hw : ∀ x : Fin n → X, absoluteWidth (fun i => val (x i)) ≤ W)
    (loss : X → ℝ → ℝ) (hl : ∀ z q, loss z q ∈ Set.Icc 0 1)
    (hc : ∀ z q q', |loss z q - loss z q'| ≤ |q-q'|) (u : ℝ) (hu : 0<u) :
    let ρ := Real.exp (-t)
    let K := B*((1-ρ)⁻¹*Real.sqrt n + (ρ/(1-ρ)^2)*(4*W))/n
    let f := fun θ z => loss z (state (evaluateCircuit (fun j => val z (row θ j)) (s θ) o)).re
    law.probEvent (fun x : Fin n → X => ∃ θ, 2*K+u < law.expect (f θ)-FinDist.avg (f θ) x) ≤
      Real.exp (-2*(n:ℝ)*u^2) := by
  have hd' (θ : Θ) (a : ℂ × (Fin m → ℤ)) (h : a ∈ measuredAtoms state (s θ) o) :
      occurrenceDegree a.2 ≤ D :=
    (measuredAtoms_degree state (s θ) o a h).trans (by exact_mod_cast hd θ)
  simpa only [measuredAtoms_exact] using nonlinear_population_risk hn law val row
    (fun θ => measuredAtoms state (s θ) o) ht hB hM hv hm hd' hw loss hl hc u hu

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
