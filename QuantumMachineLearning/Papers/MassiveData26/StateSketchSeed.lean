module

public import Qatlib.Concepts.WalkFind.SearchAlgorithm.EfficientBinaryHashFamily
public import Qatlib.Foundations.BooleanFourier.KwiseMoments.MomentMatching
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact finite seeds for quantum state sketching

Lemma D.26 of arXiv:2604.07639v2 uses uniformly random coefficients over
the field of size `2^n`. Here their joint evaluation law is transferred
to Boolean all-test marginal independence under exactly `k*n` seed bits.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Qatlib.Concepts.WalkFind.SearchAlgorithm
open Qatlib.Foundations.BooleanFourier.CubeExpansion
open Qatlib.Foundations.BooleanFourier.KwiseMoments
open scoped Classical BigOperators

noncomputable section
@[expose] public section

/-- Uniform fibers give the same mean as uniform sampling of the target. -/
private theorem uniformMean_comp_of_fibers {R : ℕ} {T : Type} [Fintype T]
    (f : Fin R → T) (hf : ∀ y, eventProbability (fun x => f x = y) = 1 / (Fintype.card T : ℝ))
    (g : T → ℝ) :
    uniformMean (fun x => g (f x)) = uniformMean g := by
  have hsum : (∑ x, g (f x)) =
      ∑ y, ((Finset.univ.filter (fun x => f x = y)).card : ℝ) * g y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = ∑ _x ∈ Finset.univ.filter (fun x => f x = y), g y := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      _ = _ := by simp
  rw [uniformMean, uniformMean, hsum, Fintype.card_fin, Finset.sum_div]
  calc
    _ = ∑ y, eventProbability (fun x => f x = y) * g y := by
      apply Finset.sum_congr rfl
      intro y _
      unfold eventProbability
      ring
    _ = _ := by
      simp_rw [hf, mul_comm (1 / (Fintype.card T : ℝ))]
      rw [← Finset.sum_mul, one_div, div_eq_mul_inv]

/-- Passing from fibers of ordered tuples to marginals of a sign cube. The
Boolean complement identifies the hash bit with the sign `(-1)^h`. -/
theorem state_sketch_kwise_of_binary_fibers {N R k : ℕ}
    (hash : Fin R → Fin N → Bool)
    (hh : ∀ m ≤ k, ∀ i : Fin m → Fin N, Function.Injective i → ∀ v : Fin m → Bool,
      eventProbability (fun s => ∀ j, hash s (i j) = v j) = 1 / (2 ^ m : ℝ)) :
    KWiseIndependent (fun s i => !(hash s i)) k := by
  intro S hS g
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let i : Fin S.card → Fin N := fun j => (e j).val
  let f (s : Fin R) : SignCube S := fun j => !(hash s j.val)
  have hi : Function.Injective i := Subtype.val_injective.comp e.injective
  have hcard : Fintype.card (SignCube S) = 2 ^ S.card := by simp [SignCube]
  refine uniformMean_comp_of_fibers f (fun y => ?_) g
  have he (s : Fin R) : f s = y ↔ ∀ j, hash s (i j) = !(y (e j)) := by
    constructor
    · intro h j
      have hb := congrFun h (e j)
      change Bool.not (hash s (i j)) = y (e j) at hb
      simpa only [Bool.not_not] using congrArg Bool.not hb
    · intro h
      funext j
      obtain ⟨l, rfl⟩ := e.surjective j
      change Bool.not (hash s (i l)) = y (e l)
      simp only [h l, Bool.not_not]
  have hep : eventProbability (fun s => f s = y) = eventProbability (fun s => ∀ j, hash s (i j) = !(y (e j))) := by
    exact congrArg eventProbability (funext fun s => propext (he s))
  rw [hep, hh S.card hS i hi, hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- A polynomial seed of exactly `k*n` bits gives the independence in
Lemma D.26. Both the prescribed bit-tuple probabilities and the induced
sign-cube marginal property hold for the same hash. -/
theorem state_sketch_exact_polynomial_seed (n k : ℕ) (hn : 0 < n) :
    ∃ h : Fin (2 ^ (k * n)) → Fin (2 ^ n) → Bool,
      (∀ m ≤ k, ∀ i : Fin m → Fin (2 ^ n), Function.Injective i → ∀ v : Fin m → Bool,
        eventProbability (fun s => ∀ j, h s (i j) = v j) = 1 / (2 ^ m : ℝ)) ∧
      KWiseIndependent (fun s j => !(h s j)) k := by
  let K := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite K
  have hK : Fintype.card K = 2 ^ n := by
    simpa only [Nat.card_eq_fintype_card] using GaloisField.card 2 n hn.ne'
  let nodes : Fin (2 ^ n) ≃ K := (Fintype.equivFinOfCardEq hK).symm
  have hc : Fintype.card (Fin k → K) = 2 ^ (k * n) := by
    simp only [Fintype.card_fun, Fintype.card_fin, hK, ← pow_mul, Nat.mul_comm n k]
  let seeds : Fin (2 ^ (k * n)) ≃ (Fin k → K) := (Fintype.equivFinOfCardEq hc).symm
  let bits : ZMod 2 ≃ Bool := (Fintype.equivFinOfCardEq (ZMod.card 2)).trans finTwoEquiv
  obtain ⟨coordinate, hcoordinate⟩ := fieldBinaryCoordinate_exists (K := K)
  let h := polynomialBinaryHash seeds nodes coordinate bits
  have hh (m : ℕ) (hm : m ≤ k) (i : Fin m → Fin (2 ^ n)) (hi : Function.Injective i) (v : Fin m → Bool) :
      eventProbability (fun s => ∀ j, h s (i j) = v j) = 1 / (2 ^ m : ℝ) :=
    polynomialBinaryHash_independent seeds nodes nodes.injective coordinate hcoordinate bits m hm i hi v
  exact ⟨h, hh, state_sketch_kwise_of_binary_fibers h hh⟩

end
end
end QuantumMachineLearning.Papers.MassiveData26
