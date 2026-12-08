module

public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.PopulationCapacity
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.ObservationQuantization
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.BinnedSampling
public import QuantumMachineLearning.SoftExpertFusionSharedCapacity.WidthStability
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Uniform generalization on arbitrary measurable input laws

A finite joint code quantizes all observed scores and fitted losses together.
One original observation represents each bin, so the coordinatewise Lipschitz
constraints persist. The iid pushforward is exact at every resolution.

-/

open MeasureTheory Filter
open scoped BigOperators Classical Topology
open QuantumMachineLearning.HybridNeuralEncoderGeneralization
open QuantumMachineLearning.HybridExpertFusionSampleComplexity.IndependentCount
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QuantumMachineLearning.SoftExpertFusionSharedCapacity

/-- A coordinatewise lower bound on the true record implies the same bound on its
mean. No finiteness or measurability assumptions on the underlying inputs are needed. -/
public theorem record_avg_close {X Y : Type} {n : ℕ} (hn : 0 < n) (f : X → ℝ) (g : Y → ℝ)
    (xs : Fin n → X) (ys : Fin n → Y) (eps : ℝ) (h : ∀ i, |f (xs i)-g (ys i)| ≤ eps) :
    |FinDist.avg f xs - FinDist.avg g ys| ≤ eps := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [FinDist.avg,FinDist.avg,← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos hn',div_le_iff₀ hn']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i, |f (xs i)-g (ys i)| ≤ ∑ _ : Fin n, eps := Finset.sum_le_sum fun i _ => h i
    _ = eps * n := by simp [mul_comm]

/-- On any iid law and a finite class that may be fitted after observing the data,
the expected empirical signed score complexity controls the actual generalization
gap of every bounded Lipschitz loss at the sharp concentration exponent. -/
public theorem measurable_population_upper {X S : Type} [MeasurableSpace X]
    [Fintype S] [Nonempty S] (μ : Measure X) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (f : S → X → ℝ) (hf : ∀ s, Measurable (f s))
    (fb : ∀ s x, |f s x| ≤ 1) (loss : X → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hg : ∀ s, Measurable (fun x => loss x (f s x)))
    (hl : ∀ s x, loss x (f s x) ∈ Set.Icc 0 1)
    (lip : ∀ x u v, |loss x u - loss x v| ≤ L*|u-v|) (t : ℝ) (ht : 0 < t) :
    let law := Measure.pi (fun _ : Fin n => μ)
    let B := ∫ xs, empiricalSignedComplexity (Set.range f) xs ∂law
    law.real {xs | ∃ s, 2*L*B+t < (∫ x, loss x (f s x) ∂μ) -
      FinDist.avg (fun x => loss x (f s x)) xs} ≤ Real.exp (-2*(n:ℝ)*t^2) := by
  classical
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let g := fun s x => loss x (f s x)
  let law := Measure.pi (fun _ : Fin n => μ)
  let B := ∫ xs, empiricalSignedComplexity (Set.range f) xs ∂law
  let event := {xs : Fin n → X | ∃ s, 2*L*B+t < (∫ x, g s x ∂μ) - FinDist.avg (g s) xs}
  change law.real event ≤ Real.exp (-2*(n:ℝ)*t^2)
  have approx (u : ℝ) (hu : 0 < u) (hu' : u < t) : law.real event ≤ Real.exp (-2*(n:ℝ)*u^2) := by
    let eps := (t-u)/(2*L+2)
    have hd : 0 < 2*L+2 := by linarith
    have he : 0 < eps := div_pos (sub_pos.mpr hu') hd
    have heq : eps*(2*L+2) = t-u := div_mul_cancel₀ _ hd.ne'
    let vec : S ⊕ S → X → ℝ := Sum.elim f g
    have gb (s x) : |g s x| ≤ 1 := by rw [abs_of_nonneg (hl s x).1]; exact (hl s x).2
    obtain ⟨m,key,repr,hk,close⟩ := finite_observation_quantizer vec
      (fun s => by cases s with | inl s => exact hf s | inr s => exact hg s)
      1 zero_le_one (fun s x => by cases s with | inl s => exact fb s x | inr s => exact gb s x) eps he
    let A := S ⊕ S → Fin (m+1)
    let p := binnedLaw μ key hk
    let F := fun s (a : A) => f s (repr a)
    let G := fun s (a : A) => g s (repr a)
    let B' := recordMean p (fun xs : Fin n → A => empiricalSignedComplexity (Set.range F) xs)
    have cf (s x) : |f s x-F s (key x)| ≤ eps := (close x (Sum.inl s)).le
    have cg (s x) : |g s x-G s (key x)| ≤ eps := (close x (Sum.inr s)).le
    have cb : |B-B'| ≤ eps := by
      unfold B B'
      rw [← binned_record_expect μ key hk]
      apply integral_close
      · exact real_integrable_bounded law _ (width_measurable f hf n) 1 (width_bounded f 1 fb hn)
      · exact real_integrable_bounded law _
          ((measurable_of_countable (fun zs : Fin n → A => empiricalSignedComplexity (Set.range F) zs)).comp
            (Measurable.of_eval (fun i => hk.comp (measurable_pi_apply i))))
          1 (fun xs => width_bounded F 1 (fun s a => fb s (repr a)) hn _)
      · exact fun xs => width_perturbation hn f F xs (fun i => key (xs i)) eps (fun s i => cf s (xs i))
    have cp (s) : |(∫ x, g s x ∂μ)-p.expect (G s)| ≤ eps := by
      rw [← binned_expect μ key hk]
      exact integral_close μ (real_integrable_bounded μ _ (hg s) 1 (gb s))
        (real_integrable_bounded μ _ ((measurable_of_countable (G s)).comp hk) 1
          (fun x => gb s (repr (key x)))) eps (cg s)
    let E := fun xs : Fin n → A => ∃ s, 2*L*B'+u < p.expect (G s)-FinDist.avg (G s) xs
    have subset : event ⊆ {xs | E (fun i => key (xs i))} := by
      rintro xs ⟨s,hs⟩
      use s
      have C := (abs_le.mp cb).1
      have V := (abs_le.mp (cp s)).2
      have W := (abs_le.mp (record_avg_close hn (g s) (G s) xs (fun i => key (xs i)) eps
        (fun i => cg s (xs i)))).1
      nlinarith only [hs,heq,V,W,mul_nonneg (show 0 ≤ 2*L by positivity) (show 0 ≤ B-B'+eps by linarith only [C])]
    have finite := fused_population_upper p hn (fun _ : A => (1:ℝ)) F F
      (by simpa [fused] using (fun s a => fb s (repr a))) (fun a => loss (repr a)) L hL
      (by simpa [fused] using (fun s a => hl s (repr a))) (fun a => lip (repr a)) u hu
    have fe : fused (fun _ : A => (1:ℝ)) F F = F := by funext s a; simp [fused]
    rw [fe] at finite
    calc
      law.real event ≤ law.real {xs | E (fun i => key (xs i))} := measureReal_mono subset
      _ = p.probEvent E := binned_record_event μ key hk E
      _ ≤ Real.exp (-2*(n:ℝ)*u^2) := by exact finite
  have hc : Continuous (fun u : ℝ => Real.exp (-2*(n:ℝ)*u^2)) := by fun_prop
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Iio t)))
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu using approx u hu.1 hu.2

end QuantumMachineLearning.SoftExpertFusionSharedCapacity
