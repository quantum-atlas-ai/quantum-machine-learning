module

public import QuantumMachineLearning.QuantumParameterGeneration.PairSpinKernel
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

set_option autoImplicit false

namespace Qatlib.QuantumParameterGeneration

open scoped Classical

private theorem expansion_step
    (B h d H D Z Y P Zp Yp : ℝ)
    (hB : 0 ≤ B) (hd : 0 ≤ d) (hh : |h| ≤ H) (hD : d ≤ D)
    (hz : |Z| ≤ Zp) (hc : |Z - Y| ≤ Zp - Yp)
    (hk : |Z - 2 * Y + P| ≤ Zp - 2 * Yp + P) :
    |(B + 2 * h + d) * Z| ≤ (B + 2 * H + D) * Zp ∧
    |(B + 2 * h + d) * Z - (B + h) * Y| ≤
      (B + 2 * H + D) * Zp - (B + H) * Yp ∧
    |(B + 2 * h + d) * Z - 2 * ((B + h) * Y) + B * P| ≤
      (B + 2 * H + D) * Zp - 2 * ((B + H) * Yp) + B * P := by
  have hH : 0 ≤ H := (abs_nonneg h).trans hh
  have hDD : 0 ≤ D := hd.trans hD
  have hl := (abs_le.mp hh).1
  have hu := (abs_le.mp hh).2
  have cb : |B + h| ≤ B + H := abs_le.mpr ⟨by linarith, by linarith⟩
  have cz : |B + 2 * h + d| ≤ B + 2 * H + D :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have cd : |h + d| ≤ H + D := abs_le.mpr ⟨by linarith, by linarith⟩
  have ch : |2 * h| ≤ 2 * H := abs_le.mpr ⟨by linarith, by linarith⟩
  have bC : |(B + h) * (Z - Y)| ≤ (B + H) * (Zp - Yp) := by
    rw [abs_mul]
    exact mul_le_mul cb hc (abs_nonneg _) (by positivity)
  have dZ : |(h + d) * Z| ≤ (H + D) * Zp := by
    rw [abs_mul]
    exact mul_le_mul cd hz (abs_nonneg _) (by positivity)
  have bK : |B * (Z - 2 * Y + P)| ≤ B * (Zp - 2 * Yp + P) := by
    rw [abs_mul, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left hk hB
  have hC : |(2 * h) * (Z - Y)| ≤ (2 * H) * (Zp - Yp) := by
    rw [abs_mul]
    exact mul_le_mul ch hc (abs_nonneg _) (by positivity)
  have ddZ : |d * Z| ≤ D * Zp := by
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul hD hz (abs_nonneg _) hDD
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul cz hz (abs_nonneg _) (by positivity)
  · calc
      |(B + 2 * h + d) * Z - (B + h) * Y| =
          |(B + h) * (Z - Y) + (h + d) * Z| := congrArg abs (by ring)
      _ ≤ |(B + h) * (Z - Y)| + |(h + d) * Z| := abs_add_le _ _
      _ ≤ (B + H) * (Zp - Yp) + (H + D) * Zp := add_le_add bC dZ
      _ = (B + 2 * H + D) * Zp - (B + H) * Yp := by ring
  · calc
      |(B + 2 * h + d) * Z - 2 * ((B + h) * Y) + B * P| =
          |B * (Z - 2 * Y + P) + (2 * h) * (Z - Y) + d * Z| :=
        congrArg abs (by ring)
      _ ≤ |B * (Z - 2 * Y + P) + (2 * h) * (Z - Y)| + |d * Z| := abs_add_le _ _
      _ ≤ (|B * (Z - 2 * Y + P)| + |(2 * h) * (Z - Y)|) + |d * Z| :=
        add_le_add (abs_add_le _ _) (le_refl _)
      _ ≤ (B * (Zp - 2 * Yp + P) + (2 * H) * (Zp - Yp)) + D * Zp :=
        add_le_add (add_le_add bK hC) ddZ
      _ = (B + 2 * H + D) * Zp - 2 * ((B + H) * Yp) + B * P := by ring

private theorem productExpansion_joint {ι : Type*}
    (B h d H D : ι → ℝ) (s : Finset ι) :
    (∀ i ∈ s, 0 ≤ B i) → (∀ i ∈ s, 0 ≤ d i) →
    (∀ i ∈ s, |h i| ≤ H i) → (∀ i ∈ s, d i ≤ D i) →
    |s.prod (fun i => B i + 2 * h i + d i)| ≤
      s.prod (fun i => B i + 2 * H i + D i) ∧
    |s.prod (fun i => B i + 2 * h i + d i) - s.prod (fun i => B i + h i)| ≤
      s.prod (fun i => B i + 2 * H i + D i) - s.prod (fun i => B i + H i) ∧
    |s.prod (fun i => B i + 2 * h i + d i) -
        2 * s.prod (fun i => B i + h i) + s.prod B| ≤
      s.prod (fun i => B i + 2 * H i + D i) -
        2 * s.prod (fun i => B i + H i) + s.prod B := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _; norm_num
  | @insert i s hi ih =>
    intro hB hd hh hD
    have hBs : ∀ j ∈ s, 0 ≤ B j := fun j hj => hB j (Finset.mem_insert_of_mem hj)
    have hds : ∀ j ∈ s, 0 ≤ d j := fun j hj => hd j (Finset.mem_insert_of_mem hj)
    have hhs : ∀ j ∈ s, |h j| ≤ H j := fun j hj => hh j (Finset.mem_insert_of_mem hj)
    have hDs : ∀ j ∈ s, d j ≤ D j := fun j hj => hD j (Finset.mem_insert_of_mem hj)
    rcases ih hBs hds hhs hDs with ⟨hz, hc, hk⟩
    simpa only [Finset.prod_insert hi] using
      expansion_step (B i) (h i) (d i) (H i) (D i)
        (s.prod (fun j => B j + 2 * h j + d j)) (s.prod (fun j => B j + h j))
        (s.prod B) (s.prod (fun j => B j + 2 * H j + D j))
        (s.prod (fun j => B j + H j))
        (hB i (Finset.mem_insert_self i s)) (hd i (Finset.mem_insert_self i s))
        (hh i (Finset.mem_insert_self i s)) (hD i (Finset.mem_insert_self i s)) hz hc hk

/-- Product expansion envelope, including arbitrary signed linear errors. -/
theorem productExpansion_abs_le {ι : Type*}
    (s : Finset ι) (B h d H D : ι → ℝ)
    (hB : ∀ i ∈ s, 0 ≤ B i) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hh : ∀ i ∈ s, |h i| ≤ H i) (hD : ∀ i ∈ s, d i ≤ D i) :
    |s.prod (fun i => B i + 2 * h i + d i) -
        2 * s.prod (fun i => B i + h i) + s.prod B| ≤
      s.prod (fun i => B i + 2 * H i + D i) -
        2 * s.prod (fun i => B i + H i) + s.prod B :=
  (productExpansion_joint B h d H D s hB hd hh hD).2.2



/-- Exact endpoints of a weighted displacement; the fitted value is unrestricted. -/
theorem intervalWeightedError_bounds (l r x u : ℝ) (hl : l ≤ x) (hr : x ≤ r) :
    min (u * (l - u)) (u * (r - u)) ≤ u * (x - u) ∧
      u * (x - u) ≤ max (u * (l - u)) (u * (r - u)) := by
  rcases le_total 0 u with hu | hu
  · exact ⟨(min_le_left _ _).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hl u) hu),
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hr u) hu).trans
        (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans
      (mul_le_mul_of_nonpos_left (sub_le_sub_right hr u) hu),
      (mul_le_mul_of_nonpos_left (sub_le_sub_right hl u) hu).trans
        (le_max_left _ _)⟩

/-- The largest squared displacement on an interval occurs at an endpoint. -/
theorem intervalSquaredError_le (l r x u : ℝ) (hl : l ≤ x) (hr : x ≤ r) :
    (x - u) ^ 2 ≤ max ((l - u) ^ 2) ((r - u) ^ 2) := by
  rcases le_total x u with hxu | hux
  · have hsq : (x - u) ^ 2 ≤ (l - u) ^ 2 := by nlinarith
    exact hsq.trans (le_max_left _ _)
  · have hsq : (x - u) ^ 2 ≤ (r - u) ^ 2 := by nlinarith
    exact hsq.trans (le_max_right _ _)

def pairLinearError (a b c u v w : ℝ) : ℝ :=
  u * (a - u) + v * (b - v) + w * (c - w)

def pairSquaredError (a b c u v w : ℝ) : ℝ :=
  (a - u) ^ 2 + (b - v) ^ 2 + (c - w) ^ 2

def pairBoxLinearLo (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  min (u * (la - u)) (u * (ra - u)) +
    min (v * (lb - v)) (v * (rb - v)) +
    min (w * (lc - w)) (w * (rc - w))

def pairBoxLinearHi (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  max (u * (la - u)) (u * (ra - u)) +
    max (v * (lb - v)) (v * (rb - v)) +
    max (w * (lc - w)) (w * (rc - w))

def pairBoxH (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  max |pairBoxLinearLo la ra lb rb lc rc u v w|
    |pairBoxLinearHi la ra lb rb lc rc u v w|

def pairBoxD (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  max ((la - u) ^ 2) ((ra - u) ^ 2) +
    max ((lb - v) ^ 2) ((rb - v) ^ 2) +
    max ((lc - w) ^ 2) ((rc - w) ^ 2)

/-- The exact rectangular-box formulas used by the numerical certificate.
Only the true triple is constrained to the box; the fitted triple is arbitrary. -/
theorem pairBox_local_bounds (la ra lb rb lc rc a b c u v w : ℝ)
    (ha : la ≤ a ∧ a ≤ ra) (hb : lb ≤ b ∧ b ≤ rb) (hc : lc ≤ c ∧ c ≤ rc) :
    |pairLinearError a b c u v w| ≤ pairBoxH la ra lb rb lc rc u v w ∧
      pairSquaredError a b c u v w ≤ pairBoxD la ra lb rb lc rc u v w := by
  rcases intervalWeightedError_bounds la ra a u ha.1 ha.2 with ⟨hal, har⟩
  rcases intervalWeightedError_bounds lb rb b v hb.1 hb.2 with ⟨hbl, hbr⟩
  rcases intervalWeightedError_bounds lc rc c w hc.1 hc.2 with ⟨hcl, hcr⟩
  have hlo : pairBoxLinearLo la ra lb rb lc rc u v w ≤ pairLinearError a b c u v w :=
    add_le_add (add_le_add hal hbl) hcl
  have hhi : pairLinearError a b c u v w ≤ pairBoxLinearHi la ra lb rb lc rc u v w :=
    add_le_add (add_le_add har hbr) hcr
  constructor
  · apply abs_le.mpr
    constructor
    · have hn := neg_abs_le (pairBoxLinearLo la ra lb rb lc rc u v w)
      have hm := le_max_left |pairBoxLinearLo la ra lb rb lc rc u v w|
        |pairBoxLinearHi la ra lb rb lc rc u v w|
      unfold pairBoxH
      linarith
    · exact hhi.trans ((le_abs_self _).trans (le_max_right _ _))
  · exact add_le_add (add_le_add
      (intervalSquaredError_le la ra a u ha.1 ha.2)
      (intervalSquaredError_le lb rb b v hb.1 hb.2))
      (intervalSquaredError_le lc rc c w hc.1 hc.2)


def pairFitEnergy (u v w : ℝ) : ℝ := 1 + u ^ 2 + v ^ 2 + w ^ 2

noncomputable def pairExpansionBound {ι : Type*} [Fintype ι]
    (u v w H D : ι → ℝ) : ℝ :=
  (∏ i, (pairFitEnergy (u i) (v i) (w i) + 2 * H i + D i)) -
    2 * (∏ i, (pairFitEnergy (u i) (v i) (w i) + H i)) +
    ∏ i, pairFitEnergy (u i) (v i) (w i)

/-- Algebraic identity valid for every pair of real triples, without admissibility. -/
theorem pairKernelContrast_eq_expansion {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) :
    pairKernelContrast a b c u v w =
      (∏ i, (pairFitEnergy (u i) (v i) (w i) +
        2 * pairLinearError (a i) (b i) (c i) (u i) (v i) (w i) +
        pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i))) -
      2 * (∏ i, (pairFitEnergy (u i) (v i) (w i) +
        pairLinearError (a i) (b i) (c i) (u i) (v i) (w i))) +
      ∏ i, pairFitEnergy (u i) (v i) (w i) := by
  have ha : (fun i => 1 + a i * a i + b i * b i + c i * c i) =
      (fun i => pairFitEnergy (u i) (v i) (w i) +
        2 * pairLinearError (a i) (b i) (c i) (u i) (v i) (w i) +
        pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i)) := by
    funext i
    unfold pairFitEnergy pairLinearError pairSquaredError
    ring
  have hab : (fun i => 1 + a i * u i + b i * v i + c i * w i) =
      (fun i => pairFitEnergy (u i) (v i) (w i) +
        pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)) := by
    funext i
    unfold pairFitEnergy pairLinearError
    ring
  have hb : (fun i => 1 + u i * u i + v i * v i + w i * w i) =
      (fun i => pairFitEnergy (u i) (v i) (w i)) := by
    funext i
    unfold pairFitEnergy
    ring
  unfold pairKernelContrast pairProductKernel
  rw [ha, hab, hb]

theorem pairKernelContrast_abs_le_expansion {ι : Type*} [Fintype ι]
    (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)| ≤ H i)
    (hd : ∀ i, pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i) ≤ D i) :
    |pairKernelContrast a b c u v w| ≤ pairExpansionBound u v w H D := by
  rw [pairKernelContrast_eq_expansion]
  exact productExpansion_abs_le Finset.univ
    (fun i => pairFitEnergy (u i) (v i) (w i))
    (fun i => pairLinearError (a i) (b i) (c i) (u i) (v i) (w i))
    (fun i => pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i)) H D
    (by intro i _; unfold pairFitEnergy; positivity)
    (by intro i _; unfold pairSquaredError; positivity)
    (fun i _ => hh i) (fun i _ => hd i)

theorem pairKernelContrast_le_expansion {ι : Type*} [Fintype ι]
    (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)| ≤ H i)
    (hd : ∀ i, pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i) ≤ D i) :
    pairKernelContrast a b c u v w ≤ pairExpansionBound u v w H D :=
  (le_abs_self _).trans (pairKernelContrast_abs_le_expansion a b c u v w H D hh hd)

theorem pairExpansionBound_nonneg {ι : Type*} [Fintype ι]
    (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)| ≤ H i)
    (hd : ∀ i, pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i) ≤ D i) :
    0 ≤ pairExpansionBound u v w H D :=
  (abs_nonneg _).trans (pairKernelContrast_abs_le_expansion a b c u v w H D hh hd)

theorem pairKernelContrast_le_safeMin {ι : Type*} [Fintype ι]
    (a b c u v w H D : ι → ℝ) (Q : ℝ)
    (hh : ∀ i, |pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)| ≤ H i)
    (hd : ∀ i, pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i) ≤ D i)
    (hQ : pairKernelContrast a b c u v w ≤ Q) :
    pairKernelContrast a b c u v w ≤ min Q (pairExpansionBound u v w H D) :=
  le_min hQ (pairKernelContrast_le_expansion a b c u v w H D hh hd)


noncomputable def pairBoxExpansionBound {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) : ℝ :=
  pairExpansionBound u v w
    (fun i => pairBoxH (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))
    (fun i => pairBoxD (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))

theorem pairKernelContrast_le_boxExpansion {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    pairKernelContrast a b c u v w ≤ pairBoxExpansionBound la ra lb rb lc rc u v w := by
  apply pairKernelContrast_le_expansion
  · intro i
    exact (pairBox_local_bounds (la i) (ra i) (lb i) (rb i) (lc i) (rc i)
      (a i) (b i) (c i) (u i) (v i) (w i) (ha i) (hb i) (hc i)).1
  · intro i
    exact (pairBox_local_bounds (la i) (ra i) (lb i) (rb i) (lc i) (rc i)
      (a i) (b i) (c i) (u i) (v i) (w i) (ha i) (hb i) (hc i)).2

theorem pairKernelContrast_nonneg {ι : Type*} [Fintype ι]
    (a b c u v w : ι → ℝ) :
    0 ≤ pairKernelContrast a b c u v w := by
  rw [← pairProductWeight_sq_dist]
  exact div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)

theorem pairRecordScale_pos (ι Y : Type*) [Fintype ι] [Fintype Y] [Nonempty Y] :
    0 < pairRecordScale ι Y := by
  unfold pairRecordScale
  positivity

/-- The original record alphabet includes both informative pairs and nuisance slots. -/
theorem pairRecordScale_eq_card {ι X Y : Type*} [Fintype ι] [Fintype X] [Fintype Y]
    (e : X ≃ (ι → Bool × Bool) × Y) :
    pairRecordScale ι Y = (Fintype.card X : ℝ) := by
  have he : Fintype.card X = 4 ^ Fintype.card ι * Fintype.card Y := by
    simpa [Fintype.card_prod, Fintype.card_fun] using Fintype.card_congr e
  unfold pairRecordScale
  exact_mod_cast he.symm

theorem pairRecordProb_sq_dist_le_of_kernel_le {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) (Q : ℝ)
    (hQ : pairKernelContrast a b c u v w ≤ Q) :
    (∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) ≤
      Q / pairRecordScale ι Y := by
  rw [pairRecordProb_sq_dist]
  exact div_le_div_of_nonneg_right hQ (pairRecordScale_pos ι Y).le

theorem pairRecordProb_mean_sq_le_of_kernel_le {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) (Q : ℝ)
    (hQ : pairKernelContrast a b c u v w ≤ Q) :
    (∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ) ≤ Q / pairRecordScale ι Y ^ 2 := by
  rw [← pairRecordScale_eq_card e]
  have ht := div_le_div_of_nonneg_right
    (pairRecordProb_sq_dist_le_of_kernel_le e a b c u v w Q hQ)
    (pairRecordScale_pos ι Y).le
  simpa only [div_div, pow_two] using ht

/-- RMS over every original record, with the full alphabet scale in the denominator. -/
theorem pairRecordProb_rms_le_of_kernel_le {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) (Q : ℝ)
    (hQ : pairKernelContrast a b c u v w ≤ Q) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤ Real.sqrt Q / pairRecordScale ι Y := by
  have hQ0 : 0 ≤ Q := (pairKernelContrast_nonneg a b c u v w).trans hQ
  have ht := Real.sqrt_le_sqrt (pairRecordProb_mean_sq_le_of_kernel_le e a b c u v w Q hQ)
  simpa only [Real.sqrt_div hQ0, Real.sqrt_sq (pairRecordScale_pos ι Y).le] using ht

theorem pairRecordProb_readout_sq_le_of_kernel_le {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ)
    (f : X → ℝ) (Q : ℝ) (hQ : pairKernelContrast a b c u v w ≤ Q) :
    (∑ x, f x * (pairRecordProb e a b c x - pairRecordProb e u v w x)) ^ 2 ≤
      ((∑ x, (f x) ^ 2) / pairRecordScale ι Y) * Q := by
  exact (pairRecordProb_readout_sq_le e a b c u v w f).trans
    (mul_le_mul_of_nonneg_left hQ
      (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        (pairRecordScale_pos ι Y).le))



theorem pairRecordProb_rms_le_expansion {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)| ≤ H i)
    (hd : ∀ i, pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i) ≤ D i) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤
      Real.sqrt (pairExpansionBound u v w H D) / pairRecordScale ι Y :=
  pairRecordProb_rms_le_of_kernel_le e a b c u v w _
    (pairKernelContrast_le_expansion a b c u v w H D hh hd)

theorem pairRecordProb_rms_le_boxExpansion {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤
      Real.sqrt (pairBoxExpansionBound la ra lb rb lc rc u v w) / pairRecordScale ι Y :=
  pairRecordProb_rms_le_of_kernel_le e a b c u v w _
    (pairKernelContrast_le_boxExpansion la ra lb rb lc rc a b c u v w ha hb hc)

theorem pairRecordProb_readout_sq_le_boxExpansion {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (la ra lb rb lc rc a b c u v w : ι → ℝ)
    (f : X → ℝ) (ha : ∀ i, la i ≤ a i ∧ a i ≤ ra i)
    (hb : ∀ i, lb i ≤ b i ∧ b i ≤ rb i)
    (hc : ∀ i, lc i ≤ c i ∧ c i ≤ rc i) :
    (∑ x, f x * (pairRecordProb e a b c x - pairRecordProb e u v w x)) ^ 2 ≤
      ((∑ x, (f x) ^ 2) / pairRecordScale ι Y) *
        pairBoxExpansionBound la ra lb rb lc rc u v w :=
  pairRecordProb_readout_sq_le_of_kernel_le e a b c u v w f _
    (pairKernelContrast_le_boxExpansion la ra lb rb lc rc a b c u v w ha hb hc)



/-- The program's normalized squared RMS equals the kernel contrast exactly. -/
theorem pairRecordProb_scaled_mean_sq_eq {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w : ι → ℝ) :
    pairRecordScale ι Y ^ 2 *
      ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) = pairKernelContrast a b c u v w := by
  rw [← pairRecordScale_eq_card e, pairRecordProb_sq_dist]
  field_simp [(ne_of_gt (pairRecordScale_pos ι Y))]

theorem pairRecordProb_scaled_rms_le_expansion {ι X Y : Type*}
    [Fintype ι] [Fintype X] [Fintype Y] [Nonempty Y]
    (e : X ≃ (ι → Bool × Bool) × Y) (a b c u v w H D : ι → ℝ)
    (hh : ∀ i, |pairLinearError (a i) (b i) (c i) (u i) (v i) (w i)| ≤ H i)
    (hd : ∀ i, pairSquaredError (a i) (b i) (c i) (u i) (v i) (w i) ≤ D i) :
    pairRecordScale ι Y *
      Real.sqrt ((∑ x, (pairRecordProb e a b c x - pairRecordProb e u v w x) ^ 2) /
        (Fintype.card X : ℝ)) ≤ Real.sqrt (pairExpansionBound u v w H D) := by
  have ht := mul_le_mul_of_nonneg_left
    (pairRecordProb_rms_le_expansion e a b c u v w H D hh hd)
    (pairRecordScale_pos ι Y).le
  simpa only [mul_div_cancel₀ _ (ne_of_gt (pairRecordScale_pos ι Y))] using ht

end Qatlib.QuantumParameterGeneration
