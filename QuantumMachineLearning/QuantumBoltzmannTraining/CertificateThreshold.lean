module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!

# The certificate threshold (round 50): abstract core and the repelling core

Research draft `round50-certificate-threshold`,
Proposition 50 (A)-(D), in an abstract form.

Round 50 asks what a device that answers with a state `ρ̃_θ` instead of the nominal model state `ρ_θ`
can still certify about the moments of a Pauli family. The abstract setting is a type `S` of states, a
trace distance `TD`, a moment map `μ : S → Fin m → ℝ`, a target state, and the two model maps
`truth : θ ↦ ρ_θ` and `device : θ ↦ ρ̃_θ`, together with

* the triangle inequality for `TD`, and its symmetry;
* the moment bound `|μ a j - μ b j| ≤ 2 * TD a b` in every coordinate `j`, and `|μ σ j| ≤ 1` (a Pauli
  moment lies in `[-1, 1]`);
* device accuracy `TD (device θ) (truth θ) ≤ η`.

`residual σ j` is `|μ σ j - μ target j|`, `Good σ` says every residual is at most `ε`, and
`Certifies θ` says every state within `η` of the reported state `device θ` is `Good`.

Proved here:

* `CertSetup.cert_sound` — (A) soundness: a certificate forces the true state `truth θ` to be `ε`-good;
* `CertSetup.cert_sufficient` — (B) a usable sufficient condition: if the reported state's residual is
  at most `ε - 2η` in every coordinate, the answer certifies;
* `CertSetup.cert_exists` — (C) with `η ≤ ε/4`, a point whose true residual is at most `ε - 4η` is
  certified, for every valid device;
* `CertSetup.ball_upper`, `CertSetup.ball_lower` — the moment range inside the `η`-ball, saturated at
  `±1`: `μ σ j ≤ min 1 (μ σ̃ j + 2η)` and `max (-1) (μ σ̃ j - 2η) ≤ μ σ j`;
* `CertSetup.repel_up`, `CertSetup.repel_down` — (D2) the arithmetic core of the repelling device,
  upward (`x > a`) and downward (`x ≤ a`): with `η > ε/4` and a target that is not nearly extremal in
  this coordinate (`1 - |a| > ε`), moving weight `w = min η ((1 - x)/2)` (resp. `min η ((1 + x)/2)`)
  towards the nearer eigenspace of `P_j` reports `x + 2w` (resp. `x - 2w`), and the saturated moment
  range of that report crosses `a ± ε`, i.e.
  `a + ε < min 1 (x + 2w + 2 * min η ((1 + x)/2 + w))` upward and
  `max (-1) (x - 2w - 2 * min η ((1 - x)/2 + w)) < a - ε` downward;
* `CertSetup.not_certifies_of_upper` — if the saturated upper end of that range is attained by a state
  of the ball and already exceeds `μ target j + ε`, the answer is not an `ε`-certificate.

The saturation at `±1` matters: what a state of the ball can actually reach is
`[max (-1) (μ σ' j - 2η), min 1 (μ σ' j + 2η)]`, not the uncapped `μ σ' j ± 2η`; the earlier form of
D2 read the reachable end without the cap and is not a criterion for a missing certificate.

Symmetry (`td_symm`): soundness has to move the validity ball of the device from `device θ` to
`truth θ`, and the triangle inequality alone cannot exchange the two arguments of `TD`. Trace distance
is symmetric, so symmetry is recorded as a field instead of being left implicit.

Not covered: the quantum-mechanical construction of `S`, `TD` and `μ` (density matrices, trace
distance, the moment map of a Pauli family, the `+1`/`-1` eigenspace projections behind D2), the
attainability hypothesis `hach` of `not_certifies_of_upper`, and the sharpness of the `ε/4` threshold
itself.
-/

@[expose] public section

namespace QuantumMachineLearning.QuantumBoltzmannTraining

/-- Abstract core of the round-50 certificate threshold. `S` stands for states, `TD` for trace
distance, `μ` for the moment map of a Pauli family, `target` for the target state, `truth` for the
nominal model `θ ↦ ρ_θ`, `device` for the device's answer `θ ↦ ρ̃_θ`. -/
structure CertSetup (m : ℕ) (S : Type*) where
  TD : S → S → ℝ
  μ : S → Fin m → ℝ
  target : S
  truth : S → S
  device : S → S
  η : ℝ
  ε : ℝ
  td_triangle : ∀ a b c, TD a c ≤ TD a b + TD b c
  td_symm : ∀ a b, TD a b = TD b a
  moment_le : ∀ a b j, |μ a j - μ b j| ≤ 2 * TD a b
  moment_bound : ∀ σ j, |μ σ j| ≤ 1
  valid : ∀ θ, TD (device θ) (truth θ) ≤ η

namespace CertSetup

variable {m : ℕ} {S : Type*} (h : CertSetup m S)

/-- Residual of state `σ` in coordinate `j` against the target moment. -/
def residual (σ : S) (j : Fin m) : ℝ := |h.μ σ j - h.μ h.target j|

/-- `σ` is `ε`-good: every coordinate matches the target within `ε`. -/
def Good (σ : S) : Prop := ∀ j : Fin m, h.residual σ j ≤ h.ε

/-- The device's answer at `θ` is an `ε`-certificate: every state within `η` of it is `ε`-good. -/
def Certifies (θ : S) : Prop := ∀ σ, h.TD σ (h.device θ) ≤ h.η → h.Good σ

/-- (A) Soundness. -/
lemma cert_sound {θ : S} (hc : h.Certifies θ) : h.Good (h.truth θ) := by
  have hball : h.TD (h.truth θ) (h.device θ) ≤ h.η := by
    rw [h.td_symm (h.truth θ) (h.device θ)]
    exact h.valid θ
  exact hc (h.truth θ) hball

/-- (B) A usable sufficient condition for a certificate. The estimate does not need `0 ≤ η`
(negative accuracy only makes the ball empty), so the hypothesis is not used by the proof below. -/
lemma cert_sufficient {θ : S} (_hη : 0 ≤ h.η)
    (hr : ∀ j, h.residual (h.device θ) j ≤ h.ε - 2 * h.η) : h.Certifies θ := by
  intro σ hσ j
  have h1 : |h.μ σ j - h.μ (h.device θ) j| ≤ 2 * h.η :=
    le_trans (h.moment_le σ (h.device θ) j) (by linarith)
  have h2 := hr j
  have h3 : h.μ σ j - h.μ h.target j
      = (h.μ σ j - h.μ (h.device θ) j) + (h.μ (h.device θ) j - h.μ h.target j) := by ring
  simp only [CertSetup.residual] at h2 ⊢
  rw [h3]
  have h4 := abs_add_le (h.μ σ j - h.μ (h.device θ) j) (h.μ (h.device θ) j - h.μ h.target j)
  linarith

/-- (C) With device accuracy `η ≤ ε/4`, a point whose true residual is at most `ε - 4η` is
certified for every valid device. -/
lemma cert_exists {θ : S} (hη : 0 ≤ h.η)
    (hr : ∀ j, h.residual (h.truth θ) j ≤ h.ε - 4 * h.η) : h.Certifies θ := by
  refine cert_sufficient h hη ?_
  intro j
  have h1 : |h.μ (h.device θ) j - h.μ (h.truth θ) j| ≤ 2 * h.η :=
    le_trans (h.moment_le (h.device θ) (h.truth θ) j) (by linarith [h.valid θ])
  have h2 := hr j
  have h3 : h.μ (h.device θ) j - h.μ h.target j
      = (h.μ (h.device θ) j - h.μ (h.truth θ) j) + (h.μ (h.truth θ) j - h.μ h.target j) := by ring
  simp only [CertSetup.residual] at h2 ⊢
  rw [h3]
  have h4 := abs_add_le (h.μ (h.device θ) j - h.μ (h.truth θ) j) (h.μ (h.truth θ) j - h.μ h.target j)
  linarith

/-- Upper end of the moment range inside the `η`-ball, saturated at `1`. The estimate does not need
`0 ≤ η` (a negative accuracy only makes the ball empty). -/
lemma ball_upper {σ τ : S} {j : Fin m} (_hη : 0 ≤ h.η) (ht : h.TD σ τ ≤ h.η) :
    h.μ σ j ≤ min 1 (h.μ τ j + 2 * h.η) := by
  have h1 : h.μ σ j ≤ 1 := (abs_le.mp (h.moment_bound σ j)).2
  have h2 : h.μ σ j - h.μ τ j ≤ 2 * h.TD σ τ := (abs_le.mp (h.moment_le σ τ j)).2
  refine le_min h1 ?_
  linarith

/-- Lower end of the moment range inside the `η`-ball, saturated at `-1`. -/
lemma ball_lower {σ τ : S} {j : Fin m} (_hη : 0 ≤ h.η) (ht : h.TD σ τ ≤ h.η) :
    max (-1) (h.μ τ j - 2 * h.η) ≤ h.μ σ j := by
  have h1 : -1 ≤ h.μ σ j := (abs_le.mp (h.moment_bound σ j)).1
  have h2 : -(2 * h.TD σ τ) ≤ h.μ σ j - h.μ τ j := (abs_le.mp (h.moment_le σ τ j)).1
  refine max_le h1 ?_
  linarith

set_option linter.unusedVariables false in
/-- (D2, upward move) Target moment `a`, true moment `x > a`, device accuracy `η`, tolerance `ε`.
The device moves weight `w = min η ((1 - x)/2)` to the `+1` eigenspace of `P_j`; the reported moment
is `x + 2w`, and the moment range of the `η`-ball around that report, saturated at `1`, is
`min 1 (x + 2w + 2 * min η ((1 + x)/2 + w))`. If `η > ε/4` and the target is not nearly extremal in
this coordinate (`1 - |a| > ε`), that upper end crosses `a + ε`. The hypotheses `0 < ε`,
`ε < 1` and `|a| ≤ 1` are part of the interface; the arithmetic below does not need them. -/
@[nolint unusedArguments]
lemma repel_up {a x η ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hηε : ε / 4 < η)
    (ha : |a| ≤ 1) (ha2 : ε < 1 - |a|) (hx : |x| ≤ 1) (hax : 0 < x - a)
    (w : ℝ) (hw : w = min η ((1 - x) / 2)) :
    a + ε < min 1 (x + 2 * w + 2 * min η ((1 + x) / 2 + w)) := by
  have hx0 : -1 ≤ x := (abs_le.mp hx).1
  have htop : a + ε < 1 := by linarith [le_abs_self a]
  refine lt_min htop ?_
  rw [hw]
  by_cases hcase : η ≤ (1 - x) / 2
  · rw [min_eq_left hcase]
    have hmin : min η ((1 + x) / 2 + η) = η := min_eq_left (by linarith)
    rw [hmin]
    linarith
  · have hcase' : (1 - x) / 2 ≤ η := le_of_not_ge hcase
    rw [min_eq_right hcase']
    have hsum : x + 2 * ((1 - x) / 2) = 1 := by ring
    have hmin : (1 + x) / 2 + (1 - x) / 2 = (1 : ℝ) := by ring
    rw [hsum, hmin]
    have hpos : 0 < min η 1 := lt_min hη one_pos
    linarith

set_option linter.unusedVariables false in
/-- (D2, downward move) symmetric case `x ≤ a`: weight `w = min η ((1 + x)/2)`, reported moment
`x - 2w`, and the saturated lower end of the moment range of the `η`-ball around it lies below
`a - ε`. The same remark on the interface hypotheses applies. -/
@[nolint unusedArguments]
lemma repel_down {a x η ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hηε : ε / 4 < η)
    (ha : |a| ≤ 1) (ha2 : ε < 1 - |a|) (hx : |x| ≤ 1) (hax : x - a ≤ 0)
    (w : ℝ) (hw : w = min η ((1 + x) / 2)) :
    max (-1) (x - 2 * w - 2 * min η ((1 - x) / 2 + w)) < a - ε := by
  have hx1 : x ≤ 1 := (abs_le.mp hx).2
  have hbot : -1 < a - ε := by linarith [neg_abs_le a]
  refine max_lt hbot ?_
  rw [hw]
  by_cases hcase : η ≤ (1 + x) / 2
  · rw [min_eq_left hcase]
    have hmin : min η ((1 - x) / 2 + η) = η := min_eq_left (by linarith)
    rw [hmin]
    linarith
  · have hcase' : (1 + x) / 2 ≤ η := le_of_not_ge hcase
    rw [min_eq_right hcase']
    have hsum : x - 2 * ((1 + x) / 2) = -1 := by ring
    have hmin : (1 - x) / 2 + (1 + x) / 2 = (1 : ℝ) := by ring
    rw [hsum, hmin]
    have hpos : 0 < min η 1 := lt_min hη one_pos
    linarith

/-- The saturated upper end of the ball's moment range, when a state of the ball attains it, makes the
answer fail to certify: that state is within `η` of the report but its residual exceeds `ε`. The
hypothesis `0 ≤ η` is part of the interface and is not needed by the proof. -/
lemma not_certifies_of_upper {θ : S} {j : Fin m} (_hη : 0 ≤ h.η)
    (hreach : h.μ h.target j + h.ε < min 1 (h.μ (h.device θ) j + 2 * h.η))
    (hach : ∃ σ : S, h.TD σ (h.device θ) ≤ h.η ∧
      h.μ σ j = min 1 (h.μ (h.device θ) j + 2 * h.η)) :
    ¬ h.Certifies θ := by
  intro hc
  obtain ⟨σ, ht, hm⟩ := hach
  have hres : h.residual σ j ≤ h.ε := hc σ ht j
  simp only [CertSetup.residual] at hres
  have hlt : h.μ h.target j + h.ε < h.μ σ j := by
    rw [hm]
    exact hreach
  have hd : h.ε < h.μ σ j - h.μ h.target j := by linarith
  have habs : h.ε < |h.μ σ j - h.μ h.target j| := lt_of_lt_of_le hd (le_abs_self _)
  linarith

end CertSetup

end QuantumMachineLearning.QuantumBoltzmannTraining
