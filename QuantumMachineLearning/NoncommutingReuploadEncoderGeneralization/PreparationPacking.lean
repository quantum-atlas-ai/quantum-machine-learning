module

public import QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization.BornCapacity
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

set_option autoImplicit false
set_option warningAsError true

/-!
# The same trainable first layer requires exponentially many state centers

Binary endpoints of independent bounded slope rows are evaluated at the
same unit input as the prediction theorem. A local Z test reads one or zero
on every coordinate. Thus a trace-norm center of radius less than one half
can cover only one of the 2^m preparations, even if centers may be arbitrary
complex matrices.

-/

namespace QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization

open Matrix
open scoped Matrix.Norms.L2Operator Classical

/-- Azimuth-free Y uploads, each evaluated at unit input with either legal slope. -/
@[expose] public noncomputable def binaryPreparation {m : ℕ} (b : Fin m → Bool) :=
  preparedDensity (fun i => if b i then Real.pi/2 else 0)

/-- Z on one control, as a diagonal observable of the whole register. -/
@[expose] public noncomputable def controlObs {m : ℕ} (j : Fin m) :
    Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ :=
  Matrix.diagonal (fun i => (spinZ (i.1 j):ℂ))

/-- The bit-wise preparation endpoints have marginal Z score 0 or 1. -/
public theorem binary_control_readout {m : ℕ} (b : Fin m → Bool) (j : Fin m) :
    ((binaryPreparation b * controlObs j).trace).re = if b j then 0 else 1 := by
  rw [binaryPreparation,controlObs,born_diagonal,preparedMean_control]
  cases b j <;> simp

/-- Trace-norm proximity to the center restricts each actual observed Z coordinate. -/
private theorem readout_distance {m : ℕ} (j : Fin m)
    (A D : Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ) :
    |(A*controlObs j).trace.re-(D*controlObs j).trace.re| ≤ (A-D).traceNorm := by
  have hZ : ‖controlObs j‖ ≤ 1 := by
    rw [controlObs,Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro a
    cases h : a.1 j <;> simp [spinZ]
  rw [← Complex.sub_re,← Matrix.trace_sub,← sub_mul]
  exact (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
    ((Matrix.traceNorm_mul_le_traceNorm_opNorm _ _).trans ((mul_le_mul_of_nonneg_left hZ
      (Matrix.traceNorm_nonneg _)).trans_eq (mul_one _))))

/-- Any fixed accuracy state cover of this legal class must charge all
control rows. Output-level capacity bounds can keep the readout local. -/
public theorem binary_cover_count {m : ℕ} {C : Type} [Fintype C]
    (centers : C → Matrix ((Fin m → Bool) × Bool) ((Fin m → Bool) × Bool) ℂ)
    (h : ∀ b : Fin m → Bool, ∃ c, (binaryPreparation b-centers c).traceNorm < 1/2) :
    2^m ≤ Fintype.card C := by
  classical
  choose id hid using h
  have inject : Function.Injective id := by
    intro b d hbd
    funext j
    have h1 := lt_of_le_of_lt (readout_distance j (binaryPreparation b) (centers (id b))) (hid b)
    have h2 := lt_of_le_of_lt (readout_distance j (binaryPreparation d) (centers (id d))) (hid d)
    rw [hbd,binary_control_readout] at h1
    rw [binary_control_readout] at h2
    obtain ⟨a₁,a₂⟩ := abs_lt.mp h1
    obtain ⟨b₁,b₂⟩ := abs_lt.mp h2
    cases hb : b j <;> cases hz : d j <;> simp_all <;> linarith
  simpa using Fintype.card_le_of_injective id inject

/-- At every positive width the same measurement model also admits a fixed
positive input signal, with one legal active write and any number of idle
controls. The selected row is reused before and after the active channel. -/
public theorem fixed_width_born_signal {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (x : E) (hx : ‖x‖=1) (p : ℝ) :
    let gs := paddedBank m p ((Real.pi/2) • x)
    bornBankScore gs false (0:E) - bornBankScore gs false x = p := by
  intro gs
  have idle (z : E) : resetScore false z (List.replicate m (⟨0,0,0⟩ : ResetGate E)) = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,resetScore,ih]
  simp [bornBankScore_eq,gs,paddedBank,resetScore,idle,real_inner_smul_left,
    hx]

end QuantumMachineLearning.NoncommutingReuploadEncoderGeneralization
