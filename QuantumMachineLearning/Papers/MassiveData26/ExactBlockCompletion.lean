module

public import QuantumMachineLearning.Papers.MassiveData26.ExactEncodedColumns
public import QuantumMachineLearning.Papers.MassiveData26.CloseIsometryPolar
public import Qatlib.Concepts.Execution.WorkspaceCP.ProjectedUnitaryEncoding
public import Qatlib.Concepts.NativeNumerics.LayeredMean.CountedHHLProgram

/-!
# Exact completion of a strictly subnormalized block

Lemma D.24 of arXiv:2604.07639v2 takes an approximate block close to a matrix
of norm at most one half. Reconstruct its input columns and transport the
old isometry to the new one on the same environment. The inverse and Boolean
controlled variants retain the same norm estimate.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QuantumMachineLearning.Papers.MassiveData26

open Matrix
open Qatlib.Concepts.Execution.WorkspaceCP
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle)
open Qatlib.Concepts.NativeNumerics.LayeredMean (norm_controlOracle_sub)
open scoped Matrix.Norms.L2Operator

noncomputable section
@[expose] public section

private theorem transport_unitary_within_ten {H I : Type}
    [Fintype H] [DecidableEq H] [Nonempty H] [Fintype I] [DecidableEq I]
    {V W : Matrix H I ℂ} {η : ℝ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1)
    (hstep : ‖W - V‖ ≤ 5 / 2 * η) :
    ∃ Q : Matrix H H ℂ, Q ∈ Matrix.unitaryGroup H ℂ ∧ Q * V = W ∧ ‖Q - 1‖ ≤ 10 * η := by
  obtain ⟨Q, hQ₀, _, hQV, hnorm⟩ := closeIsometry_transport hV hW hstep
  exact ⟨Q, Matrix.mem_unitaryGroup_iff'.mpr hQ₀, hQV, by linarith⟩

/-- D.24 in the projected encoding model. The nearby exact encoding uses the same
environment and input and output frames. -/
theorem exists_strictBlock_exact_completion {H I : Type}
    [Fintype H] [DecidableEq H] [Nonempty H] [Fintype I] [DecidableEq I]
    (U : Matrix H H ℂ) (L R : Matrix H I ℂ) (A : Matrix I I ℂ) {η : ℝ}
    (hU : U ∈ Matrix.unitaryGroup H ℂ) (hL : IsIsometry L) (hR : IsIsometry R)
    (hA : ‖A‖ ≤ 1 / 2) (hη : η ≤ 1 / 4) (herror : ‖compress L U R - A‖ ≤ η) :
    ∃ U' : Matrix H H ℂ,
      ProjectedUnitaryEncoding A U' L R ∧
        ‖U' - U‖ ≤ 10 * η ∧
        ‖U'ᴴ - Uᴴ‖ ≤ 10 * η ∧
        ‖controlOracle U' - controlOracle U‖ ≤ 10 * η ∧
        ‖controlOracle U'ᴴ - controlOracle Uᴴ‖ ≤ 10 * η := by
  let V := U * R
  have hU₀ : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hV : Vᴴ * V = 1 := by
    dsimp only [V]
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Rᴴ, hU₀,
      Matrix.mul_one, show Rᴴ * R = 1 from hR]
  have hBdef : Lᴴ * V = compress L U R := by simp only [V, compress, Matrix.mul_assoc]
  have hB : ‖Lᴴ * V‖ ≤ 3 / 4 := by
    rw [hBdef]
    have hd := norm_sub_le_norm_sub_add_norm_sub (compress L U R) A 0
    simp only [sub_zero] at hd
    linarith
  have hstep : ‖A - Lᴴ * V‖ ≤ η := by rw [norm_sub_rev, hBdef]; exact herror
  obtain ⟨W, hW, hLW, hWV⟩ :=
    exactEncodedColumns_reconstruct L V A hL hV (hA.trans (by norm_num)) hB
  have hcloseCols : ‖W - V‖ ≤ 5 / 2 * η := by linarith
  obtain ⟨Q, hQ, hQV, hQnorm⟩ := transport_unitary_within_ten hV hW hcloseCols
  have hdist : ‖Q * U - U‖ ≤ 10 * η := by
    rw [show Q * U - U = (Q - 1) * U by rw [Matrix.sub_mul, Matrix.one_mul]]
    have hn := norm_mul_le (Q - 1) U
    rw [CStarRing.norm_of_mem_unitary hU, mul_one] at hn
    exact hn.trans hQnorm
  have hdistAdjoint : ‖(Q * U)ᴴ - Uᴴ‖ ≤ 10 * η := by
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    exact hdist
  refine ⟨Q * U, ⟨(Matrix.unitaryGroup H ℂ).mul_mem hQ hU, hL, hR, ?_⟩,
    hdist, hdistAdjoint, (norm_controlOracle_sub _ _).trans hdist,
    (norm_controlOracle_sub _ _).trans hdistAdjoint⟩
  calc
    compress L (Q * U) R = Lᴴ * (Q * V) := by simp only [compress, V, Matrix.mul_assoc]
    _ = A := by rw [hQV, hLW]

end
end
end QuantumMachineLearning.Papers.MassiveData26
