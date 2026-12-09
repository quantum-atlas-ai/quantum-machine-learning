import QuantumMachineLearning.QuantumParameterGeneration.PairPhysicalVertices

/-!
Literal finite candidates, exact H/D values, degenerate sets, and an in-domain
failure of the would-be half-cube-free extension. No producer is executed here.
-/

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open Set
open scoped Classical

private theorem half_bounds :
    -(1/2:ℝ) ≤ -(1/2:ℝ) ∧ -(1/2:ℝ) ≤ 1/2 ∧ (1/2:ℝ) ≤ 1/2 := by norm_num

private theorem half_nonempty :
    (pairPhysicalBox (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)).Nonempty := by
  refine ⟨(0,0,0),?_⟩
  norm_num [pairPhysicalBox,pairSpinAdmissible]

example : Fintype.card PairPhysicalVertexIndex = 56 := card_pairPhysicalVertexIndex

example (a b c : ℝ)
    (ha : -(1/2:ℝ) ≤ a ∧ a ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ b ∧ b ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ c ∧ c ≤ 1/2)
    (i j : Fin 4) (hi : pairPhysicalFaceValue a b c i = 0)
    (hj : pairPhysicalFaceValue a b c j = 0) :
    i=j := pairPhysicalFaceValue_zero_unique a b c ha hb hc i j hi hj

example :
    pairPhysicalVertex (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (.inr (2,false,false,0)) = (-(1/2),-(1/2),0) := by
  norm_num [pairPhysicalVertex,pairPhysicalEndpoint,pairPhysicalFaceC,Fin.ext_iff]

set_option maxHeartbeats 1000000 in
private theorem half_scores (k : PairPhysicalVertexIndex) :
    pairPhysicalVertexScore (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (fun x => |pairLinearError x.1 x.2.1 x.2.2 (1/2) (1/2) (1/2)|) k ≤ 5/4 ∧
    pairPhysicalVertexScore (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (fun x => pairSquaredError x.1 x.2.1 x.2.2 (1/2) (1/2) (1/2)) k ≤ 9/4 := by
  rcases k with k | k
  · rcases k with ⟨ea,eb,ec⟩
    cases ea <;> cases eb <;> cases ec <;>
      norm_num [pairPhysicalVertexScore,pairPhysicalVertex,pairPhysicalEndpoint,
        pairPhysicalBox,pairSpinAdmissible,pairLinearError,pairSquaredError]
  · rcases k with ⟨axis,ea,eb,face⟩
    fin_cases axis <;> cases ea <;> cases eb <;> fin_cases face <;>
      norm_num [pairPhysicalVertexScore,pairPhysicalVertex,pairPhysicalEndpoint,
        pairPhysicalFaceA,pairPhysicalFaceB,pairPhysicalFaceC,Fin.ext_iff,
        pairPhysicalBox,pairSpinAdmissible,pairLinearError,pairSquaredError]

private theorem half_vertex_H :
    pairPhysicalVertexH (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 5/4 := by
  apply le_antisymm
  · unfold pairPhysicalVertexH pairPhysicalVertexEnvelope
    exact Finset.sup'_le _ _ (fun k _ => (half_scores k).1)
  · have h := pairPhysicalVertex_le_envelope
      (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (fun x => |pairLinearError x.1 x.2.1 x.2.2 (1/2) (1/2) (1/2)|)
      (.inr (2,false,false,0)) (by
        norm_num [pairPhysicalVertex,pairPhysicalEndpoint,pairPhysicalFaceC,
          pairPhysicalBox,pairSpinAdmissible,Fin.ext_iff])
    norm_num [pairPhysicalVertexH,pairPhysicalVertex,pairPhysicalEndpoint,pairPhysicalFaceC,
      pairLinearError,Fin.ext_iff] at h ⊢
    exact h

private theorem half_vertex_D :
    pairPhysicalVertexD (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 9/4 := by
  apply le_antisymm
  · unfold pairPhysicalVertexD pairPhysicalVertexEnvelope
    exact Finset.sup'_le _ _ (fun k _ => (half_scores k).2)
  · have h := pairPhysicalVertex_le_envelope
      (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (fun x => pairSquaredError x.1 x.2.1 x.2.2 (1/2) (1/2) (1/2))
      (.inr (2,false,false,0)) (by
        norm_num [pairPhysicalVertex,pairPhysicalEndpoint,pairPhysicalFaceC,
          pairPhysicalBox,pairSpinAdmissible,Fin.ext_iff])
    norm_num [pairPhysicalVertexD,pairPhysicalVertex,pairPhysicalEndpoint,pairPhysicalFaceC,
      pairSquaredError,Fin.ext_iff] at h ⊢
    exact h

example :
    pairPhysicalVertexH (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 5/4 := half_vertex_H

example :
    pairPhysicalVertexD (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 9/4 := half_vertex_D

example :
    pairPhysicalH (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 5/4 := by
  rw [pairPhysicalH_eq_vertexH _ _ _ _ _ _ _ _ _ half_bounds half_bounds half_bounds half_nonempty]
  exact half_vertex_H

example :
    pairPhysicalD (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 9/4 := by
  rw [pairPhysicalD_eq_vertexD _ _ _ _ _ _ _ _ _ half_bounds half_bounds half_bounds half_nonempty]
  exact half_vertex_D

example :
    pairBoxH (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 3/2 ∧
    pairBoxD (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) = 3 := by
  norm_num [pairBoxH,pairBoxD,pairBoxLinearLo,pairBoxLinearHi]

example :
    pairPhysicalVertexH (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) <
      pairBoxH (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/2) ∧
    pairPhysicalVertexD (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (1/2) (1/2) (1/2) <
      pairBoxD (-(1/2)) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/2) := by
  rw [half_vertex_H,half_vertex_D]
  norm_num [pairBoxH,pairBoxD,pairBoxLinearLo,pairBoxLinearHi]

example :
    (pairPhysicalBox 0 0 0 0 0 0).Nonempty ↔
      ∃ k, pairPhysicalVertex 0 0 0 0 0 0 k ∈ pairPhysicalBox 0 0 0 0 0 0 := by
  exact pairPhysicalBox_nonempty_iff_vertex 0 0 0 0 0 0
    (by norm_num) (by norm_num) (by norm_num)

example :
    pairPhysicalH (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) =
      pairPhysicalVertexH (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) ∧
    pairPhysicalD (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) =
      pairPhysicalVertexD (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2) (1/2) (1/2) (1/4) := by
  have hP : (pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (1/2)).Nonempty := by
    refine ⟨(1/2,1/2,0),?_⟩
    norm_num [pairPhysicalBox,pairSpinAdmissible]
  exact ⟨pairPhysicalH_eq_vertexH _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) half_bounds hP,
    pairPhysicalD_eq_vertexD _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) half_bounds hP⟩

example :
    pairPhysicalVertex (1/2) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2)
      (.inr (1,false,false,3)) = (1/2,0,-(1/2)) ∧
      (1/2,0,-(1/2)) ∈ pairPhysicalBox (1/2) (1/2) (-(1/2)) (1/2) (-(1/2)) (1/2) := by
  norm_num [pairPhysicalVertex,pairPhysicalEndpoint,pairPhysicalFaceB,Fin.ext_iff,
    pairPhysicalBox,pairSpinAdmissible]

private theorem empty_point :
    ¬ (pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2))).Nonempty := by
  rintro ⟨⟨a,b,c⟩,ha,hb,hc,hp⟩
  rcases hp with ⟨h₀,h₁,h₂,h₃⟩
  linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

example :
    ¬ ∃ k, pairPhysicalVertex (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2)) k ∈
      pairPhysicalBox (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2)) := by
  rintro ⟨k,hk⟩
  exact empty_point ⟨_,hk⟩

example :
    pairPhysicalVertexH (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2)) 0 0 0 = 0 ∧
    pairPhysicalVertexD (1/2) (1/2) (1/2) (1/2) (-(1/2)) (-(1/2)) 0 0 0 = 0 := by
  exact ⟨pairPhysicalVertexEnvelope_of_empty _ _ _ _ _ _ empty_point _,
    pairPhysicalVertexEnvelope_of_empty _ _ _ _ _ _ empty_point _⟩

example {ι : Type*} [Fintype ι] (la ra lb rb lc rc u v w : ι → ℝ)
    (ha : ∀ i, -(1/2:ℝ) ≤ la i ∧ la i ≤ ra i ∧ ra i ≤ 1/2)
    (hb : ∀ i, -(1/2:ℝ) ≤ lb i ∧ lb i ≤ rb i ∧ rb i ≤ 1/2)
    (hc : ∀ i, -(1/2:ℝ) ≤ lc i ∧ lc i ≤ rc i ∧ rc i ≤ 1/2)
    (hP : ∀ i, (pairPhysicalBox (la i) (ra i) (lb i) (rb i) (lc i) (rc i)).Nonempty) :
    pairPhysicalExpansionBound la ra lb rb lc rc u v w =
      pairPhysicalVertexExpansionBound la ra lb rb lc rc u v w :=
  pairPhysicalExpansionBound_eq_vertexExpansion la ra lb rb lc rc u v w ha hb hc hP

example {ι : Type*} [Fintype ι] (la ra lb rb lc rc u v w : ι → ℝ)
    (ha : ∀ i, -(1/2:ℝ) ≤ la i ∧ la i ≤ ra i ∧ ra i ≤ 1/2)
    (hb : ∀ i, -(1/2:ℝ) ≤ lb i ∧ lb i ≤ rb i ∧ rb i ≤ 1/2)
    (hc : ∀ i, -(1/2:ℝ) ≤ lc i ∧ lc i ≤ rc i ∧ rc i ≤ 1/2)
    (hP : ∀ i, (pairPhysicalBox (la i) (ra i) (lb i) (rb i) (lc i) (rc i)).Nonempty) :
    pairPhysicalBoxCertificate la ra lb rb lc rc u v w
      (pairPhysicalVertexExpansionBound la ra lb rb lc rc u v w) :=
  pairPhysicalBoxCertificate_vertexExpansion la ra lb rb lc rc u v w ha hb hc hP

set_option maxHeartbeats 1000000 in
private theorem outside_scores (k : PairPhysicalVertexIndex) :
    pairPhysicalVertexScore 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4)
      (fun x => |pairLinearError x.1 x.2.1 x.2.2 (-1) 0 0|) k ≤ 7/4 := by
  rcases k with k | k
  · rcases k with ⟨ea,eb,ec⟩
    cases ea <;> cases eb <;> cases ec <;>
      norm_num [pairPhysicalVertexScore,pairPhysicalVertex,pairPhysicalEndpoint,
        pairPhysicalBox,pairSpinAdmissible,pairLinearError]
  · rcases k with ⟨axis,ea,eb,face⟩
    fin_cases axis <;> cases ea <;> cases eb <;> fin_cases face <;>
      norm_num [pairPhysicalVertexScore,pairPhysicalVertex,pairPhysicalEndpoint,
        pairPhysicalFaceA,pairPhysicalFaceB,pairPhysicalFaceC,Fin.ext_iff,
        pairPhysicalBox,pairSpinAdmissible,pairLinearError]

private theorem outside_point :
    ((1,1/4,1/4) : ℝ × ℝ × ℝ) ∈ pairPhysicalBox 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4) := by
  norm_num [pairPhysicalBox,pairSpinAdmissible]

example :
    ((1,1/4,1/4) : ℝ × ℝ × ℝ) ∈ pairPhysicalBox 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4) :=
  outside_point

/-- Dropping the source-half restriction makes the finite H bound unsound. -/
example :
    pairPhysicalVertexH 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4) (-1) 0 0 <
      pairPhysicalH 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4) (-1) 0 0 := by
  have hu : pairPhysicalVertexH 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4) (-1) 0 0 ≤ 7/4 := by
    unfold pairPhysicalVertexH pairPhysicalVertexEnvelope
    exact Finset.sup'_le _ _ (fun k _ => outside_scores k)
  have hl := (pairPhysical_local_bounds 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4)
    1 (1/4) (1/4) (-1) 0 0 outside_point).1
  norm_num [pairLinearError] at hl
  linarith

example (k : PairPhysicalVertexIndex) :
    pairPhysicalVertex 0 2 (-(1/2)) (1/2) (-(1/4)) (1/4) k ≠ (1,1/4,1/4) := by
  intro hk
  have hs := outside_scores k
  norm_num [pairPhysicalVertexScore,hk,pairPhysicalBox,pairSpinAdmissible,pairLinearError] at hs

#print axioms pairPhysicalBox_extreme_two_endpoints
#print axioms pairPhysicalBox_extreme_eq_vertex
#print axioms pairPhysicalVertexEnvelope_eq_sSup
#print axioms pairPhysicalH_eq_vertexH
#print axioms pairPhysicalD_eq_vertexD
#print axioms pairPhysicalBox_nonempty_iff_vertex
#print axioms pairPhysicalBoxCertificate_vertexExpansion
#print axioms half_vertex_H
#print axioms half_vertex_D

end Qatlib.QuantumParameterGeneration
