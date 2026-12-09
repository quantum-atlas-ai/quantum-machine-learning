module

public import QuantumMachineLearning.QuantumParameterGeneration.PairPhysicalFeasibility
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Jensen

/-!
# Finite physical vertices for source half boxes

The source half-cube excludes intersections of distinct physical mass faces.
This file covers every extreme point by 8 corners and 48 edge-plane candidates,
then derives finite H/D maxima from the actual compact convex physical box.
No convex-hull completeness or desired envelope bound is assumed.
-/

@[expose] public section

set_option autoImplicit false
namespace Qatlib.QuantumParameterGeneration
open Set
open scoped Classical

theorem pairPhysicalBox_isClosed (la ra lb rb lc rc : ℝ) :
    IsClosed (pairPhysicalBox la ra lb rb lc rc) := by
  unfold pairPhysicalBox pairSpinAdmissible
  exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter
    (((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
      (isClosed_le (continuous_fst.comp continuous_snd) continuous_const)).inter
      (((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
        (isClosed_le (continuous_snd.comp continuous_snd) continuous_const)).inter
        ((isClosed_le continuous_const (show Continuous (fun x : ℝ × ℝ × ℝ => 1+x.1+x.2.1+x.2.2) from by fun_prop)).inter
          ((isClosed_le continuous_const (show Continuous (fun x : ℝ × ℝ × ℝ => 1+x.1-x.2.1-x.2.2) from by fun_prop)).inter
            ((isClosed_le continuous_const (show Continuous (fun x : ℝ × ℝ × ℝ => 1-x.1+x.2.1-x.2.2) from by fun_prop)).inter
              (isClosed_le continuous_const (show Continuous (fun x : ℝ × ℝ × ℝ => 1-x.1-x.2.1+x.2.2) from by fun_prop)))))))

theorem pairPhysicalBox_isCompact (la ra lb rb lc rc : ℝ) :
    IsCompact (pairPhysicalBox la ra lb rb lc rc) := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
    (pairPhysicalBox_isClosed la ra lb rb lc rc)
  intro x hx
  exact ⟨hx.1, hx.2.1, hx.2.2.1⟩

theorem pairPhysicalBox_convex (la ra lb rb lc rc : ℝ) :
    Convex ℝ (pairPhysicalBox la ra lb rb lc rc) := by
  intro x hx y hy p q hp hq hpq
  have ha := (convex_Icc la ra) hx.1 hy.1 hp hq hpq
  have hb := (convex_Icc lb rb) hx.2.1 hy.2.1 hp hq hpq
  have hc := (convex_Icc lc rc) hx.2.2.1 hy.2.2.1 hp hq hpq
  rcases hx.2.2.2 with ⟨h₀, h₁, h₂, h₃⟩
  rcases hy.2.2.2 with ⟨k₀, k₁, k₂, k₃⟩
  refine ⟨ha, hb, hc, ?_⟩
  change 0 ≤ 1 + (p*x.1+q*y.1) + (p*x.2.1+q*y.2.1) + (p*x.2.2+q*y.2.2) ∧
    0 ≤ 1 + (p*x.1+q*y.1) - (p*x.2.1+q*y.2.1) - (p*x.2.2+q*y.2.2) ∧
    0 ≤ 1 - (p*x.1+q*y.1) + (p*x.2.1+q*y.2.1) - (p*x.2.2+q*y.2.2) ∧
    0 ≤ 1 - (p*x.1+q*y.1) - (p*x.2.1+q*y.2.1) + (p*x.2.2+q*y.2.2)
  exact ⟨by nlinarith [mul_nonneg hp h₀, mul_nonneg hq k₀],
    by nlinarith [mul_nonneg hp h₁, mul_nonneg hq k₁],
    by nlinarith [mul_nonneg hp h₂, mul_nonneg hq k₂],
    by nlinarith [mul_nonneg hp h₃, mul_nonneg hq k₃]⟩

private theorem physicalVertexSmallShift (a b c d e f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : 0 < e) (hf : 0 < f) :
    ∃ ε : ℝ, 0 < ε ∧ ε < a ∧ ε < b ∧ ε < c ∧ ε < d ∧
      2*ε < e ∧ 2*ε < f := by
  have hmin : 0 < min a (min b (min c (min d (min (e/2) (f/2))))) := by positivity
  obtain ⟨ε, hε, hm⟩ := exists_between hmin
  simp only [lt_min_iff] at hm
  exact ⟨ε, hε, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
    by linarith [hm.2.2.2.2.1], by linarith [hm.2.2.2.2.2]⟩

theorem pairPhysicalBox_not_extreme_of_free_ab (la ra lb rb lc rc a b c : ℝ)
    (hx : (a,b,c) ∈ pairPhysicalBox la ra lb rb lc rc)
    (ha : la < a ∧ a < ra) (hb : lb < b ∧ b < rb)
    (hhalf_a : -(1/2:ℝ) ≤ a ∧ a ≤ 1/2)
    (hhalf_b : -(1/2:ℝ) ≤ b ∧ b ≤ 1/2) :
    (a,b,c) ∉ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
  intro hext
  rcases hx.2.2.2 with ⟨h₀,h₁,h₂,h₃⟩
  by_cases hplus : 0 < 1+a+b+c ∧ 0 < 1-a-b+c
  · obtain ⟨ε,hε,ea,ar,eb,br,e₀,e₃⟩ :=
      physicalVertexSmallShift (a-la) (ra-a) (b-lb) (rb-b) (1+a+b+c) (1-a-b+c)
        (by linarith) (by linarith) (by linarith) (by linarith) hplus.1 hplus.2
    have hp : (a+ε,b+ε,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        hx.2.2.1, by unfold pairSpinAdmissible; exact
          ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hm : (a-ε,b-ε,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        hx.2.2.1, by unfold pairSpinAdmissible; exact
          ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hmid : (a,b,c) ∈ openSegment ℝ (a+ε,b+ε,c) (a-ε,b-ε,c) := by
      simpa using mem_openSegment_add_sub (𝕜:=ℝ) (a,b,c) (ε,ε,0)
    have heq := congrArg Prod.fst (hext.2 hp hm hmid)
    dsimp at heq
    linarith
  · have hminus : 0 < 1+a-b-c ∧ 0 < 1-a+b-c := by
      by_cases hp₀ : 0 < 1+a+b+c
      · have hz₃ : 1-a-b+c ≤ 0 := le_of_not_gt (fun hh => hplus ⟨hp₀,hh⟩)
        constructor <;> linarith [hhalf_a.2,hhalf_b.2]
      · have hz₀ : 1+a+b+c ≤ 0 := le_of_not_gt hp₀
        constructor <;> linarith [hhalf_a.1,hhalf_b.1]
    obtain ⟨ε,hε,ea,ar,eb,br,e₁,e₂⟩ :=
      physicalVertexSmallShift (a-la) (ra-a) (b-lb) (rb-b) (1+a-b-c) (1-a+b-c)
        (by linarith) (by linarith) (by linarith) (by linarith) hminus.1 hminus.2
    have hp : (a+ε,b-ε,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        hx.2.2.1, by unfold pairSpinAdmissible; exact
          ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hm : (a-ε,b+ε,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        hx.2.2.1, by unfold pairSpinAdmissible; exact
          ⟨by linarith, by linarith, by linarith, by linarith⟩⟩
    have hmid : (a,b,c) ∈ openSegment ℝ (a+ε,b-ε,c) (a-ε,b+ε,c) := by
      simpa [sub_eq_add_neg] using mem_openSegment_add_sub (𝕜:=ℝ) (a,b,c) (ε,-ε,0)
    have heq := congrArg Prod.fst (hext.2 hp hm hmid)
    dsimp at heq
    linarith

private def physicalVertexSwapBC : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun x := (x.1,x.2.2,x.2.1)
  invFun x := (x.1,x.2.2,x.2.1)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def physicalVertexSwapAC : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ × ℝ) where
  toFun x := (x.2.2,x.2.1,x.1)
  invFun x := (x.2.2,x.2.1,x.1)
  left_inv := by rintro ⟨a,b,c⟩; rfl
  right_inv := by rintro ⟨a,b,c⟩; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private theorem physicalVertexAdmissibleSwapBC (a b c : ℝ)
    (h : pairSpinAdmissible a b c) : pairSpinAdmissible a c b := by
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem physicalVertexAdmissibleSwapAC (a b c : ℝ)
    (h : pairSpinAdmissible a b c) : pairSpinAdmissible c b a := by
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem physicalVertexBoxImageSwapBC (la ra lb rb lc rc : ℝ) :
    physicalVertexSwapBC '' pairPhysicalBox la ra lb rb lc rc =
      pairPhysicalBox la ra lc rc lb rb := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.1,hy.2.2.1,hy.2.1,
      physicalVertexAdmissibleSwapBC _ _ _ hy.2.2.2⟩
  · intro hx
    refine ⟨physicalVertexSwapBC x, ?_, ?_⟩
    · exact ⟨hx.1,hx.2.2.1,hx.2.1,
        physicalVertexAdmissibleSwapBC _ _ _ hx.2.2.2⟩
    · rcases x with ⟨a,b,c⟩
      rfl

private theorem physicalVertexBoxImageSwapAC (la ra lb rb lc rc : ℝ) :
    physicalVertexSwapAC '' pairPhysicalBox la ra lb rb lc rc =
      pairPhysicalBox lc rc lb rb la ra := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hy.2.2.1,hy.2.1,hy.1,
      physicalVertexAdmissibleSwapAC _ _ _ hy.2.2.2⟩
  · intro hx
    refine ⟨physicalVertexSwapAC x, ?_, ?_⟩
    · exact ⟨hx.2.2.1,hx.2.1,hx.1,
        physicalVertexAdmissibleSwapAC _ _ _ hx.2.2.2⟩
    · rcases x with ⟨a,b,c⟩
      rfl

theorem pairPhysicalBox_not_extreme_of_free_ac (la ra lb rb lc rc a b c : ℝ)
    (hx : (a,b,c) ∈ pairPhysicalBox la ra lb rb lc rc)
    (ha : la < a ∧ a < ra) (hc : lc < c ∧ c < rc)
    (hhalf_a : -(1/2:ℝ) ≤ a ∧ a ≤ 1/2)
    (hhalf_c : -(1/2:ℝ) ≤ c ∧ c ≤ 1/2) :
    (a,b,c) ∉ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
  intro hext
  have himage : physicalVertexSwapBC (a,b,c) ∈
      (physicalVertexSwapBC '' pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
    rw [← image_extremePoints]
    exact ⟨_,hext,rfl⟩
  rw [physicalVertexBoxImageSwapBC] at himage
  exact pairPhysicalBox_not_extreme_of_free_ab la ra lc rc lb rb a c b
    ⟨hx.1,hx.2.2.1,hx.2.1,physicalVertexAdmissibleSwapBC _ _ _ hx.2.2.2⟩
    ha hc hhalf_a hhalf_c himage

theorem pairPhysicalBox_not_extreme_of_free_bc (la ra lb rb lc rc a b c : ℝ)
    (hx : (a,b,c) ∈ pairPhysicalBox la ra lb rb lc rc)
    (hb : lb < b ∧ b < rb) (hc : lc < c ∧ c < rc)
    (hhalf_b : -(1/2:ℝ) ≤ b ∧ b ≤ 1/2)
    (hhalf_c : -(1/2:ℝ) ≤ c ∧ c ≤ 1/2) :
    (a,b,c) ∉ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
  intro hext
  have himage : physicalVertexSwapAC (a,b,c) ∈
      (physicalVertexSwapAC '' pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
    rw [← image_extremePoints]
    exact ⟨_,hext,rfl⟩
  rw [physicalVertexBoxImageSwapAC] at himage
  exact pairPhysicalBox_not_extreme_of_free_ab lc rc lb rb la ra c b a
    ⟨hx.2.2.1,hx.2.1,hx.1,physicalVertexAdmissibleSwapAC _ _ _ hx.2.2.2⟩
    hc hb hhalf_c hhalf_b himage

private theorem physicalVertex_not_extreme_a (la ra lb rb lc rc a b c : ℝ)
    (hx : (a,b,c) ∈ pairPhysicalBox la ra lb rb lc rc)
    (ha : la < a ∧ a < ra)
    (hs : 0 < 1+a+b+c ∧ 0 < 1+a-b-c ∧ 0 < 1-a+b-c ∧ 0 < 1-a-b+c) :
    (a,b,c) ∉ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
  intro hext
  obtain ⟨ε,hε,ea,ar,e₀,e₁,e₂,e₃⟩ :=
    physicalVertexSmallShift (a-la) (ra-a) (1+a+b+c) (1+a-b-c) (1-a+b-c) (1-a-b+c)
      (by linarith) (by linarith) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hp : (a+ε,b,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
    exact ⟨⟨by linarith, by linarith⟩,hx.2.1,hx.2.2.1,
      by unfold pairSpinAdmissible; exact ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  have hm : (a-ε,b,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
    exact ⟨⟨by linarith, by linarith⟩,hx.2.1,hx.2.2.1,
      by unfold pairSpinAdmissible; exact ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  have hmid : (a,b,c) ∈ openSegment ℝ (a+ε,b,c) (a-ε,b,c) := by
    simpa using mem_openSegment_add_sub (𝕜:=ℝ) (a,b,c) (ε,0,0)
  have heq := congrArg Prod.fst (hext.2 hp hm hmid)
  dsimp at heq
  linarith

private theorem physicalVertex_not_extreme_b (la ra lb rb lc rc a b c : ℝ)
    (hx : (a,b,c) ∈ pairPhysicalBox la ra lb rb lc rc)
    (hb : lb < b ∧ b < rb)
    (hs : 0 < 1+a+b+c ∧ 0 < 1+a-b-c ∧ 0 < 1-a+b-c ∧ 0 < 1-a-b+c) :
    (a,b,c) ∉ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
  intro hext
  obtain ⟨ε,hε,eb,br,e₀,e₁,e₂,e₃⟩ :=
    physicalVertexSmallShift (b-lb) (rb-b) (1+a+b+c) (1+a-b-c) (1-a+b-c) (1-a-b+c)
      (by linarith) (by linarith) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hp : (a,b+ε,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
    exact ⟨hx.1,⟨by linarith, by linarith⟩,hx.2.2.1,
      by unfold pairSpinAdmissible; exact ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  have hm : (a,b-ε,c) ∈ pairPhysicalBox la ra lb rb lc rc := by
    exact ⟨hx.1,⟨by linarith, by linarith⟩,hx.2.2.1,
      by unfold pairSpinAdmissible; exact ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  have hmid : (a,b,c) ∈ openSegment ℝ (a,b+ε,c) (a,b-ε,c) := by
    simpa using mem_openSegment_add_sub (𝕜:=ℝ) (a,b,c) (0,ε,0)
  have heq := congrArg (fun x : ℝ × ℝ × ℝ => x.2.1) (hext.2 hp hm hmid)
  dsimp at heq
  linarith

private theorem physicalVertex_not_extreme_c (la ra lb rb lc rc a b c : ℝ)
    (hx : (a,b,c) ∈ pairPhysicalBox la ra lb rb lc rc)
    (hc : lc < c ∧ c < rc)
    (hs : 0 < 1+a+b+c ∧ 0 < 1+a-b-c ∧ 0 < 1-a+b-c ∧ 0 < 1-a-b+c) :
    (a,b,c) ∉ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ := by
  intro hext
  obtain ⟨ε,hε,ec,cr,e₀,e₁,e₂,e₃⟩ :=
    physicalVertexSmallShift (c-lc) (rc-c) (1+a+b+c) (1+a-b-c) (1-a+b-c) (1-a-b+c)
      (by linarith) (by linarith) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hp : (a,b,c+ε) ∈ pairPhysicalBox la ra lb rb lc rc := by
    exact ⟨hx.1,hx.2.1,⟨by linarith, by linarith⟩,
      by unfold pairSpinAdmissible; exact ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  have hm : (a,b,c-ε) ∈ pairPhysicalBox la ra lb rb lc rc := by
    exact ⟨hx.1,hx.2.1,⟨by linarith, by linarith⟩,
      by unfold pairSpinAdmissible; exact ⟨by linarith,by linarith,by linarith,by linarith⟩⟩
  have hmid : (a,b,c) ∈ openSegment ℝ (a,b,c+ε) (a,b,c-ε) := by
    simpa using mem_openSegment_add_sub (𝕜:=ℝ) (a,b,c) (0,0,ε)
  have heq := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hext.2 hp hm hmid)
  dsimp at heq
  linarith


/-- Four unnormalized physical masses, in the production cell order. -/
def pairPhysicalFaceValue (a b c : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then 1+a+b+c else if k = 1 then 1+a-b-c
  else if k = 2 then 1-a+b-c else 1-a-b+c

/-- Two physical faces cannot be active anywhere in the source half-cube. -/
theorem pairPhysicalFaceValue_zero_unique (a b c : ℝ)
    (ha : -(1/2:ℝ) ≤ a ∧ a ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ b ∧ b ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ c ∧ c ≤ 1/2)
    (i j : Fin 4) (hi : pairPhysicalFaceValue a b c i = 0)
    (hj : pairPhysicalFaceValue a b c j = 0) : i = j := by
  fin_cases i <;> fin_cases j <;> norm_num [pairPhysicalFaceValue, Fin.ext_iff] at *
  all_goals linarith [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

/-- At least two coordinate axes are fixed at box endpoints at every extreme point. -/
theorem pairPhysicalBox_extreme_two_endpoints (la ra lb rb lc rc a b c : ℝ)
    (ha : -(1/2:ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1/2)
    (hx : (a,b,c) ∈ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ) :
    ((a=la ∨ a=ra) ∧ (b=lb ∨ b=rb)) ∨
      ((a=la ∨ a=ra) ∧ (c=lc ∨ c=rc)) ∨
        ((b=lb ∨ b=rb) ∧ (c=lc ∨ c=rc)) := by
  have hpa : -(1/2:ℝ) ≤ a ∧ a ≤ 1/2 :=
    ⟨ha.1.trans hx.1.1.1,hx.1.1.2.trans ha.2.2⟩
  have hpb : -(1/2:ℝ) ≤ b ∧ b ≤ 1/2 :=
    ⟨hb.1.trans hx.1.2.1.1,hx.1.2.1.2.trans hb.2.2⟩
  have hpc : -(1/2:ℝ) ≤ c ∧ c ≤ 1/2 :=
    ⟨hc.1.trans hx.1.2.2.1.1,hx.1.2.2.1.2.trans hc.2.2⟩
  have hab : (a=la ∨ a=ra) ∨ (b=lb ∨ b=rb) := by
    by_contra h
    rcases not_or.mp h with ⟨hna,hnb⟩
    apply pairPhysicalBox_not_extreme_of_free_ab la ra lb rb lc rc a b c hx.1
      ⟨lt_of_le_of_ne hx.1.1.1 (fun h => hna (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.1.2 (fun h => hna (Or.inr h))⟩
      ⟨lt_of_le_of_ne hx.1.2.1.1 (fun h => hnb (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.2.1.2 (fun h => hnb (Or.inr h))⟩ hpa hpb hx
  have hac : (a=la ∨ a=ra) ∨ (c=lc ∨ c=rc) := by
    by_contra h
    rcases not_or.mp h with ⟨hna,hnc⟩
    apply pairPhysicalBox_not_extreme_of_free_ac la ra lb rb lc rc a b c hx.1
      ⟨lt_of_le_of_ne hx.1.1.1 (fun h => hna (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.1.2 (fun h => hna (Or.inr h))⟩
      ⟨lt_of_le_of_ne hx.1.2.2.1.1 (fun h => hnc (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.2.2.1.2 (fun h => hnc (Or.inr h))⟩ hpa hpc hx
  have hbc : (b=lb ∨ b=rb) ∨ (c=lc ∨ c=rc) := by
    by_contra h
    rcases not_or.mp h with ⟨hnb,hnc⟩
    apply pairPhysicalBox_not_extreme_of_free_bc la ra lb rb lc rc a b c hx.1
      ⟨lt_of_le_of_ne hx.1.2.1.1 (fun h => hnb (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.2.1.2 (fun h => hnb (Or.inr h))⟩
      ⟨lt_of_le_of_ne hx.1.2.2.1.1 (fun h => hnc (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.2.2.1.2 (fun h => hnc (Or.inr h))⟩ hpb hpc hx
  rcases hab with ha | hb
  · rcases hbc with hb | hc
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr (Or.inl ⟨ha,hc⟩)
  · rcases hac with ha | hc
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr (Or.inr ⟨hb,hc⟩)

private theorem physicalVertex_strict_of_no_face (a b c : ℝ)
    (hp : pairSpinAdmissible a b c)
    (hn : ¬ (1+a+b+c=0 ∨ 1+a-b-c=0 ∨ 1-a+b-c=0 ∨ 1-a-b+c=0)) :
    0 < 1+a+b+c ∧ 0 < 1+a-b-c ∧ 0 < 1-a+b-c ∧ 0 < 1-a-b+c := by
  push Not at hn
  exact ⟨lt_of_le_of_ne hp.1 (Ne.symm hn.1),
    lt_of_le_of_ne hp.2.1 (Ne.symm hn.2.1),
    lt_of_le_of_ne hp.2.2.1 (Ne.symm hn.2.2.1),
    lt_of_le_of_ne hp.2.2.2 (Ne.symm hn.2.2.2)⟩

/-- A non-corner extreme point has an active physical mass inequality. -/
theorem pairPhysicalBox_extreme_corner_or_face (la ra lb rb lc rc a b c : ℝ)
    (hx : (a,b,c) ∈ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ) :
    ((a=la ∨ a=ra) ∧ (b=lb ∨ b=rb) ∧ (c=lc ∨ c=rc)) ∨
      (1+a+b+c=0 ∨ 1+a-b-c=0 ∨ 1-a+b-c=0 ∨ 1-a-b+c=0) := by
  by_cases hf : 1+a+b+c=0 ∨ 1+a-b-c=0 ∨ 1-a+b-c=0 ∨ 1-a-b+c=0
  · exact Or.inr hf
  have hs := physicalVertex_strict_of_no_face a b c hx.1.2.2.2 hf
  left
  refine ⟨?_,?_,?_⟩
  · by_contra hna
    exact physicalVertex_not_extreme_a la ra lb rb lc rc a b c hx.1
      ⟨lt_of_le_of_ne hx.1.1.1 (fun h => hna (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.1.2 (fun h => hna (Or.inr h))⟩ hs hx
  · by_contra hnb
    exact physicalVertex_not_extreme_b la ra lb rb lc rc a b c hx.1
      ⟨lt_of_le_of_ne hx.1.2.1.1 (fun h => hnb (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.2.1.2 (fun h => hnb (Or.inr h))⟩ hs hx
  · by_contra hnc
    exact physicalVertex_not_extreme_c la ra lb rb lc rc a b c hx.1
      ⟨lt_of_le_of_ne hx.1.2.2.1.1 (fun h => hnc (Or.inl h.symm)),
        lt_of_le_of_ne hx.1.2.2.1.2 (fun h => hnc (Or.inr h))⟩ hs hx

/-- Eight corners and forty-eight box-edge/physical-face intersections. -/
abbrev PairPhysicalVertexIndex := (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool × Fin 4)

theorem card_pairPhysicalVertexIndex : Fintype.card PairPhysicalVertexIndex = 56 := by decide

def pairPhysicalEndpoint (l r : ℝ) (upper : Bool) : ℝ := if upper then r else l

def pairPhysicalFaceA (b c : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then -1-b-c else if k = 1 then -1+b+c
  else if k = 2 then 1+b-c else 1-b+c

def pairPhysicalFaceB (a c : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then -1-a-c else if k = 1 then 1+a-c
  else if k = 2 then -1+a+c else 1-a+c

def pairPhysicalFaceC (a b : ℝ) (k : Fin 4) : ℝ :=
  if k = 0 then -1-a-b else if k = 1 then 1+a-b
  else if k = 2 then 1-a+b else -1+a+b

/-- Explicit affine coordinates; feasibility is checked separately. -/
def pairPhysicalVertex (la ra lb rb lc rc : ℝ) :
    PairPhysicalVertexIndex → ℝ × ℝ × ℝ
  | .inl (ea,eb,ec) =>
      (pairPhysicalEndpoint la ra ea,pairPhysicalEndpoint lb rb eb,
        pairPhysicalEndpoint lc rc ec)
  | .inr (axis,ep,eq,face) =>
      if axis = 0 then
        let b := pairPhysicalEndpoint lb rb ep
        let c := pairPhysicalEndpoint lc rc eq
        (pairPhysicalFaceA b c face,b,c)
      else if axis = 1 then
        let a := pairPhysicalEndpoint la ra ep
        let c := pairPhysicalEndpoint lc rc eq
        (a,pairPhysicalFaceB a c face,c)
      else
        let a := pairPhysicalEndpoint la ra ep
        let b := pairPhysicalEndpoint lb rb eq
        (a,b,pairPhysicalFaceC a b face)

private theorem physicalVertex_endpoint_choice (l r x : ℝ) (h : x=l ∨ x=r) :
    ∃ e : Bool, pairPhysicalEndpoint l r e = x := by
  rcases h with h | h
  · exact ⟨false,h.symm⟩
  · exact ⟨true,h.symm⟩

/-- Every true extreme point is one of the explicit 56 candidates. -/
theorem pairPhysicalBox_extreme_eq_vertex (la ra lb rb lc rc : ℝ)
    (ha : -(1/2:ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1/2)
    (x : ℝ × ℝ × ℝ)
    (hx : x ∈ (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ) :
    ∃ k : PairPhysicalVertexIndex, pairPhysicalVertex la ra lb rb lc rc k = x := by
  rcases x with ⟨a,b,c⟩
  rcases pairPhysicalBox_extreme_corner_or_face la ra lb rb lc rc a b c hx with hcorner | hface
  · obtain ⟨ea,hea⟩ := physicalVertex_endpoint_choice la ra a hcorner.1
    obtain ⟨eb,heb⟩ := physicalVertex_endpoint_choice lb rb b hcorner.2.1
    obtain ⟨ec,hec⟩ := physicalVertex_endpoint_choice lc rc c hcorner.2.2
    exact ⟨.inl (ea,eb,ec),by simp [pairPhysicalVertex,hea,heb,hec]⟩
  · rcases pairPhysicalBox_extreme_two_endpoints la ra lb rb lc rc a b c ha hb hc hx with
      hab | hac | hbc
    · obtain ⟨ea,hea⟩ := physicalVertex_endpoint_choice la ra a hab.1
      obtain ⟨eb,heb⟩ := physicalVertex_endpoint_choice lb rb b hab.2
      rcases hface with h | h | h | h
      · refine ⟨.inr (2,ea,eb,0),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceC,hea,heb]
        linarith
      · refine ⟨.inr (2,ea,eb,1),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceC,hea,heb]
        linarith
      · refine ⟨.inr (2,ea,eb,2),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceC,hea,heb]
        linarith
      · refine ⟨.inr (2,ea,eb,3),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceC,hea,heb]
        linarith
    · obtain ⟨ea,hea⟩ := physicalVertex_endpoint_choice la ra a hac.1
      obtain ⟨ec,hec⟩ := physicalVertex_endpoint_choice lc rc c hac.2
      rcases hface with h | h | h | h
      · refine ⟨.inr (1,ea,ec,0),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceB,hea,hec]
        linarith
      · refine ⟨.inr (1,ea,ec,1),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceB,hea,hec]
        linarith
      · refine ⟨.inr (1,ea,ec,2),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceB,hea,hec]
        linarith
      · refine ⟨.inr (1,ea,ec,3),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceB,hea,hec]
        linarith
    · obtain ⟨eb,heb⟩ := physicalVertex_endpoint_choice lb rb b hbc.1
      obtain ⟨ec,hec⟩ := physicalVertex_endpoint_choice lc rc c hbc.2
      rcases hface with h | h | h | h
      · refine ⟨.inr (0,eb,ec,0),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceA,heb,hec]
        linarith
      · refine ⟨.inr (0,eb,ec,1),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceA,heb,hec]
        linarith
      · refine ⟨.inr (0,eb,ec,2),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceA,heb,hec]
        linarith
      · refine ⟨.inr (0,eb,ec,3),?_⟩
        simp [pairPhysicalVertex,pairPhysicalFaceA,heb,hec]
        linarith


/-- Invalid candidates contribute zero; both certificate objectives are nonnegative. -/
noncomputable def pairPhysicalVertexScore (la ra lb rb lc rc : ℝ)
    (f : (ℝ × ℝ × ℝ) → ℝ) (k : PairPhysicalVertexIndex) : ℝ :=
  if pairPhysicalVertex la ra lb rb lc rc k ∈ pairPhysicalBox la ra lb rb lc rc
  then f (pairPhysicalVertex la ra lb rb lc rc k) else 0

noncomputable def pairPhysicalVertexEnvelope (la ra lb rb lc rc : ℝ)
    (f : (ℝ × ℝ × ℝ) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (pairPhysicalVertexScore la ra lb rb lc rc f)

theorem pairPhysicalVertex_le_envelope (la ra lb rb lc rc : ℝ)
    (f : (ℝ × ℝ × ℝ) → ℝ) (k : PairPhysicalVertexIndex)
    (hk : pairPhysicalVertex la ra lb rb lc rc k ∈ pairPhysicalBox la ra lb rb lc rc) :
    f (pairPhysicalVertex la ra lb rb lc rc k) ≤
      pairPhysicalVertexEnvelope la ra lb rb lc rc f := by
  have hscore : pairPhysicalVertexScore la ra lb rb lc rc f k =
      f (pairPhysicalVertex la ra lb rb lc rc k) := by
    unfold pairPhysicalVertexScore
    rw [if_pos hk]
  rw [pairPhysicalVertexEnvelope, ← hscore]
  exact Finset.le_sup' (pairPhysicalVertexScore la ra lb rb lc rc f)
    (Finset.mem_univ k)

/-- Convexity and continuity lift the proved extreme-point cover to the full physical box. -/
theorem pairPhysicalVertexEnvelope_eq_sSup (la ra lb rb lc rc : ℝ)
    (ha : -(1/2:ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1/2)
    (hP : (pairPhysicalBox la ra lb rb lc rc).Nonempty)
    (f : (ℝ × ℝ × ℝ) → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) (hnn : ∀ x, 0 ≤ f x) :
    pairPhysicalVertexEnvelope la ra lb rb lc rc f =
      sSup (f '' pairPhysicalBox la ra lb rb lc rc) := by
  have hclosed : IsClosed {x | f x ≤ pairPhysicalVertexEnvelope la ra lb rb lc rc f} :=
    isClosed_le hcont continuous_const
  have hconvex : Convex ℝ {x | f x ≤ pairPhysicalVertexEnvelope la ra lb rb lc rc f} := by
    simpa using hf.convex_le (pairPhysicalVertexEnvelope la ra lb rb lc rc f)
  have hext : (pairPhysicalBox la ra lb rb lc rc).extremePoints ℝ ⊆
      {x | f x ≤ pairPhysicalVertexEnvelope la ra lb rb lc rc f} := by
    intro x hx
    obtain ⟨k,hk⟩ := pairPhysicalBox_extreme_eq_vertex la ra lb rb lc rc ha hb hc x hx
    rw [← hk]
    exact pairPhysicalVertex_le_envelope la ra lb rb lc rc f k (hk ▸ hx.1)
  have hcover : pairPhysicalBox la ra lb rb lc rc ⊆
      {x | f x ≤ pairPhysicalVertexEnvelope la ra lb rb lc rc f} := by
    rw [← closure_convexHull_extremePoints
      (pairPhysicalBox_isCompact la ra lb rb lc rc) (pairPhysicalBox_convex la ra lb rb lc rc)]
    exact closure_minimal (convexHull_min hext hconvex) hclosed
  have hbounded : BddAbove (f '' pairPhysicalBox la ra lb rb lc rc) :=
    ((pairPhysicalBox_isCompact la ra lb rb lc rc).image hcont).bddAbove
  have hzero : 0 ≤ sSup (f '' pairPhysicalBox la ra lb rb lc rc) := by
    obtain ⟨x,hx⟩ := hP
    exact (hnn x).trans (le_csSup hbounded ⟨x,hx,rfl⟩)
  apply le_antisymm
  · unfold pairPhysicalVertexEnvelope
    apply Finset.sup'_le
    intro k _
    unfold pairPhysicalVertexScore
    split_ifs with hk
    · exact le_csSup hbounded ⟨_,hk,rfl⟩
    · exact hzero
  · apply csSup_le (hP.image f)
    rintro _ ⟨x,hx,rfl⟩
    exact hcover hx

theorem pairLinearError_abs_convex (u v w : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : ℝ × ℝ × ℝ => |pairLinearError x.1 x.2.1 x.2.2 u v w|) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  have hlin : pairLinearError (p*x.1+q*y.1) (p*x.2.1+q*y.2.1)
      (p*x.2.2+q*y.2.2) u v w =
      p*pairLinearError x.1 x.2.1 x.2.2 u v w +
        q*pairLinearError y.1 y.2.1 y.2.2 u v w := by
    unfold pairLinearError
    linear_combination (u^2+v^2+w^2)*hpq
  change |pairLinearError (p*x.1+q*y.1) (p*x.2.1+q*y.2.1)
      (p*x.2.2+q*y.2.2) u v w| ≤
    p*|pairLinearError x.1 x.2.1 x.2.2 u v w| +
      q*|pairLinearError y.1 y.2.1 y.2.2 u v w|
  rw [hlin]
  exact (abs_add_le _ _).trans_eq (by simp [abs_mul,abs_of_nonneg hp,abs_of_nonneg hq])

private theorem physicalVertex_square_convex (p q x y z : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    (p*x+q*y-z)^2 ≤ p*(x-z)^2+q*(y-z)^2 := by
  have hqeq : q=1-p := by linarith
  subst q
  nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x-y))]

theorem pairSquaredError_convex (u v w : ℝ) :
    ConvexOn ℝ Set.univ
      (fun x : ℝ × ℝ × ℝ => pairSquaredError x.1 x.2.1 x.2.2 u v w) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ p q hp hq hpq
  change (p*x.1+q*y.1-u)^2 + (p*x.2.1+q*y.2.1-v)^2 +
      (p*x.2.2+q*y.2.2-w)^2 ≤
    p*((x.1-u)^2+(x.2.1-v)^2+(x.2.2-w)^2) +
      q*((y.1-u)^2+(y.2.1-v)^2+(y.2.2-w)^2)
  linarith [physicalVertex_square_convex p q x.1 y.1 u hp hq hpq,
    physicalVertex_square_convex p q x.2.1 y.2.1 v hp hq hpq,
    physicalVertex_square_convex p q x.2.2 y.2.2 w hp hq hpq]

noncomputable def pairPhysicalVertexH (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  pairPhysicalVertexEnvelope la ra lb rb lc rc
    (fun x => |pairLinearError x.1 x.2.1 x.2.2 u v w|)

noncomputable def pairPhysicalVertexD (la ra lb rb lc rc u v w : ℝ) : ℝ :=
  pairPhysicalVertexEnvelope la ra lb rb lc rc
    (fun x => pairSquaredError x.1 x.2.1 x.2.2 u v w)

/-- The finite H maximum equals the existing actual physical-set supremum. -/
theorem pairPhysicalH_eq_vertexH (la ra lb rb lc rc u v w : ℝ)
    (ha : -(1/2:ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1/2)
    (hP : (pairPhysicalBox la ra lb rb lc rc).Nonempty) :
    pairPhysicalH la ra lb rb lc rc u v w = pairPhysicalVertexH la ra lb rb lc rc u v w := by
  symm
  apply pairPhysicalVertexEnvelope_eq_sSup la ra lb rb lc rc ha hb hc hP
    _ (pairLinearError_abs_convex u v w)
  · unfold pairLinearError
    fun_prop
  · exact fun _ => abs_nonneg _

/-- The finite D maximum equals the existing actual physical-set supremum. -/
theorem pairPhysicalD_eq_vertexD (la ra lb rb lc rc u v w : ℝ)
    (ha : -(1/2:ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1/2)
    (hP : (pairPhysicalBox la ra lb rb lc rc).Nonempty) :
    pairPhysicalD la ra lb rb lc rc u v w = pairPhysicalVertexD la ra lb rb lc rc u v w := by
  symm
  apply pairPhysicalVertexEnvelope_eq_sSup la ra lb rb lc rc ha hb hc hP
    _ (pairSquaredError_convex u v w)
  · unfold pairSquaredError
    fun_prop
  · intro x
    unfold pairSquaredError
    positivity


/-- The finite candidate filter is nonempty exactly when the actual source box is. -/
theorem pairPhysicalBox_nonempty_iff_vertex (la ra lb rb lc rc : ℝ)
    (ha : -(1/2:ℝ) ≤ la ∧ la ≤ ra ∧ ra ≤ 1/2)
    (hb : -(1/2:ℝ) ≤ lb ∧ lb ≤ rb ∧ rb ≤ 1/2)
    (hc : -(1/2:ℝ) ≤ lc ∧ lc ≤ rc ∧ rc ≤ 1/2) :
    (pairPhysicalBox la ra lb rb lc rc).Nonempty ↔
      ∃ k, pairPhysicalVertex la ra lb rb lc rc k ∈ pairPhysicalBox la ra lb rb lc rc := by
  constructor
  · intro hP
    obtain ⟨x,hx⟩ := (pairPhysicalBox_isCompact la ra lb rb lc rc).extremePoints_nonempty hP
    obtain ⟨k,hk⟩ := pairPhysicalBox_extreme_eq_vertex la ra lb rb lc rc ha hb hc x hx
    exact ⟨k,hk ▸ hx.1⟩
  · rintro ⟨k,hk⟩
    exact ⟨_,hk⟩

/-- Empty boxes produce zero sentinel scores, not a certificate of feasibility. -/
theorem pairPhysicalVertexEnvelope_of_empty (la ra lb rb lc rc : ℝ)
    (hP : ¬ (pairPhysicalBox la ra lb rb lc rc).Nonempty)
    (f : (ℝ × ℝ × ℝ) → ℝ) :
    pairPhysicalVertexEnvelope la ra lb rb lc rc f = 0 := by
  unfold pairPhysicalVertexEnvelope
  apply Finset.sup'_eq_of_forall
  intro k _
  unfold pairPhysicalVertexScore
  split_ifs with hk
  · exact (hP ⟨_,hk⟩).elim
  · rfl

noncomputable def pairPhysicalVertexExpansionBound {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ) : ℝ :=
  pairExpansionBound u v w
    (fun i => pairPhysicalVertexH (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))
    (fun i => pairPhysicalVertexD (la i) (ra i) (lb i) (rb i) (lc i) (rc i) (u i) (v i) (w i))

/-- The entire existing physical expansion equals the explicit finite computation. -/
theorem pairPhysicalExpansionBound_eq_vertexExpansion {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ)
    (ha : ∀ i, -(1/2:ℝ) ≤ la i ∧ la i ≤ ra i ∧ ra i ≤ 1/2)
    (hb : ∀ i, -(1/2:ℝ) ≤ lb i ∧ lb i ≤ rb i ∧ rb i ≤ 1/2)
    (hc : ∀ i, -(1/2:ℝ) ≤ lc i ∧ lc i ≤ rc i ∧ rc i ≤ 1/2)
    (hP : ∀ i, (pairPhysicalBox (la i) (ra i) (lb i) (rb i) (lc i) (rc i)).Nonempty) :
    pairPhysicalExpansionBound la ra lb rb lc rc u v w =
      pairPhysicalVertexExpansionBound la ra lb rb lc rc u v w := by
  unfold pairPhysicalExpansionBound pairPhysicalVertexExpansionBound
  congr 1
  · funext i
    exact pairPhysicalH_eq_vertexH _ _ _ _ _ _ _ _ _ (ha i) (hb i) (hc i) (hP i)
  · funext i
    exact pairPhysicalD_eq_vertexD _ _ _ _ _ _ _ _ _ (ha i) (hb i) (hc i) (hP i)

/-- A finite maximum certificate, with no external convex-hull or local-bound premise. -/
theorem pairPhysicalBoxCertificate_vertexExpansion {ι : Type*} [Fintype ι]
    (la ra lb rb lc rc u v w : ι → ℝ)
    (ha : ∀ i, -(1/2:ℝ) ≤ la i ∧ la i ≤ ra i ∧ ra i ≤ 1/2)
    (hb : ∀ i, -(1/2:ℝ) ≤ lb i ∧ lb i ≤ rb i ∧ rb i ≤ 1/2)
    (hc : ∀ i, -(1/2:ℝ) ≤ lc i ∧ lc i ≤ rc i ∧ rc i ≤ 1/2)
    (hP : ∀ i, (pairPhysicalBox (la i) (ra i) (lb i) (rb i) (lc i) (rc i)).Nonempty) :
    pairPhysicalBoxCertificate la ra lb rb lc rc u v w
      (pairPhysicalVertexExpansionBound la ra lb rb lc rc u v w) := by
  rw [← pairPhysicalExpansionBound_eq_vertexExpansion la ra lb rb lc rc u v w ha hb hc hP]
  exact pairPhysicalBoxCertificate_expansion la ra lb rb lc rc u v w

end Qatlib.QuantumParameterGeneration
