module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

/-!
Rational polynomial feature identities and a constant-feature obstruction. The declarations do not construct an abstract reproducing-kernel Hilbert space.

Preserved from qpg-23 `74eefc930c2f06d59e22d2620990ccdcc4c2856f`, `OPEN-QUESTIONS/quantum-parameter-generation/experiments/qk-lean/L3_RKHS.lean`.
Historical finite checks and scalar identities retain their original mathematical scope.
-/

@[expose] public section

set_option autoImplicit false

namespace QuantumMachineLearning.Concepts.QuantumKernelDiagnostics.RationalFeatures

-- 内积 / 核 / Φ 内积
/-- The rational inner-product polynomial for two two-coordinate features. -/
def ip (ai aj bi bj : ℚ) : ℚ := ai * aj + bi * bj
/-- The square of the rational feature inner-product polynomial. -/
def kern (ai aj bi bj : ℚ) : ℚ := ip ai aj bi bj * ip ai aj bi bj
/-- The four-coordinate tensor-feature inner-product polynomial. -/
def phiIP (ai aj bi bj : ℚ) : ℚ :=
  ai*ai*aj*aj + ai*bi*aj*bj + bi*ai*bj*aj + bi*bi*bj*bj

-- 定理 1: 核 = Φ 内积（一般形式，纯代数）
/-- The squared inner-product polynomial equals its tensor-feature expansion. -/
theorem kern_eq_phiIP (ai aj bi bj : ℚ) :
    kern ai aj bi bj = phiIP ai aj bi bj := by
  unfold kern ip phiIP
  ring

-- 具体验证
example : kern 1 0 0 1 = 0 := by unfold kern ip; norm_num
example : kern 1 (3/5) 0 (4/5) = 9/25 := by unfold kern ip; norm_num
example : kern 0 (3/5) 1 (4/5) = 16/25 := by unfold kern ip; norm_num

-- 目标 f(x) = ⟨φ|O|φ⟩ 其中 O=diag(1,-1)，即 f = a²-b²
/-- The rational signed-square target polynomial. -/
def fval (ai bi : ℚ) : ℚ := ai * ai - bi * bi
-- v_O·Φ(x) = a²-b²（同一表达式）
/-- The linear functional on the explicit tensor features. -/
def vOdot (ai bi : ℚ) : ℚ :=
  1*(ai*ai) + 0*(ai*bi) + 0*(bi*ai) + (-1)*(bi*bi)

-- 定理 2: 目标在匹配核 RKHS 中（一般形式，纯代数）
/-- The signed-square target equals the explicit feature linear functional. -/
theorem f_in_RKHS (ai bi : ℚ) : fval ai bi = vOdot ai bi := by
  unfold fval vOdot
  ring

-- 具体验证
example : fval 1 0 = 1 := by norm_num [fval]
example : fval 0 1 = -1 := by norm_num [fval]
example : fval (3/5) (4/5) = -7/25 := by norm_num [fval]

-- 定理 3（反例）：常量映射的 RKHS 只能实现常量函数
-- 若 ∀(a,b), fval(a,b) = c，则 fval(1,0)=c=1 且 fval(0,1)=c=-1，矛盾
/-- No constant rational function realizes the signed-square target on all inputs. -/
theorem constant_map_cannot_realize :
    ¬ ∃ c : ℚ, ∀ (ai bi : ℚ), fval ai bi = c := by
  intro h
  obtain ⟨c, hc⟩ := h
  have h0 : (1:ℚ) * 1 - 0 * 0 = c := hc 1 0
  have h1 : (0:ℚ) * 0 - 1 * 1 = c := hc 0 1
  simp at h0 h1
  linarith

/-- f 在不同输入取不同值（非常量） -/
example : fval 1 0 ≠ fval 0 1 := by
  norm_num [fval]

end QuantumMachineLearning.Concepts.QuantumKernelDiagnostics.RationalFeatures
