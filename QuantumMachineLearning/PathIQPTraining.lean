module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Basic

/-!

# Path-IQP local moments and exact edge recovery

This narrow module fixes the post-Born algebra used by the path-IQP direct
moment trainer.  It deliberately does not formalize the Hilbert-space Born
bridge yet: the one-body cosine coordinates are `q i`, the adjacent-edge
cosine coordinates are `rho e`, and the displayed moments are the local Walsh
features established analytically in the project's research notes.

The main result `path_edge_ratio` proves, for every edge of a path of any
length, that the ratio of the product of its two one-body moments to the
adjacent two-body moment is the square of that edge's cosine coordinate.
Consequently `pathRecoveredEdge_eq` recovers the edge coordinate exactly from
the three local moments.  Site recovery and quantitative error bounds remain
to be added in later modules; no trainability, TV-learning, or quantum-sampling
claim is made here.
-/

namespace Qatlib.PathIQPTraining

set_option autoImplicit false

variable {n : ℕ}

/-- The left endpoint of an edge of a path with `n` vertices. -/
public def pathEdgeLeft (edge : Fin (n - 1)) : Fin n :=
  ⟨edge.val, by have := edge.isLt; omega⟩

/-- The right endpoint of an edge of a path with `n` vertices. -/
public def pathEdgeRight (edge : Fin (n - 1)) : Fin n :=
  ⟨edge.val + 1, by have := edge.isLt; omega⟩

/-- The cosine coordinate of the edge immediately left of site `i`, or `1` at
the left boundary. -/
public def pathLeftFactor (rho : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : (i : ℕ) = 0 then 1
  else rho ⟨(i : ℕ) - 1, by have hi := i.isLt; omega⟩

/-- The cosine coordinate of the edge immediately right of site `i`, or `1` at
the right boundary. -/
public def pathRightFactor (rho : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  if h : (i : ℕ) < n - 1 then rho ⟨(i : ℕ), h⟩ else 1

/-- The local one-body path-IQP moment in cosine coordinates. -/
public def pathOneBodyMoment (q : Fin n → ℝ) (rho : Fin (n - 1) → ℝ) (i : Fin n) : ℝ :=
  q i * pathLeftFactor rho i * pathRightFactor rho i

/-- The local adjacent-pair path-IQP moment in cosine coordinates. -/
public def pathAdjacentMoment (q : Fin n → ℝ) (rho : Fin (n - 1) → ℝ)
    (edge : Fin (n - 1)) : ℝ :=
  q (pathEdgeLeft edge) * q (pathEdgeRight edge)
    * pathLeftFactor rho (pathEdgeLeft edge)
    * pathRightFactor rho (pathEdgeRight edge)

/-- The exact local moment identity for an interaction edge: the shared edge
coordinate cancels from the adjacent moment, leaving its square. -/
public theorem path_edge_ratio (q : Fin n → ℝ) (rho : Fin (n - 1) → ℝ)
    (edge : Fin (n - 1)) (hq : ∀ i, 0 < q i) (hrho : ∀ e, 0 < rho e) :
    pathOneBodyMoment q rho (pathEdgeLeft edge)
        * pathOneBodyMoment q rho (pathEdgeRight edge)
      / pathAdjacentMoment q rho edge
      = rho edge ^ 2 := by
  have hleft_right : pathRightFactor rho (pathEdgeLeft edge) = rho edge := by
    simp [pathRightFactor, pathEdgeLeft]
  have hright_left : pathLeftFactor rho (pathEdgeRight edge) = rho edge := by
    simp [pathLeftFactor, pathEdgeRight]
  have hq0 : ∀ i, q i ≠ 0 := fun i => ne_of_gt (hq i)
  have hrho0 : ∀ e, rho e ≠ 0 := fun e => ne_of_gt (hrho e)
  have hleftL : pathLeftFactor rho (pathEdgeLeft edge) ≠ 0 := by
    unfold pathLeftFactor
    split
    · simp
    · exact hrho0 _
  have hrightR : pathRightFactor rho (pathEdgeRight edge) ≠ 0 := by
    unfold pathRightFactor
    split
    · exact hrho0 _
    · simp
  have hqL : q (pathEdgeLeft edge) ≠ 0 := hq0 _
  have hqR : q (pathEdgeRight edge) ≠ 0 := hq0 _
  have hrhoE : rho edge ≠ 0 := hrho0 edge
  simp only [
    pathOneBodyMoment,
    pathAdjacentMoment,
    hleft_right,
    hright_left
  ]
  field_simp [hqL, hqR, hrhoE]

/-- Exact recovery of an interaction-edge cosine coordinate from the three
local one-body and adjacent-pair moments. -/
public noncomputable def pathRecoveredEdge (q : Fin n → ℝ) (rho : Fin (n - 1) → ℝ)
    (edge : Fin (n - 1)) : ℝ :=
  Real.sqrt (pathOneBodyMoment q rho (pathEdgeLeft edge)
    * pathOneBodyMoment q rho (pathEdgeRight edge)
    / pathAdjacentMoment q rho edge)

/-- The square-root edge inverse is exact when all cosine coordinates are
positive. -/
public theorem pathRecoveredEdge_eq (q : Fin n → ℝ) (rho : Fin (n - 1) → ℝ)
    (edge : Fin (n - 1)) (hq : ∀ i, 0 < q i) (hrho : ∀ e, 0 < rho e) :
    pathRecoveredEdge q rho edge = rho edge := by
  rw [pathRecoveredEdge, path_edge_ratio q rho edge hq hrho]
  exact Real.sqrt_sq (le_of_lt (hrho edge))

end Qatlib.PathIQPTraining
