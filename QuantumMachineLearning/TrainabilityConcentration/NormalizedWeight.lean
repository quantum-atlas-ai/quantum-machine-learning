module

set_option autoImplicit false

/-!

# Centered constant-8 bound on a finite atomic space

Deterministic stability, for nonnegative rational weights of total mass one,
is `sqDist_scaled_le_shift`: if `a = c • p` then `‖p - a‖² ≤ (1 - c)²`.
`meanShift_sq` rewrites `(1 - μ̂/μ)²` as `((μ̂ - μ)/μ)²`. The factor-two
triangle and the two-copy expansion stay separate as
`sumSq_triangle_lists` and `sumSq_expand_lists`; `pointwiseCentered_of_vectors`
packages them for one pair of copies.

`centeredConstant8_tail` is only the finite-atomic transfer. It assumes each
atom already satisfies that pointwise package, assumes both copies obey the
second-moment bounds `E[shift] ≤ c` and `E[anchor] ≤ c`, and assumes the
cross-term expectation is zero. Markov then gives `Pr(Δ ≥ t) ≤ (8c)/t`.

`iid_sample_mean_variance` and `iid_anchor_second_moment` prove
`E[(μ̂ − μ)²] = σ²/N` and `E‖a − u‖² = σ²/(Nμ²)` for a finite i.i.d. product
of rational atoms with total mass one. They do not use nonnegativity.
`iid_shift_anchor_budget` identifies the common value `c = σ²/(Nμ²)`.
`iid_normalized_shift_le` uses nonnegativity to bound `E‖p − a‖²` by that
same `c`. On a nonpositive coordinate sum the normalized vector is undefined
and the integrand is zero.

`iid_centered_cross_zero` is the separate two-copy statement: the expected dot
product of centered weights `p − u` is zero. On a nonpositive coordinate sum
that centered vector is the zero vector of length `n`.
`iid_centered_constant8_tail` feeds that cross term, the shift bound, and the
anchor budget into `centeredConstant8_tail` with `c = σ²/(Nμ²)`.
`iid_centered_constant8_scale` uses the threshold `k²/N`. On a nonpositive
coordinate sum the normalized vector is the uniform vector, so the centered
difference is the zero vector of length `n`. The quotient `(8c)/(k²/N)` is not
separately rewritten as `8σ²/(μ²k²)`.

Lemma 6 (105) is not stated. These atoms are not a general probability space.
-/

namespace QuantumMachineLearning.TrainabilityConcentration

private theorem den_ne (a : Rat) : a.den ≠ 0 :=
  Nat.ne_of_gt a.den_pos

/-- A square of an integer is nonnegative. -/
private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := Int.neg_nonneg_of_nonpos h
    simpa [Int.neg_mul_neg] using Int.mul_nonneg hneg hneg

/-- A product of nonnegative rationals is nonnegative. -/
private theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have hden := Nat.mul_ne_zero (den_ne a) (den_ne b)
  rw [Rat.mul_def, ← Rat.num_nonneg, Rat.num_normalize hden]
  exact Int.ediv_nonneg
    (Int.mul_nonneg (Rat.num_nonneg.mpr ha) (Rat.num_nonneg.mpr hb))
    (Int.natCast_nonneg _)

/-- A rational square is nonnegative. -/
private theorem rat_sq_nonneg (a : Rat) : 0 ≤ a * a := by
  have hden := Nat.mul_ne_zero (den_ne a) (den_ne a)
  rw [Rat.mul_def, ← Rat.num_nonneg, Rat.num_normalize hden]
  exact Int.ediv_nonneg (int_sq_nonneg a.num) (Int.natCast_nonneg _)

/-- Adding a nonnegative rational does not decrease the other summand. -/
private theorem rat_le_add_right {a b : Rat} (hb : 0 ≤ b) : a ≤ a + b := by
  have h : a + 0 ≤ a + b := (Rat.add_le_add_left).2 hb
  have h0 : a + 0 = a := by grind
  rwa [h0] at h

/-- Adding a nonnegative rational on the left does not decrease the other summand. -/
private theorem rat_le_add_left {a b : Rat} (ha : 0 ≤ a) : b ≤ a + b := by
  have hcomm : a + b = b + a := by grind
  rw [hcomm]
  exact rat_le_add_right ha

/-- The sum of nonnegative rationals is nonnegative. -/
private theorem rat_add_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  Rat.le_trans ha (rat_le_add_right hb)

/-- Addition preserves rational inequalities in each argument. -/
private theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := by
    have h : c + a ≤ c + b := (Rat.add_le_add_left).2 hab
    have hca : c + a = a + c := by grind
    have hcb : c + b = b + c := by grind
    rwa [hca, hcb] at h
  exact Rat.le_trans h1 ((Rat.add_le_add_left).2 hcd)

/-- Nonnegative scaling preserves a rational inequality. -/
private theorem rat_mul_le_mul_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  rw [Rat.le_iff_sub_nonneg] at h ⊢
  have hsub : b * c - a * c = (b - a) * c := by grind
  rw [hsub]
  exact rat_mul_nonneg h hc

/-- A nonnegative numerator that is not zero is strictly positive. -/
private theorem int_pos_of_nonneg_ne {a : Int} (h : 0 ≤ a) (hne : a ≠ 0) : 0 < a :=
  (Int.lt_iff_le_and_ne).2 ⟨h, Ne.symm hne⟩

/-- Zero numerator forces the rational to be zero. -/
private theorem rat_zero_of_num_zero {a : Rat} (h : a.num = 0) : a = 0 := by
  apply Rat.le_antisymm
  · rw [Rat.le_iff, h]
    simp
  · exact (Rat.num_nonneg).mp (by rw [h]; decide)

/-- A positive rational has positive numerator. -/
private theorem rat_num_pos {a : Rat} (h : 0 < a) : 0 < a.num := by
  have hle : 0 ≤ a.num := Rat.num_nonneg.mpr (Rat.le_of_lt h)
  have hne : a.num ≠ 0 := by
    intro hz
    exact (Rat.ne_of_lt h) (Eq.symm (rat_zero_of_num_zero hz))
  exact int_pos_of_nonneg_ne hle hne

/-- The sign of a positive integer is one. -/
private theorem int_sign_one_of_pos {a : Int} (h : 0 < a) : a.sign = 1 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact absurd h (Int.lt_irrefl 0)
    | succ _ => rfl
  | negSucc n =>
    have hlt : Int.negSucc n < 0 := Int.negSucc_lt_zero n
    have hle : 0 ≤ Int.negSucc n := Int.le_of_lt h
    exact False.elim (Int.lt_irrefl (Int.negSucc n) (Int.lt_trans hlt
      ((Int.lt_iff_le_and_ne).2 ⟨hle, Int.ne_of_lt h⟩)))

/-- The inverse of a positive rational is nonnegative. -/
private theorem rat_inv_nonneg {a : Rat} (h : 0 < a) : 0 ≤ a⁻¹ := by
  rw [← Rat.num_nonneg, Rat.num_inv, int_sign_one_of_pos (rat_num_pos h)]
  simp

/-- Dividing by a positive rational preserves and reflects inequalities. -/
private theorem rat_le_div_iff {a b t : Rat} (ht : 0 < t) : a ≤ b / t ↔ t * a ≤ b := by
  have ht0 : 0 ≤ t := Rat.le_of_lt ht
  have hinv : 0 ≤ t⁻¹ := rat_inv_nonneg ht
  constructor
  · intro h
    have h' := rat_mul_le_mul_right h ht0
    have hL : a * t = t * a := by grind
    have hR : b / t * t = b := by
      rw [Rat.div_def]
      calc
        b * t⁻¹ * t = b * (t⁻¹ * t) := by grind
        _ = b * 1 := by rw [Rat.inv_mul_cancel t (Ne.symm (Rat.ne_of_lt ht))]
        _ = b := by grind
    rwa [hL, hR] at h'
  · intro h
    have h' := rat_mul_le_mul_right h hinv
    have hL : t * a * t⁻¹ = a := by
      calc
        t * a * t⁻¹ = a * (t * t⁻¹) := by grind
        _ = a * 1 := by rw [Rat.mul_inv_cancel t (Ne.symm (Rat.ne_of_lt ht))]
        _ = a := by grind
    have hR : b * t⁻¹ = b / t := by
      rw [Rat.div_def]
    rwa [hL, hR] at h'

/-- A quotient by a positive rational stays nonnegative when the numerator does. -/
private theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact rat_mul_nonneg ha (rat_inv_nonneg hb)

/-- The sum of a list of rationals. -/
public def listSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + listSum xs

/-- The squared Euclidean norm of a rational list. -/
public def sumSq : List Rat → Rat
  | [] => 0
  | x :: xs => x * x + sumSq xs

/-- Scalar multiplication of a rational list. -/
public def smulList (c : Rat) : List Rat → List Rat
  | [] => []
  | x :: xs => c * x :: smulList c xs

/-- Coordinatewise sum. Unequal lengths are sent to the empty list. -/
def vadd : List Rat → List Rat → List Rat
  | [], [] => []
  | x :: xs, y :: ys => (x + y) :: vadd xs ys
  | _, _ => []

/-- Coordinatewise difference. Unequal lengths are sent to the empty list. -/
public def vsub : List Rat → List Rat → List Rat
  | [], [] => []
  | x :: xs, y :: ys => (x - y) :: vsub xs ys
  | _, _ => []

/-- The standard dot product. Unequal lengths contribute zero. -/
public def dot : List Rat → List Rat → Rat
  | [], [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- Every squared norm is nonnegative. -/
private theorem sumSq_nonneg : ∀ xs, 0 ≤ sumSq xs
  | [] => Rat.le_refl
  | x :: xs => rat_add_nonneg (rat_sq_nonneg x) (sumSq_nonneg xs)

/-- A sum of nonnegative coordinates is nonnegative. -/
private theorem listSum_nonneg : ∀ xs, (∀ x ∈ xs, 0 ≤ x) → 0 ≤ listSum xs
  | [], _ => Rat.le_refl
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.mem_cons.2 (Or.inl rfl))
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons.2 (Or.inr hy))
    exact rat_add_nonneg hx (listSum_nonneg xs hxs)

/-- For nonnegative coordinates, the squared norm is at most the square of the sum. -/
private theorem sumSq_le_sq_listSum : ∀ xs, (∀ x ∈ xs, 0 ≤ x) →
    sumSq xs ≤ listSum xs * listSum xs
  | [], _ => by
    simp [sumSq, listSum]
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.mem_cons.2 (Or.inl rfl))
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => h y (List.mem_cons.2 (Or.inr hy))
    have ih := sumSq_le_sq_listSum xs hxs
    have hsum : 0 ≤ listSum xs := listSum_nonneg xs hxs
    have hcross : 0 ≤ 2 * x * listSum xs :=
      rat_mul_nonneg (rat_mul_nonneg (by decide) hx) hsum
    have hexp : (x + listSum xs) * (x + listSum xs) =
        x * x + (2 * x * listSum xs + listSum xs * listSum xs) := by grind
    have h1 : sumSq (x :: xs) ≤ x * x + listSum xs * listSum xs := by
      simp [sumSq]
      exact rat_add_le_add Rat.le_refl ih
    have h2 : x * x + listSum xs * listSum xs ≤
        x * x + (2 * x * listSum xs + listSum xs * listSum xs) :=
      rat_add_le_add Rat.le_refl (rat_le_add_left hcross)
    simp [listSum]
    rw [hexp]
    exact Rat.le_trans h1 h2

/-- A nonnegative rational list of total mass one has squared norm at most one.
This is only the normalization comparison `‖p‖² ≤ 1`. It does not prove the
centered constant-8 bound, the Markov tail, or Lemma 6 (105). -/
public theorem sumSq_le_one_of_probability (xs : List Rat)
    (hnn : ∀ x ∈ xs, 0 ≤ x) (hsum : listSum xs = 1) : sumSq xs ≤ 1 := by
  have h := sumSq_le_sq_listSum xs hnn
  have hsq : listSum xs * listSum xs = 1 := by
    rw [hsum]
    grind
  rwa [hsq] at h

/-- Nonnegative scaling on the left preserves a rational inequality. -/
private theorem rat_mul_le_mul_left {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  have hright : a * c ≤ b * c := rat_mul_le_mul_right h hc
  have hca : c * a = a * c := by grind
  have hcb : c * b = b * c := by grind
  rw [← hca, ← hcb] at hright
  exact hright

/-- Scalar multiplication multiplies the squared norm by the square of the scalar. -/
private theorem sumSq_smul (c : Rat) : ∀ xs, sumSq (smulList c xs) = c * c * sumSq xs
  | [] => by simp [smulList, sumSq]
  | x :: xs => by
    simp [smulList, sumSq, sumSq_smul c xs]
    grind

/-- Subtracting a scalar multiple is scaling by one minus that scalar. -/
private theorem vsub_eq_smul_one_sub (c : Rat) :
    ∀ xs, vsub xs (smulList c xs) = smulList (1 - c) xs
  | [] => by simp [vsub, smulList]
  | x :: xs => by
    simp [vsub, smulList, vsub_eq_smul_one_sub c xs]
    grind

/-- Squaring forgets the sign in `(1 - μ̂/μ)² = ((μ̂ - μ)/μ)²`. -/
public theorem meanShift_sq (hat mu : Rat) (hmu : mu ≠ 0) :
    (1 - hat / mu) * (1 - hat / mu) =
      ((hat - mu) / mu) * ((hat - mu) / mu) := by
  have hcancel : mu * mu⁻¹ = 1 := Rat.mul_inv_cancel mu hmu
  have hleft : 1 - hat / mu = (mu - hat) * mu⁻¹ := by
    rw [Rat.div_def]
    calc
      1 - hat * mu⁻¹ = mu * mu⁻¹ - hat * mu⁻¹ := by rw [← hcancel]
      _ = (mu - hat) * mu⁻¹ := by grind
  have hright : (hat - mu) / mu = (hat - mu) * mu⁻¹ := by rw [Rat.div_def]
  have hneg : mu - hat = -(hat - mu) := by grind
  rw [hleft, hright, hneg]
  grind

/-- A nonnegative probability vector satisfies `‖p - c•p‖² ≤ (1 - c)²`.
With `c = μ̂/μ`, `meanShift_sq` turns the right-hand side into `((μ̂ - μ)/μ)²`.
This is the deterministic stability step: no expectation, no tail, and not
Lemma 6. -/
public theorem sqDist_scaled_le_shift (c : Rat) (xs : List Rat)
    (hnn : ∀ x ∈ xs, 0 ≤ x) (hsum : listSum xs = 1) :
    sumSq (vsub xs (smulList c xs)) ≤ (1 - c) * (1 - c) := by
  have hscale : sumSq (vsub xs (smulList c xs)) =
      ((1 - c) * (1 - c)) * sumSq xs := by
    rw [vsub_eq_smul_one_sub, sumSq_smul]
  rw [hscale]
  have hsq : sumSq xs ≤ 1 := sumSq_le_one_of_probability xs hnn hsum
  have hfac : 0 ≤ (1 - c) * (1 - c) := rat_sq_nonneg (1 - c)
  have hmul : ((1 - c) * (1 - c)) * sumSq xs ≤ ((1 - c) * (1 - c)) * 1 :=
    rat_mul_le_mul_left hfac hsq
  have hone : ((1 - c) * (1 - c)) * 1 = (1 - c) * (1 - c) := by grind
  rwa [hone] at hmul

/-- A coordinate obeys `(x + y)² ≤ 2x² + 2y²`. -/
private theorem sq_add_le_two (x y : Rat) :
    (x + y) * (x + y) ≤ 2 * (x * x) + 2 * (y * y) := by
  rw [Rat.le_iff_sub_nonneg]
  have hdiff : 2 * (x * x) + 2 * (y * y) - (x + y) * (x + y) =
      (x - y) * (x - y) := by grind
  rw [hdiff]
  exact rat_sq_nonneg (x - y)

/-- Equal-length lists obey `‖x - z‖² ≤ 2‖x - y‖² + 2‖y - z‖²`.
The factor two is deterministic and is not the constant-8 tail. -/
public theorem sumSq_triangle_lists :
    ∀ xs ys zs : List Rat,
      xs.length = ys.length → ys.length = zs.length →
      sumSq (vsub xs zs) ≤ 2 * sumSq (vsub xs ys) + 2 * sumSq (vsub ys zs) := by
  intro xs
  induction xs with
  | nil =>
    intro ys zs hxy hyz
    cases ys with
    | cons _ _ =>
      simp [List.length_cons] at hxy
    | nil =>
      cases zs with
      | cons _ _ =>
        simp [List.length_cons] at hyz
      | nil =>
        simp [sumSq, vsub]
        grind
  | cons x xs ih =>
    intro ys zs hxy hyz
    cases ys with
    | nil =>
      simp [List.length_cons] at hxy
    | cons y ys =>
      cases zs with
      | nil =>
        simp [List.length_cons] at hyz
      | cons z zs =>
        simp [List.length_cons] at hxy hyz
        have hxy' : xs.length = ys.length := by omega
        have hyz' : ys.length = zs.length := by omega
        have htail := ih ys zs hxy' hyz'
        have hcoord : (x - z) * (x - z) ≤
            2 * ((x - y) * (x - y)) + 2 * ((y - z) * (y - z)) := by
          have hsum : x - z = (x - y) + (y - z) := by grind
          rw [hsum]
          exact sq_add_le_two (x - y) (y - z)
        simp [sumSq, vsub]
        have hsumLe := rat_add_le_add hcoord htail
        have hregroup :
            2 * ((x - y) * (x - y)) + 2 * ((y - z) * (y - z)) +
                (2 * sumSq (vsub xs ys) + 2 * sumSq (vsub ys zs)) =
              2 * ((x - y) * (x - y) + sumSq (vsub xs ys)) +
                2 * ((y - z) * (y - z) + sumSq (vsub ys zs)) := by grind
        rw [← hregroup]
        exact hsumLe

/-- One coordinate expands around an arbitrary center, keeping the product. -/
private theorem sq_expand (p q u : Rat) :
    (p - q) * (p - q) =
      (p - u) * (p - u) + (q - u) * (q - u) -
        2 * ((p - u) * (q - u)) := by grind

/-- Equal-length copies expand as
`‖p - p'‖² = ‖p - u‖² + ‖p' - u‖² - 2⟨p - u, p' - u⟩`.
The inner product is kept; it is not set to zero here. -/
public theorem sumSq_expand_lists :
    ∀ p q u : List Rat,
      p.length = u.length → q.length = u.length →
      sumSq (vsub p q) =
        sumSq (vsub p u) + sumSq (vsub q u) -
          2 * dot (vsub p u) (vsub q u) := by
  intro p
  induction p with
  | nil =>
    intro q u hp hq
    cases u with
    | cons _ _ =>
      simp [List.length_cons] at hp
    | nil =>
      cases q with
      | cons _ _ =>
        simp [List.length_cons] at hq
      | nil =>
        simp [sumSq, vsub, dot]
        grind
  | cons x xs ih =>
    intro q u hp hq
    cases u with
    | nil =>
      simp [List.length_cons] at hp
    | cons z us =>
      cases q with
      | nil =>
        simp [List.length_cons] at hq
      | cons y ys =>
        simp [List.length_cons] at hp hq
        have hp' : xs.length = us.length := by omega
        have hq' : ys.length = us.length := by omega
        have ihv := ih ys us hp' hq'
        simp [sumSq, vsub, dot]
        rw [ihv, sq_expand x y z]
        grind

/-- One atom of a finite law on a pair of normalized-weight copies. -/
public structure TwoCopyAtom where
  /-- Atomic mass. -/
  weight : Rat
  /-- Squared distance from the first normalized vector to its mean-scaled vector. -/
  shift : Rat
  /-- Squared distance from the first mean-scaled vector to the center. -/
  anchor : Rat
  /-- Squared distance from the second normalized vector to its mean-scaled vector. -/
  shift' : Rat
  /-- Squared distance from the second mean-scaled vector to the center. -/
  anchor' : Rat
  /-- Squared distance from the first normalized vector to the center. -/
  center : Rat
  /-- Squared distance from the second normalized vector to the center. -/
  center' : Rat
  /-- Inner product of the two centered vectors. -/
  cross : Rat
  /-- Squared distance between the two normalized vectors. -/
  delta : Rat

/-- Pointwise input to the constant-8 assembly.
The two distance inequalities are the factor-two triangle. The delta equation
keeps the cross term. Nonnegativity of the mass and of delta is the Markov input. -/
public def pointwiseCentered (a : TwoCopyAtom) : Prop :=
  a.center ≤ 2 * a.shift + 2 * a.anchor ∧
    a.center' ≤ 2 * a.shift' + 2 * a.anchor' ∧
      a.delta = a.center + a.center' - 2 * a.cross ∧
        0 ≤ a.weight ∧ 0 ≤ a.delta

/-- Finite-atomic expectation `∑ weight · f`. -/
public def atomExpect (f : TwoCopyAtom → Rat) : List TwoCopyAtom → Rat
  | [] => 0
  | a :: as => a.weight * f a + atomExpect f as

/-- Total atomic mass. -/
public def atomWeightSum : List TwoCopyAtom → Rat
  | [] => 0
  | a :: as => a.weight + atomWeightSum as

/-- Total mass of the atoms whose delta is at least a threshold. -/
public def atomMassGe (t : Rat) : List TwoCopyAtom → Rat
  | [] => 0
  | a :: as => (if t ≤ a.delta then a.weight else 0) + atomMassGe t as

/-- A pointwise inequality passes inside a nonnegative atomic expectation. -/
private theorem expect_le_of_le {f g : TwoCopyAtom → Rat} :
    ∀ as, (∀ a ∈ as, 0 ≤ a.weight ∧ f a ≤ g a) →
      atomExpect f as ≤ atomExpect g as
  | [], _ => by simp [atomExpect]
  | a :: as, h => by
    have ha := h a (List.mem_cons.2 (Or.inl rfl))
    have hrest : ∀ b ∈ as, 0 ≤ b.weight ∧ f b ≤ g b :=
      fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    simp [atomExpect]
    exact rat_add_le_add (rat_mul_le_mul_left ha.1 ha.2) (expect_le_of_le as hrest)

/-- Atomic expectation is additive in the integrand. -/
private theorem expect_add (f g : TwoCopyAtom → Rat) :
    ∀ as, atomExpect (fun a => f a + g a) as = atomExpect f as + atomExpect g as
  | [] => by
    simp [atomExpect]
    grind
  | a :: as => by
    simp [atomExpect, expect_add f g as]
    grind

/-- A constant factor leaves an atomic expectation. -/
private theorem expect_smul (c : Rat) (f : TwoCopyAtom → Rat) :
    ∀ as, atomExpect (fun a => c * f a) as = c * atomExpect f as
  | [] => by simp [atomExpect]
  | a :: as => by
    simp [atomExpect, expect_smul c f as]
    grind

/-- Equal integrands have equal atomic expectations. -/
private theorem expect_congr (f g : TwoCopyAtom → Rat) :
    ∀ as, (∀ a ∈ as, f a = g a) → atomExpect f as = atomExpect g as
  | [], _ => by simp [atomExpect]
  | a :: as, h => by
    have hrest : ∀ b ∈ as, f b = g b :=
      fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    simp [atomExpect, h a (List.mem_cons.2 (Or.inl rfl)), expect_congr f g as hrest]

/-- Vectors of one common length satisfy the pointwise constant-8 package.
`shift` and `anchor` remain separate from `delta`; the cross term is not erased. -/
public theorem pointwiseCentered_of_vectors
    (w : Rat) (hw : 0 ≤ w) (p a u p' a' : List Rat)
    (hpa : p.length = a.length) (hau : a.length = u.length)
    (hp'a' : p'.length = a'.length) (ha'u : a'.length = u.length) :
    pointwiseCentered {
      weight := w
      shift := sumSq (vsub p a)
      anchor := sumSq (vsub a u)
      shift' := sumSq (vsub p' a')
      anchor' := sumSq (vsub a' u)
      center := sumSq (vsub p u)
      center' := sumSq (vsub p' u)
      cross := dot (vsub p u) (vsub p' u)
      delta := sumSq (vsub p p')
    } := by
  have hpu : p.length = u.length := Eq.trans hpa hau
  have hp'u : p'.length = u.length := Eq.trans hp'a' ha'u
  refine ⟨?_, ?_, ?_, hw, sumSq_nonneg (vsub p p')⟩
  · exact sumSq_triangle_lists p a u hpa hau
  · exact sumSq_triangle_lists p' a' u hp'a' ha'u
  · exact sumSq_expand_lists p p' u hpu hp'u

/-- The threshold indicator contributes at most the nonnegative value. -/
private theorem markov_step (w v t : Rat) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    (if t ≤ v then w else 0) * t ≤ w * v := by
  by_cases htv : t ≤ v
  · rw [ite_eq_left htv]
    exact rat_mul_le_mul_left hw htv
  · rw [ite_eq_right htv]
    have h0 : (0 : Rat) * t = 0 := by grind
    rw [h0]
    exact rat_mul_nonneg hw hv

/-- Finite-atomic Markov inequality for a nonnegative integrand. -/
private theorem markov_list (t : Rat) :
    ∀ as, (∀ a ∈ as, 0 ≤ a.weight ∧ 0 ≤ a.delta) →
      atomMassGe t as * t ≤ atomExpect (fun a => a.delta) as
  | [], _ => by simp [atomMassGe, atomExpect]
  | a :: as, h => by
    have ha := h a (List.mem_cons.2 (Or.inl rfl))
    have hrest : ∀ b ∈ as, 0 ≤ b.weight ∧ 0 ≤ b.delta :=
      fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    have ih := markov_list t as hrest
    have hdist :
        ((if t ≤ a.delta then a.weight else 0) + atomMassGe t as) * t =
          (if t ≤ a.delta then a.weight else 0) * t + atomMassGe t as * t := by grind
    simp [atomMassGe, atomExpect]
    rw [hdist]
    exact rat_add_le_add (markov_step a.weight a.delta t ha.1 ha.2) ih

/-- Under the pointwise triangle, a zero cross-term expectation, and the four
second-moment bounds, the expected squared distance is at most `8c`.
Those second-moment bounds are hypotheses, not identities derived here. -/
public theorem centered_expectation_le_eight
    (as : List TwoCopyAtom) (c : Rat)
    (hp : ∀ a ∈ as, pointwiseCentered a)
    (hshift : atomExpect (fun a => a.shift) as ≤ c)
    (hshift' : atomExpect (fun a => a.shift') as ≤ c)
    (hanchor : atomExpect (fun a => a.anchor) as ≤ c)
    (hanchor' : atomExpect (fun a => a.anchor') as ≤ c)
    (hcross : atomExpect (fun a => a.cross) as = 0) :
    atomExpect (fun a => a.delta) as ≤ 8 * c := by
  have hweight : ∀ a ∈ as, 0 ≤ a.weight := fun a ha => (hp a ha).2.2.2.1
  have hcenter : ∀ a ∈ as, a.center ≤ 2 * a.shift + 2 * a.anchor :=
    fun a ha => (hp a ha).1
  have hcenter' : ∀ a ∈ as, a.center' ≤ 2 * a.shift' + 2 * a.anchor' :=
    fun a ha => (hp a ha).2.1
  have hdeltaEq : ∀ a ∈ as, a.delta = a.center + a.center' - 2 * a.cross :=
    fun a ha => (hp a ha).2.2.1
  have hEc : atomExpect (fun a => a.center) as ≤
      atomExpect (fun a => 2 * a.shift + 2 * a.anchor) as :=
    expect_le_of_le as fun a ha => ⟨hweight a ha, hcenter a ha⟩
  have hsplit :
      atomExpect (fun a => 2 * a.shift + 2 * a.anchor) as =
        2 * atomExpect (fun a => a.shift) as + 2 * atomExpect (fun a => a.anchor) as := by
    calc
      atomExpect (fun a => 2 * a.shift + 2 * a.anchor) as
          = atomExpect (fun a => 2 * a.shift) as +
              atomExpect (fun a => 2 * a.anchor) as :=
            expect_add (fun a => 2 * a.shift) (fun a => 2 * a.anchor) as
      _ = 2 * atomExpect (fun a => a.shift) as +
            atomExpect (fun a => 2 * a.anchor) as := by
          rw [expect_smul 2 (fun a => a.shift)]
      _ = 2 * atomExpect (fun a => a.shift) as +
            2 * atomExpect (fun a => a.anchor) as := by
          rw [expect_smul 2 (fun a => a.anchor)]
  have htwo : 0 ≤ (2 : Rat) := by decide
  have hlin : atomExpect (fun a => 2 * a.shift + 2 * a.anchor) as ≤ 2 * c + 2 * c := by
    rw [hsplit]
    exact rat_add_le_add (rat_mul_le_mul_left htwo hshift)
      (rat_mul_le_mul_left htwo hanchor)
  have h4 : 2 * c + 2 * c = 4 * c := by grind
  have hEc4 : atomExpect (fun a => a.center) as ≤ 4 * c := by
    rw [← h4]
    exact Rat.le_trans hEc hlin
  have hEc' : atomExpect (fun a => a.center') as ≤
      atomExpect (fun a => 2 * a.shift' + 2 * a.anchor') as :=
    expect_le_of_le as fun a ha => ⟨hweight a ha, hcenter' a ha⟩
  have hsplit' :
      atomExpect (fun a => 2 * a.shift' + 2 * a.anchor') as =
        2 * atomExpect (fun a => a.shift') as +
          2 * atomExpect (fun a => a.anchor') as := by
    calc
      atomExpect (fun a => 2 * a.shift' + 2 * a.anchor') as
          = atomExpect (fun a => 2 * a.shift') as +
              atomExpect (fun a => 2 * a.anchor') as :=
            expect_add (fun a => 2 * a.shift') (fun a => 2 * a.anchor') as
      _ = 2 * atomExpect (fun a => a.shift') as +
            atomExpect (fun a => 2 * a.anchor') as := by
          rw [expect_smul 2 (fun a => a.shift')]
      _ = 2 * atomExpect (fun a => a.shift') as +
            2 * atomExpect (fun a => a.anchor') as := by
          rw [expect_smul 2 (fun a => a.anchor')]
  have hlin' : atomExpect (fun a => 2 * a.shift' + 2 * a.anchor') as ≤
      2 * c + 2 * c := by
    rw [hsplit']
    exact rat_add_le_add (rat_mul_le_mul_left htwo hshift')
      (rat_mul_le_mul_left htwo hanchor')
  have hEc'4 : atomExpect (fun a => a.center') as ≤ 4 * c := by
    rw [← h4]
    exact Rat.le_trans hEc' hlin'
  have hEd : atomExpect (fun a => a.delta) as =
      atomExpect (fun a => a.center + a.center' - 2 * a.cross) as :=
    expect_congr (fun a => a.delta)
      (fun a => a.center + a.center' - 2 * a.cross) as hdeltaEq
  have hsplitD :
      atomExpect (fun a => a.center + a.center' - 2 * a.cross) as =
        atomExpect (fun a => a.center) as + atomExpect (fun a => a.center') as -
          2 * atomExpect (fun a => a.cross) as := by
    have hsub : ∀ a : TwoCopyAtom,
        a.center + a.center' - 2 * a.cross =
          a.center + a.center' + -(2 * a.cross) := fun _ => by grind
    have hneg : ∀ a : TwoCopyAtom, -(2 * a.cross) = (-(2 : Rat)) * a.cross :=
      fun _ => by grind
    calc
      atomExpect (fun a => a.center + a.center' - 2 * a.cross) as
          = atomExpect (fun a => a.center + a.center' + -(2 * a.cross)) as :=
            expect_congr (fun a => a.center + a.center' - 2 * a.cross)
              (fun a => a.center + a.center' + -(2 * a.cross)) as
              fun a _ => hsub a
      _ = atomExpect (fun a => a.center + a.center') as +
            atomExpect (fun a => -(2 * a.cross)) as :=
          expect_add (fun a => a.center + a.center') (fun a => -(2 * a.cross)) as
      _ = atomExpect (fun a => a.center) as + atomExpect (fun a => a.center') as +
            atomExpect (fun a => -(2 * a.cross)) as := by
          rw [expect_add (fun a => a.center) (fun a => a.center')]
      _ = atomExpect (fun a => a.center) as + atomExpect (fun a => a.center') as +
            (-(2 : Rat)) * atomExpect (fun a => a.cross) as := by
          rw [expect_congr (fun a => -(2 * a.cross))
            (fun a => (-(2 : Rat)) * a.cross) as fun a _ => hneg a]
          rw [expect_smul (-(2 : Rat)) (fun a => a.cross)]
      _ = atomExpect (fun a => a.center) as + atomExpect (fun a => a.center') as -
            2 * atomExpect (fun a => a.cross) as := by grind
  rw [hEd, hsplitD, hcross]
  have hzero : atomExpect (fun a => a.center) as + atomExpect (fun a => a.center') as -
      2 * (0 : Rat) =
      atomExpect (fun a => a.center) as + atomExpect (fun a => a.center') as := by grind
  rw [hzero]
  have hsum : atomExpect (fun a => a.center) as + atomExpect (fun a => a.center') as ≤
      4 * c + 4 * c := rat_add_le_add hEc4 hEc'4
  have h8 : 4 * c + 4 * c = 8 * c := by grind
  rwa [h8] at hsum

/-- Finite-atomic tail. When `atomWeightSum as = 1`, `atomMassGe t as` is the
probability of `Δ ≥ t`. The bound is `(8c)/t`, not Lemma 6 (105). The value
`c = σ²/(Nμ²)` is not derived in this theorem. -/
public theorem centeredConstant8_tail
    (as : List TwoCopyAtom) (c t : Rat)
    (hp : ∀ a ∈ as, pointwiseCentered a)
    (hshift : atomExpect (fun a => a.shift) as ≤ c)
    (hshift' : atomExpect (fun a => a.shift') as ≤ c)
    (hanchor : atomExpect (fun a => a.anchor) as ≤ c)
    (hanchor' : atomExpect (fun a => a.anchor') as ≤ c)
    (hcross : atomExpect (fun a => a.cross) as = 0)
    (hprob : atomWeightSum as = 1)
    (ht : 0 < t) :
    atomMassGe t as ≤ (8 * c) / t := by
  have hE := centered_expectation_le_eight as c hp hshift hshift' hanchor hanchor'
    hcross
  have hnn : ∀ a ∈ as, 0 ≤ a.weight ∧ 0 ≤ a.delta :=
    fun a ha => ⟨(hp a ha).2.2.2.1, (hp a ha).2.2.2.2⟩
  have hm : atomMassGe t as * t ≤ atomExpect (fun a => a.delta) as :=
    markov_list t as hnn
  have hle : atomMassGe t as * t ≤ 8 * c := Rat.le_trans hm hE
  have hcomm : t * atomMassGe t as = atomMassGe t as * t := by grind
  have htail : atomMassGe t as ≤ (8 * c) / t := by
    rw [rat_le_div_iff ht, hcomm]
    exact hle
  have hleft : atomMassGe t as * atomWeightSum as = atomMassGe t as := by
    rw [hprob]
    grind
  have hright : (8 * c) / t * atomWeightSum as = (8 * c) / t := by
    rw [hprob]
    grind
  have hpos : 0 ≤ atomWeightSum as := by
    rw [hprob]
    decide
  rw [← hleft, ← hright]
  exact rat_mul_le_mul_right htail hpos

/-- A positive natural number stays nonzero as a rational. -/
private theorem natCast_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have hnum : (n : Rat).num = 0 := by
    rw [h]
    rfl
  rw [Rat.num_natCast] at hnum
  exact absurd (Int.ofNat.inj hnum) (Nat.ne_of_gt hn)

/-- A product of nonzero rationals is nonzero. -/
private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have hy : a * b * (b⁻¹ * a⁻¹) = 1 := by
    calc
      a * b * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by grind
      _ = a * 1 * a⁻¹ := by rw [Rat.mul_inv_cancel b hb]
      _ = a * a⁻¹ := by grind
      _ = 1 := Rat.mul_inv_cancel a ha
  rw [h] at hy
  have h0 : (0 : Rat) * (b⁻¹ * a⁻¹) = 0 := by grind
  rw [h0] at hy
  exact absurd hy (by decide : (0 : Rat) ≠ 1)

/-- The inverse of a product is the reversed product of the inverses. -/
private theorem rat_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hy : a * b * (b⁻¹ * a⁻¹) = 1 := by
    calc
      a * b * (b⁻¹ * a⁻¹) = a * (b * b⁻¹) * a⁻¹ := by grind
      _ = a * 1 * a⁻¹ := by rw [Rat.mul_inv_cancel b hb]
      _ = a * a⁻¹ := by grind
      _ = 1 := Rat.mul_inv_cancel a ha
  have hprod : a * b ≠ 0 := rat_mul_ne_zero ha hb
  calc
    (a * b)⁻¹ = (a * b)⁻¹ * (a * b * (b⁻¹ * a⁻¹)) := by grind
    _ = ((a * b)⁻¹ * (a * b)) * (b⁻¹ * a⁻¹) := by grind
    _ = 1 * (b⁻¹ * a⁻¹) := by rw [Rat.inv_mul_cancel (a * b) hprod]
    _ = b⁻¹ * a⁻¹ := by grind

/-- One atom of a rational scalar law. -/
public structure ScalarAtom where
  /-- Atomic mass. -/
  weight : Rat
  /-- Sampled value. -/
  value : Rat

/-- Total mass of a scalar law. -/
public def scalarWeightSum : List ScalarAtom → Rat
  | [] => 0
  | a :: as => a.weight + scalarWeightSum as

/-- Finite-atomic expectation on a scalar law. -/
public def scalarExpect (f : ScalarAtom → Rat) : List ScalarAtom → Rat
  | [] => 0
  | a :: as => a.weight * f a + scalarExpect f as

/-- Mean of a scalar law. -/
public def scalarMean (law : List ScalarAtom) : Rat :=
  scalarExpect (fun a => a.value) law

/-- Second moment about the law's own mean. -/
public def scalarVariance (law : List ScalarAtom) : Rat :=
  scalarExpect (fun a =>
    (a.value - scalarMean law) * (a.value - scalarMean law)) law

/-- Expectation of a constant is the constant times the total mass. -/
private theorem scalarExpect_const (c : Rat) :
    ∀ law, scalarExpect (fun _ => c) law = c * scalarWeightSum law
  | [] => by simp [scalarExpect, scalarWeightSum]
  | a :: as => by
    simp [scalarExpect, scalarWeightSum, scalarExpect_const c as]
    grind

/-- Scalar expectation is additive. -/
private theorem scalarExpect_add (f g : ScalarAtom → Rat) :
    ∀ law, scalarExpect (fun a => f a + g a) law =
      scalarExpect f law + scalarExpect g law
  | [] => by
    simp [scalarExpect]
    grind
  | a :: as => by
    simp [scalarExpect, scalarExpect_add f g as]
    grind

/-- Scalar expectation respects subtraction. -/
private theorem scalarExpect_sub (f g : ScalarAtom → Rat) :
    ∀ law, scalarExpect (fun a => f a - g a) law =
      scalarExpect f law - scalarExpect g law
  | [] => by
    simp [scalarExpect]
    grind
  | a :: as => by
    simp [scalarExpect, scalarExpect_sub f g as]
    grind

/-- A constant factor leaves a scalar expectation. -/
private theorem scalarExpect_mul_left (c : Rat) (f : ScalarAtom → Rat) :
    ∀ law, scalarExpect (fun a => c * f a) law = c * scalarExpect f law
  | [] => by simp [scalarExpect]
  | a :: as => by
    simp [scalarExpect, scalarExpect_mul_left c f as]
    grind

/-- Equal scalar integrands have equal expectations. -/
private theorem scalarExpect_congr (f g : ScalarAtom → Rat) :
    ∀ law, (∀ a ∈ law, f a = g a) → scalarExpect f law = scalarExpect g law
  | [], _ => by simp [scalarExpect]
  | a :: as, h => by
    have hrest : ∀ b ∈ as, f b = g b :=
      fun b hb => h b (List.mem_cons.2 (Or.inr hb))
    simp [scalarExpect, h a (List.mem_cons.2 (Or.inl rfl)),
      scalarExpect_congr f g as hrest]

/-- On a probability law, the mean-centered variable has expectation zero. -/
public theorem scalarExpect_centered (law : List ScalarAtom)
    (hW : scalarWeightSum law = 1) :
    scalarExpect (fun a => a.value - scalarMean law) law = 0 := by
  unfold scalarMean
  rw [scalarExpect_sub (fun a => a.value)
      (fun _ => scalarExpect (fun a => a.value) law) law,
    scalarExpect_const (scalarExpect (fun a => a.value) law) law, hW]
  grind

/-- Expand `(z + d)²` inside a scalar expectation. -/
private theorem scalarExpect_expand_sq (mu d : Rat) (law : List ScalarAtom) :
    scalarExpect (fun a => ((a.value - mu) + d) * ((a.value - mu) + d)) law =
      scalarExpect (fun a => (a.value - mu) * (a.value - mu)) law +
        (d * d) * scalarWeightSum law +
        (2 * d) * scalarExpect (fun a => a.value - mu) law := by
  have hpt : ∀ a ∈ law,
      ((a.value - mu) + d) * ((a.value - mu) + d) =
        (a.value - mu) * (a.value - mu) + d * d +
          (2 * d) * (a.value - mu) := fun _ _ => by grind
  rw [scalarExpect_congr _ _ law hpt]
  rw [scalarExpect_add
    (fun a => (a.value - mu) * (a.value - mu) + d * d)
    (fun a => (2 * d) * (a.value - mu)) law]
  rw [scalarExpect_add
    (fun a => (a.value - mu) * (a.value - mu))
    (fun _ => d * d) law]
  rw [scalarExpect_const (d * d) law]
  rw [scalarExpect_mul_left (2 * d) (fun a => a.value - mu) law]

/-- One i.i.d. sample: a product mass and the drawn coordinates. -/
public structure IidSample where
  /-- Product of the coordinate masses. -/
  weight : Rat
  /-- Drawn coordinates, one per factor. -/
  coords : List Rat

/-- Sum of centered coordinates. -/
public def centeredSum (mu : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - mu) + centeredSum mu xs

/-- Sum of squared centered coordinates. -/
public def devSqSum (mu : Rat) : List Rat → Rat
  | [] => 0
  | x :: xs => (x - mu) * (x - mu) + devSqSum mu xs

/-- Finite-atomic expectation over i.i.d. samples. -/
public def iidExpect (f : IidSample → Rat) : List IidSample → Rat
  | [] => 0
  | s :: ss => s.weight * f s + iidExpect f ss

/-- Total mass of a list of i.i.d. samples. -/
private def iidWeightSum : List IidSample → Rat
  | [] => 0
  | s :: ss => s.weight + iidWeightSum ss

/-- Append one scalar atom in front of an existing sample. -/
private def extendSample (s : IidSample) (a : ScalarAtom) : IidSample where
  weight := s.weight * a.weight
  coords := a.value :: s.coords

/-- Independent extension of every sample by one scalar atom. -/
private def bindSpace (law : List ScalarAtom) : List IidSample → List IidSample
  | [] => []
  | s :: ss => law.map (fun a => extendSample s a) ++ bindSpace law ss

/-- The n-fold product of a scalar law. The empty product has mass one. -/
public def iidSpace : Nat → List ScalarAtom → List IidSample
  | 0, _ => [{ weight := 1, coords := [] }]
  | n + 1, law => bindSpace law (iidSpace n law)

/-- Expectation over an appended sample list adds. -/
private theorem iidExpect_append (f : IidSample → Rat) :
    ∀ xs ys, iidExpect f (xs ++ ys) = iidExpect f xs + iidExpect f ys
  | [], ys => by
    simp [iidExpect]
    grind
  | x :: xs, ys => by
    simp [iidExpect, iidExpect_append f xs ys]
    grind

/-- Mass over an appended sample list adds. -/
private theorem iidWeightSum_append :
    ∀ xs ys, iidWeightSum (xs ++ ys) = iidWeightSum xs + iidWeightSum ys
  | [], ys => by
    simp [iidWeightSum]
    grind
  | x :: xs, ys => by
    simp [iidWeightSum, iidWeightSum_append xs ys]
    grind

/-- Extending one sample multiplies its mass by the scalar law's mass. -/
private theorem weight_extend (s : IidSample) :
    ∀ law, iidWeightSum (law.map fun a => extendSample s a) =
      s.weight * scalarWeightSum law
  | [] => by simp [iidWeightSum, scalarWeightSum]
  | a :: as => by
    simp only [List.map_cons, iidWeightSum, scalarWeightSum]
    rw [weight_extend s as]
    simp [extendSample]
    grind

/-- The product mass is the product of the masses. -/
private theorem weight_bindSpace (law : List ScalarAtom) :
    ∀ ss, iidWeightSum (bindSpace law ss) = iidWeightSum ss * scalarWeightSum law
  | [] => by simp [bindSpace, iidWeightSum]
  | s :: ss => by
    simp [bindSpace, iidWeightSum]
    rw [iidWeightSum_append, weight_extend s law, weight_bindSpace law ss]
    grind

/-- A probability law gives a product of mass one at every length. -/
private theorem iidWeightSum_space (law : List ScalarAtom)
    (hW : scalarWeightSum law = 1) :
    ∀ n, iidWeightSum (iidSpace n law) = 1
  | 0 => by
    simp [iidSpace, iidWeightSum]
    grind
  | n + 1 => by
    rw [show iidSpace (n + 1) law = bindSpace law (iidSpace n law) from rfl]
    rw [weight_bindSpace law (iidSpace n law), iidWeightSum_space law hW n, hW]
    grind

/-- Expectation of one sample's extensions factors out its mass. -/
private theorem expect_extend (s : IidSample) (f : IidSample → Rat) :
    ∀ law, iidExpect f (law.map fun a => extendSample s a) =
      s.weight * scalarExpect (fun a => f (extendSample s a)) law
  | [] => by simp [iidExpect, scalarExpect]
  | a :: as => by
    simp only [List.map_cons, iidExpect, scalarExpect]
    rw [expect_extend s f as]
    simp [extendSample]
    grind

/-- Expectation after an independent extension is the iterated expectation. -/
private theorem expect_bindSpace (f : IidSample → Rat) (law : List ScalarAtom) :
    ∀ ss, iidExpect f (bindSpace law ss) =
      iidExpect (fun s => scalarExpect (fun a => f (extendSample s a)) law) ss
  | [] => by simp [bindSpace, iidExpect]
  | s :: ss => by
    simp [bindSpace, iidExpect]
    rw [iidExpect_append f (law.map fun a => extendSample s a) (bindSpace law ss),
      expect_extend s f law, expect_bindSpace f law ss]

/-- Expectation over samples is additive. -/
private theorem iidExpect_add (f g : IidSample → Rat) :
    ∀ ss, iidExpect (fun s => f s + g s) ss = iidExpect f ss + iidExpect g ss
  | [] => by
    simp [iidExpect]
    grind
  | s :: ss => by
    simp [iidExpect, iidExpect_add f g ss]
    grind

/-- A constant factor leaves a sample expectation. -/
private theorem iidExpect_mul_left (c : Rat) (f : IidSample → Rat) :
    ∀ ss, iidExpect (fun s => c * f s) ss = c * iidExpect f ss
  | [] => by simp [iidExpect]
  | s :: ss => by
    simp [iidExpect, iidExpect_mul_left c f ss]
    grind

/-- Expectation of a constant is the constant times the sample mass. -/
private theorem iidExpect_const (c : Rat) :
    ∀ ss, iidExpect (fun _ => c) ss = c * iidWeightSum ss
  | [] => by simp [iidExpect, iidWeightSum]
  | s :: ss => by
    simp [iidExpect, iidWeightSum, iidExpect_const c ss]
    grind

/-- Equal sample integrands have equal expectations. -/
private theorem iidExpect_congr (f g : IidSample → Rat) :
    ∀ ss, (∀ s ∈ ss, f s = g s) → iidExpect f ss = iidExpect g ss
  | [], _ => by simp [iidExpect]
  | s :: ss, h => by
    have hrest : ∀ t ∈ ss, f t = g t :=
      fun t ht => h t (List.mem_cons.2 (Or.inr ht))
    simp [iidExpect, h s (List.mem_cons.2 (Or.inl rfl)), iidExpect_congr f g ss hrest]

/-- Scaling a sample integrand by a constant scales the square. -/
private theorem iidExpect_sq_scale (ss : List IidSample) (f : IidSample → Rat) (c : Rat) :
    iidExpect (fun s => (f s * c) * (f s * c)) ss =
      iidExpect (fun s => f s * f s) ss * (c * c) := by
  have hpt : ∀ s ∈ ss, (f s * c) * (f s * c) = (c * c) * (f s * f s) :=
    fun _ _ => by grind
  rw [iidExpect_congr _ _ ss hpt, iidExpect_mul_left (c * c) (fun s => f s * f s) ss]
  grind

/-- For i.i.d. finite atoms of total mass one,
`E[(∑ (Yᵢ − μ))²] = N σ²`. Independence kills the cross term.
This is not a tail bound. -/
public theorem iid_centeredSum_second (law : List ScalarAtom)
    (hW : scalarWeightSum law = 1) :
    ∀ n, iidExpect (fun s =>
      centeredSum (scalarMean law) s.coords * centeredSum (scalarMean law) s.coords)
        (iidSpace n law) = (n : Rat) * scalarVariance law := by
  intro n
  induction n with
  | zero =>
    simp [iidSpace, iidExpect, centeredSum]
    grind
  | succ n ih =>
    let mu := scalarMean law
    have hE0 : scalarExpect (fun a => a.value - mu) law = 0 := by
      simpa [mu] using scalarExpect_centered law hW
    have hvar : scalarExpect (fun a => (a.value - mu) * (a.value - mu)) law =
        scalarVariance law := by simp [scalarVariance, mu]
    have hWspace : iidWeightSum (iidSpace n law) = 1 := iidWeightSum_space law hW n
    have hrec : ∀ s : IidSample,
        scalarExpect (fun a =>
          centeredSum mu (extendSample s a).coords *
            centeredSum mu (extendSample s a).coords) law =
          scalarVariance law +
            centeredSum mu s.coords * centeredSum mu s.coords := by
      intro s
      have hsq := scalarExpect_expand_sq mu (centeredSum mu s.coords) law
      have hpt : ∀ a ∈ law,
          centeredSum mu (extendSample s a).coords *
              centeredSum mu (extendSample s a).coords =
            ((a.value - mu) + centeredSum mu s.coords) *
              ((a.value - mu) + centeredSum mu s.coords) := by
        intro a _
        simp [extendSample, centeredSum]
      rw [scalarExpect_congr _ _ law hpt, hsq, hE0, hW, hvar]
      grind
    have hbind := expect_bindSpace
      (fun s => centeredSum mu s.coords * centeredSum mu s.coords) law (iidSpace n law)
    rw [show iidSpace (n + 1) law = bindSpace law (iidSpace n law) from rfl, hbind]
    have hfun := iidExpect_congr
      (fun s => scalarExpect (fun a =>
        centeredSum mu (extendSample s a).coords *
          centeredSum mu (extendSample s a).coords) law)
      (fun s => scalarVariance law +
        centeredSum mu s.coords * centeredSum mu s.coords)
      (iidSpace n law) fun s _ => hrec s
    rw [hfun]
    rw [iidExpect_add (fun _ => scalarVariance law)
      (fun s => centeredSum mu s.coords * centeredSum mu s.coords) (iidSpace n law)]
    rw [iidExpect_const (scalarVariance law) (iidSpace n law), hWspace]
    have ih' : iidExpect (fun s =>
        centeredSum mu s.coords * centeredSum mu s.coords) (iidSpace n law) =
        (n : Rat) * scalarVariance law := by simpa [mu] using ih
    rw [ih']
    grind

/-- For the same product, `E[∑ (Yᵢ − μ)²] = N σ²`.
Each coordinate uses only its own marginal; this is not `E‖p − p'‖²`. -/
public theorem iid_devSqSum_second (law : List ScalarAtom)
    (hW : scalarWeightSum law = 1) :
    ∀ n, iidExpect (fun s => devSqSum (scalarMean law) s.coords) (iidSpace n law) =
      (n : Rat) * scalarVariance law := by
  intro n
  induction n with
  | zero =>
    simp [iidSpace, iidExpect, devSqSum]
    grind
  | succ n ih =>
    let mu := scalarMean law
    have hvar : scalarExpect (fun a => (a.value - mu) * (a.value - mu)) law =
        scalarVariance law := by simp [scalarVariance, mu]
    have hWspace : iidWeightSum (iidSpace n law) = 1 := iidWeightSum_space law hW n
    have hrec : ∀ s : IidSample,
        scalarExpect (fun a => devSqSum mu (extendSample s a).coords) law =
          scalarVariance law + devSqSum mu s.coords := by
      intro s
      have hpt : ∀ a ∈ law,
          devSqSum mu (extendSample s a).coords =
            (a.value - mu) * (a.value - mu) + devSqSum mu s.coords := by
        intro a _
        simp [extendSample, devSqSum]
      rw [scalarExpect_congr _ _ law hpt]
      rw [scalarExpect_add (fun a => (a.value - mu) * (a.value - mu))
        (fun _ => devSqSum mu s.coords) law]
      rw [scalarExpect_const (devSqSum mu s.coords) law, hW, hvar]
      grind
    have hbind := expect_bindSpace
      (fun s => devSqSum mu s.coords) law (iidSpace n law)
    rw [show iidSpace (n + 1) law = bindSpace law (iidSpace n law) from rfl, hbind]
    have hfun := iidExpect_congr
      (fun s => scalarExpect (fun a => devSqSum mu (extendSample s a).coords) law)
      (fun s => scalarVariance law + devSqSum mu s.coords)
      (iidSpace n law) fun s _ => hrec s
    rw [hfun]
    rw [iidExpect_add (fun _ => scalarVariance law) (fun s => devSqSum mu s.coords)
      (iidSpace n law)]
    rw [iidExpect_const (scalarVariance law) (iidSpace n law), hWspace]
    have ih' : iidExpect (fun s => devSqSum mu s.coords) (iidSpace n law) =
        (n : Rat) * scalarVariance law := by simpa [mu] using ih
    rw [ih']
    grind

/-- `(N σ²) / N² = σ² / N`. -/
private theorem nat_var_over_n (n : Nat) (v : Rat) (hn : 0 < n) :
    ((n : Rat) * v) * ((n : Rat)⁻¹ * (n : Rat)⁻¹) = v / (n : Rat) := by
  have hN := natCast_ne_zero hn
  have hcancel : ((n : Rat) * v) * (n : Rat)⁻¹ = v := by
    calc
      ((n : Rat) * v) * (n : Rat)⁻¹ = v * ((n : Rat) * (n : Rat)⁻¹) := by grind
      _ = v * 1 := by rw [Rat.mul_inv_cancel (n : Rat) hN]
      _ = v := by grind
  calc
    ((n : Rat) * v) * ((n : Rat)⁻¹ * (n : Rat)⁻¹)
        = (((n : Rat) * v) * (n : Rat)⁻¹) * (n : Rat)⁻¹ := by grind
    _ = v * (n : Rat)⁻¹ := by rw [hcancel]
    _ = v / (n : Rat) := by rw [Rat.div_def]

/-- `(N σ²) / (N μ)² = σ² / (N μ²)`. -/
private theorem nat_var_over_mean (n : Nat) (v mu : Rat) (hn : 0 < n) (hmu : mu ≠ 0) :
    ((n : Rat) * v) * (((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹)) =
      v / ((n : Rat) * mu * mu) := by
  have hN := natCast_ne_zero hn
  have hcancel : ((n : Rat) * v) * (n : Rat)⁻¹ = v := by
    calc
      ((n : Rat) * v) * (n : Rat)⁻¹ = v * ((n : Rat) * (n : Rat)⁻¹) := by grind
      _ = v * 1 := by rw [Rat.mul_inv_cancel (n : Rat) hN]
      _ = v := by grind
  have hden : ((n : Rat) * mu * mu)⁻¹ = (n : Rat)⁻¹ * (mu⁻¹ * mu⁻¹) := by
    have hmuN : (n : Rat) * mu ≠ 0 := rat_mul_ne_zero hN hmu
    calc
      ((n : Rat) * mu * mu)⁻¹ = mu⁻¹ * ((n : Rat) * mu)⁻¹ := by
        rw [rat_inv_mul hmuN hmu]
      _ = mu⁻¹ * (mu⁻¹ * (n : Rat)⁻¹) := by rw [rat_inv_mul hN hmu]
      _ = (n : Rat)⁻¹ * (mu⁻¹ * mu⁻¹) := by grind
  calc
    ((n : Rat) * v) * (((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹))
        = (((n : Rat) * v) * (n : Rat)⁻¹) * ((n : Rat)⁻¹ * (mu⁻¹ * mu⁻¹)) := by grind
    _ = v * ((n : Rat)⁻¹ * (mu⁻¹ * mu⁻¹)) := by rw [hcancel]
    _ = v * ((n : Rat) * mu * mu)⁻¹ := by rw [← hden]
    _ = v / ((n : Rat) * mu * mu) := by rw [Rat.div_def]

/-- Finite i.i.d. atoms satisfy `E[(μ̂ − μ)²] = σ² / N`.
`μ̂` is the coordinate average. Nonnegativity is not used.
The constant-8 tail and Lemma 6 are not conclusions of this identity. -/
public theorem iid_sample_mean_variance (law : List ScalarAtom) (n : Nat)
    (hn : 0 < n) (hW : scalarWeightSum law = 1) :
    iidExpect (fun s =>
      (centeredSum (scalarMean law) s.coords / (n : Rat)) *
        (centeredSum (scalarMean law) s.coords / (n : Rat))) (iidSpace n law) =
      scalarVariance law / (n : Rat) := by
  have hscale := iidExpect_sq_scale (iidSpace n law)
    (fun s => centeredSum (scalarMean law) s.coords) (n : Rat)⁻¹
  have hpt : ∀ s ∈ iidSpace n law,
      (centeredSum (scalarMean law) s.coords / (n : Rat)) *
          (centeredSum (scalarMean law) s.coords / (n : Rat)) =
        (centeredSum (scalarMean law) s.coords * (n : Rat)⁻¹) *
          (centeredSum (scalarMean law) s.coords * (n : Rat)⁻¹) := by
    intro s _
    rw [Rat.div_def]
  rw [iidExpect_congr _ _ (iidSpace n law) hpt, hscale, iid_centeredSum_second law hW n]
  exact nat_var_over_n n (scalarVariance law) hn

/-- Finite i.i.d. atoms satisfy `E‖a − u‖² = σ² / (N μ²)`,
where `aᵢ = Yᵢ / (N μ)` and `u` is the uniform vector `1/N`.
The factor is an identity for this product, not an input to Markov. -/
public theorem iid_anchor_second_moment (law : List ScalarAtom) (n : Nat)
    (hn : 0 < n) (hW : scalarWeightSum law = 1) (hmu : scalarMean law ≠ 0) :
    iidExpect (fun s =>
      devSqSum (scalarMean law) s.coords /
        (((n : Rat) * scalarMean law) * ((n : Rat) * scalarMean law)))
        (iidSpace n law) =
      scalarVariance law / ((n : Rat) * scalarMean law * scalarMean law) := by
  let mu := scalarMean law
  have hN := natCast_ne_zero hn
  have hinv : (((n : Rat) * mu) * ((n : Rat) * mu))⁻¹ =
      ((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹) := by
    have hmuN : (n : Rat) * mu ≠ 0 := rat_mul_ne_zero hN hmu
    calc
      (((n : Rat) * mu) * ((n : Rat) * mu))⁻¹ =
          ((n : Rat) * mu)⁻¹ * ((n : Rat) * mu)⁻¹ := by
        rw [rat_inv_mul hmuN hmuN]
      _ = ((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹) := by
        rw [rat_inv_mul hN hmu]
        grind
  have hpt : ∀ s ∈ iidSpace n law,
      devSqSum mu s.coords / (((n : Rat) * mu) * ((n : Rat) * mu)) =
        (((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹)) * devSqSum mu s.coords := by
    intro s _
    rw [Rat.div_def, hinv]
    grind
  rw [iidExpect_congr _ _ (iidSpace n law) hpt]
  rw [iidExpect_mul_left (((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹))
    (fun s => devSqSum mu s.coords) (iidSpace n law)]
  rw [iid_devSqSum_second law hW n]
  have hnorm := nat_var_over_mean n (scalarVariance law) mu hn hmu
  calc
    (((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹)) * ((n : Rat) * scalarVariance law)
        = ((n : Rat) * scalarVariance law) *
            (((n : Rat)⁻¹ * mu⁻¹) * ((n : Rat)⁻¹ * mu⁻¹)) := by grind
    _ = scalarVariance law / ((n : Rat) * mu * mu) := hnorm

/-- The two second-moment identities give the same budget
`c = σ² / (N μ²)`. The first coordinate is `E[((μ̂ − μ)/μ)²]`;
the second is `E‖a − u‖²`. `iid_centered_constant8_tail` supplies this `c`
to the finite-atomic tail. Lemma 6 is not restated. -/
public theorem iid_shift_anchor_budget (law : List ScalarAtom) (n : Nat)
    (hn : 0 < n) (hW : scalarWeightSum law = 1) (hmu : scalarMean law ≠ 0) :
    let c := scalarVariance law / ((n : Rat) * scalarMean law * scalarMean law)
    iidExpect (fun s =>
      (centeredSum (scalarMean law) s.coords / ((n : Rat) * scalarMean law)) *
        (centeredSum (scalarMean law) s.coords / ((n : Rat) * scalarMean law)))
        (iidSpace n law) = c ∧
      iidExpect (fun s =>
        devSqSum (scalarMean law) s.coords /
          (((n : Rat) * scalarMean law) * ((n : Rat) * scalarMean law)))
          (iidSpace n law) = c := by
  let mu := scalarMean law
  let c := scalarVariance law / ((n : Rat) * mu * mu)
  refine ⟨?_, ?_⟩
  · have hscale := iidExpect_sq_scale (iidSpace n law)
      (fun s => centeredSum mu s.coords) ((n : Rat)⁻¹ * mu⁻¹)
    have hpt : ∀ s ∈ iidSpace n law,
        (centeredSum mu s.coords / ((n : Rat) * mu)) *
            (centeredSum mu s.coords / ((n : Rat) * mu)) =
          (centeredSum mu s.coords * ((n : Rat)⁻¹ * mu⁻¹)) *
            (centeredSum mu s.coords * ((n : Rat)⁻¹ * mu⁻¹)) := by
      intro s _
      rw [Rat.div_def, rat_inv_mul (natCast_ne_zero hn) hmu]
      grind
    have hsum : iidExpect (fun s =>
        centeredSum mu s.coords * centeredSum mu s.coords) (iidSpace n law) =
        (n : Rat) * scalarVariance law := by
      simpa [mu] using iid_centeredSum_second law hW n
    rw [iidExpect_congr _ _ (iidSpace n law) hpt, hscale, hsum]
    simpa [mu, c] using nat_var_over_mean n (scalarVariance law) mu hn hmu
  · simpa [mu, c] using iid_anchor_second_moment law n hn hW hmu

/-- Scaling passes through a coordinate sum. -/
private theorem listSum_smul (c : Rat) :
    ∀ xs, listSum (smulList c xs) = c * listSum xs
  | [] => by simp [listSum, smulList]
  | x :: xs => by
    simp [listSum, smulList, listSum_smul c xs]
    grind

/-- Nonnegative scaling preserves nonnegative coordinates. -/
private theorem smulList_nonneg (c : Rat) (hc : 0 ≤ c) :
    ∀ xs, (∀ x ∈ xs, 0 ≤ x) → ∀ y ∈ smulList c xs, 0 ≤ y
  | [], _, y, hy => by simp [smulList] at hy
  | x :: xs, h, y, hy => by
    simp [smulList] at hy
    rcases hy with heq | hy
    · rw [heq]
      exact rat_mul_nonneg hc (h x (List.mem_cons.2 (Or.inl rfl)))
    · exact smulList_nonneg c hc xs
        (fun z hz => h z (List.mem_cons.2 (Or.inr hz))) y hy

/-- A centered sum is the raw sum minus the mean times the length. -/
private theorem centeredSum_eq (mu : Rat) :
    ∀ xs, centeredSum mu xs = listSum xs - mu * (xs.length : Rat)
  | [] => by
    simp [centeredSum, listSum]
    grind
  | x :: xs => by
    simp [centeredSum, listSum, List.length_cons, centeredSum_eq mu xs]
    grind

/-- Membership in an append follows from membership in either piece. -/
private theorem mem_append_prop {α : Type} {p : α → Prop} :
    ∀ (xs ys : List α), (∀ x ∈ xs, p x) → (∀ y ∈ ys, p y) →
      ∀ (z : α), z ∈ xs ++ ys → p z
  | [], _, _, hy, z, hz => hy z hz
  | x :: xs, ys, hx, hy, z, hz => by
    rw [List.cons_append] at hz
    rcases List.mem_cons.1 hz with heq | hz
    · rw [heq]
      exact hx x (List.mem_cons.2 (Or.inl rfl))
    · exact mem_append_prop xs ys
        (fun a ha => hx a (List.mem_cons.2 (Or.inr ha))) hy z hz

/-- Extending a nonnegative sample by a nonnegative atom stays nonnegative. -/
private theorem map_extend_nonneg (s : IidSample)
    (hs : ∀ x ∈ s.coords, 0 ≤ x) :
    ∀ (law : List ScalarAtom), (∀ a ∈ law, 0 ≤ a.value) →
      ∀ t ∈ law.map (fun a => extendSample s a), ∀ x ∈ t.coords, 0 ≤ x
  | [], _, t, ht => by simp [List.map_nil] at ht
  | a :: law, hnn, t, ht => by
    simp only [List.map_cons] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · intro x hx
      simp [extendSample] at hx
      rcases hx with heq | hx
      · rw [heq]
        exact hnn a (List.mem_cons.2 (Or.inl rfl))
      · exact hs x hx
    · exact map_extend_nonneg s hs law
        (fun b hb => hnn b (List.mem_cons.2 (Or.inr hb))) t ht

/-- Every coordinate in an independent extension stays nonnegative. -/
private theorem bind_coords_nonneg (law : List ScalarAtom)
    (hnn : ∀ a ∈ law, 0 ≤ a.value) :
    ∀ ss, (∀ s ∈ ss, ∀ x ∈ s.coords, 0 ≤ x) →
      ∀ t ∈ bindSpace law ss, ∀ x ∈ t.coords, 0 ≤ x
  | [], _, t, ht => by simp [bindSpace] at ht
  | s :: ss, hs, t, ht => by
    have ht' : t ∈ law.map (fun a => extendSample s a) ++ bindSpace law ss := by
      simpa [bindSpace] using ht
    exact mem_append_prop _ _
      (map_extend_nonneg s (hs s (List.mem_cons.2 (Or.inl rfl))) law hnn)
      (bind_coords_nonneg law hnn ss
        (fun u hu => hs u (List.mem_cons.2 (Or.inr hu)))) t ht'

/-- Coordinates drawn from a nonnegative law are nonnegative. -/
private theorem coords_nonneg (law : List ScalarAtom)
    (hnn : ∀ a ∈ law, 0 ≤ a.value) :
    ∀ n, ∀ s ∈ iidSpace n law, ∀ x ∈ s.coords, 0 ≤ x
  | 0, s, hs => by
    intro x hx
    have hs' : s ∈ [{ weight := 1, coords := [] }] := by simpa [iidSpace] using hs
    rcases List.mem_cons.1 hs' with rfl | hs'
    · simp at hx
    · simp at hs'
  | n + 1, s, hs => by
    exact bind_coords_nonneg law hnn (iidSpace n law) (coords_nonneg law hnn n) s
      (by simpa [iidSpace] using hs)

/-- Extending a sample increases the coordinate count by one. -/
private theorem map_extend_length (s : IidSample) :
    ∀ (law : List ScalarAtom), ∀ t ∈ law.map (fun a => extendSample s a),
      t.coords.length = s.coords.length + 1
  | [], t, ht => by simp [List.map_nil] at ht
  | a :: law, t, ht => by
    simp only [List.map_cons] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [extendSample, List.length_cons]
    · exact map_extend_length s law t ht

/-- Independent extension preserves the common coordinate count. -/
private theorem bind_length (n : Nat) (law : List ScalarAtom) :
    ∀ ss, (∀ s ∈ ss, s.coords.length = n) →
      ∀ t ∈ bindSpace law ss, t.coords.length = n + 1
  | [], _, t, ht => by simp [bindSpace] at ht
  | s :: ss, hs, t, ht => by
    have ht' : t ∈ law.map (fun a => extendSample s a) ++ bindSpace law ss := by
      simpa [bindSpace] using ht
    exact mem_append_prop (p := fun u => u.coords.length = n + 1) _ _
      (fun u hu => by
        have hlen := map_extend_length s law u hu
        rwa [hs s (List.mem_cons.2 (Or.inl rfl))] at hlen)
      (bind_length n law ss
        (fun u hu => hs u (List.mem_cons.2 (Or.inr hu)))) t ht'

/-- Every sample in the n-fold product has n coordinates. -/
private theorem coords_length (law : List ScalarAtom) :
    ∀ n, ∀ s ∈ iidSpace n law, s.coords.length = n
  | 0, s, hs => by
    have hs' : s ∈ [{ weight := 1, coords := [] }] := by simpa [iidSpace] using hs
    rcases List.mem_cons.1 hs' with rfl | hs'
    · rfl
    · simp at hs'
  | n + 1, s, hs =>
    bind_length n law (iidSpace n law) (coords_length law n) s
      (by simpa [iidSpace] using hs)

/-- A nonnegative mass stays nonnegative after independent extension. -/
private theorem map_extend_weight (s : IidSample) (hs : 0 ≤ s.weight) :
    ∀ (law : List ScalarAtom), (∀ a ∈ law, 0 ≤ a.weight) →
      ∀ t ∈ law.map (fun a => extendSample s a), 0 ≤ t.weight
  | [], _, t, ht => by simp [List.map_nil] at ht
  | a :: law, hw, t, ht => by
    simp only [List.map_cons] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [extendSample]
      exact rat_mul_nonneg hs (hw a (List.mem_cons.2 (Or.inl rfl)))
    · exact map_extend_weight s hs law
        (fun b hb => hw b (List.mem_cons.2 (Or.inr hb))) t ht

/-- Product masses are nonnegative when every atom mass is. -/
private theorem bind_weight_nonneg (law : List ScalarAtom)
    (hw : ∀ a ∈ law, 0 ≤ a.weight) :
    ∀ ss, (∀ s ∈ ss, 0 ≤ s.weight) → ∀ t ∈ bindSpace law ss, 0 ≤ t.weight
  | [], _, t, ht => by simp [bindSpace] at ht
  | s :: ss, hs, t, ht => by
    have ht' : t ∈ law.map (fun a => extendSample s a) ++ bindSpace law ss := by
      simpa [bindSpace] using ht
    exact mem_append_prop _ _
      (map_extend_weight s (hs s (List.mem_cons.2 (Or.inl rfl))) law hw)
      (bind_weight_nonneg law hw ss
        (fun u hu => hs u (List.mem_cons.2 (Or.inr hu)))) t ht'

/-- Samples in the product have nonnegative mass. -/
private theorem sample_weight_nonneg (law : List ScalarAtom)
    (hw : ∀ a ∈ law, 0 ≤ a.weight) :
    ∀ n, ∀ s ∈ iidSpace n law, 0 ≤ s.weight
  | 0, s, hs => by
    have hs' : s ∈ [{ weight := 1, coords := [] }] := by simpa [iidSpace] using hs
    rcases List.mem_cons.1 hs' with rfl | hs'
    · decide
    · simp at hs'
  | n + 1, s, hs =>
    bind_weight_nonneg law hw (iidSpace n law)
      (sample_weight_nonneg law hw n) s (by simpa [iidSpace] using hs)

/-- A pointwise inequality passes inside a nonnegative sample expectation. -/
private theorem iidExpect_le {f g : IidSample → Rat} :
    ∀ ss, (∀ s ∈ ss, 0 ≤ s.weight ∧ f s ≤ g s) →
      iidExpect f ss ≤ iidExpect g ss
  | [], _ => by simp [iidExpect]
  | s :: ss, h => by
    have hs := h s (List.mem_cons.2 (Or.inl rfl))
    simp [iidExpect]
    exact rat_add_le_add (rat_mul_le_mul_left hs.1 hs.2)
      (iidExpect_le ss (fun t ht => h t (List.mem_cons.2 (Or.inr ht))))

/-- Squared distance from normalized weights to their mean-scaled copy.
The value is the actual squared distance when the coordinate sum is positive.
It is zero when that sum is not positive, where normalization is undefined. -/
public def normalizedShiftSq (mu : Rat) (n : Nat) (xs : List Rat) : Rat :=
  if 0 < listSum xs then
    sumSq (vsub (smulList (listSum xs)⁻¹ xs)
      (smulList (listSum xs / ((n : Rat) * mu)) (smulList (listSum xs)⁻¹ xs)))
  else
    0

/-- Under coordinatewise nonnegativity and the right length,
`‖p − a‖² ≤ ((μ̂ − μ)/μ)²` whenever the sum is positive, and `0` otherwise.
This is only the deterministic comparison inside one sample. -/
private theorem normalizedShiftSq_le (mu : Rat) (n : Nat) (xs : List Rat)
    (hn : 0 < n) (hmu : mu ≠ 0) (hlen : xs.length = n)
    (hnn : ∀ x ∈ xs, 0 ≤ x) :
    normalizedShiftSq mu n xs ≤
      (centeredSum mu xs / ((n : Rat) * mu)) *
        (centeredSum mu xs / ((n : Rat) * mu)) := by
  by_cases hS : 0 < listSum xs
  · let p := smulList (listSum xs)⁻¹ xs
    let c := listSum xs / ((n : Rat) * mu)
    have hpnn : ∀ y ∈ p, 0 ≤ y :=
      smulList_nonneg _ (rat_inv_nonneg hS) xs hnn
    have hpsum : listSum p = 1 := by
      have hsmul : listSum p = (listSum xs)⁻¹ * listSum xs := by
        simpa [p] using listSum_smul (listSum xs)⁻¹ xs
      rw [hsmul, Rat.inv_mul_cancel (listSum xs) (Ne.symm (Rat.ne_of_lt hS))]
    have hsq := sqDist_scaled_le_shift c p hpnn hpsum
    have hdef : normalizedShiftSq mu n xs = sumSq (vsub p (smulList c p)) := by
      unfold normalizedShiftSq
      rw [ite_eq_left hS]
    have hmean : (1 - c) * (1 - c) =
        (centeredSum mu xs / ((n : Rat) * mu)) *
          (centeredSum mu xs / ((n : Rat) * mu)) := by
      have hhat : c = (listSum xs / (n : Rat)) / mu := by
        simp [c, Rat.div_def, rat_inv_mul (natCast_ne_zero hn) hmu]
        grind
      rw [hhat, meanShift_sq (listSum xs / (n : Rat)) mu hmu]
      have hcent : centeredSum mu xs = listSum xs - mu * (n : Rat) := by
        rw [centeredSum_eq mu xs, hlen]
      have hquot : (listSum xs / (n : Rat) - mu) / mu =
          centeredSum mu xs / ((n : Rat) * mu) := by
        rw [hcent]
        have hN := natCast_ne_zero hn
        calc
          (listSum xs / (n : Rat) - mu) / mu
              = (listSum xs * (n : Rat)⁻¹ - mu) * mu⁻¹ := by
                rw [Rat.div_def, Rat.div_def]
          _ = listSum xs * (n : Rat)⁻¹ * mu⁻¹ - mu * mu⁻¹ := by grind
          _ = listSum xs * (n : Rat)⁻¹ * mu⁻¹ - 1 := by
                rw [Rat.mul_inv_cancel mu hmu]
          _ = listSum xs * ((n : Rat)⁻¹ * mu⁻¹) - (n : Rat) * (n : Rat)⁻¹ := by
                rw [← Rat.mul_inv_cancel (n : Rat) hN]
                grind
          _ = (listSum xs - mu * (n : Rat)) * ((n : Rat)⁻¹ * mu⁻¹) := by grind
          _ = (listSum xs - mu * (n : Rat)) / ((n : Rat) * mu) := by
                rw [Rat.div_def, rat_inv_mul hN hmu]
                grind
      rw [hquot]
    rw [hdef, ← hmean]
    exact hsq
  · unfold normalizedShiftSq
    rw [ite_eq_right hS]
    exact rat_sq_nonneg (centeredSum mu xs / ((n : Rat) * mu))

/-- For a finite i.i.d. product with nonnegative values and masses,
`E‖p − a‖² ≤ σ²/(Nμ²)`. The left side is zero on samples whose coordinate
sum is not positive. This uses the deterministic scaling bound and the
second-moment budget; it does not prove the cross term, the tail, or Lemma 6. -/
public theorem iid_normalized_shift_le (law : List ScalarAtom) (n : Nat)
    (hn : 0 < n) (hW : scalarWeightSum law = 1) (hmu : scalarMean law ≠ 0)
    (hval : ∀ a ∈ law, 0 ≤ a.value) (hw : ∀ a ∈ law, 0 ≤ a.weight) :
    iidExpect (fun s => normalizedShiftSq (scalarMean law) n s.coords)
        (iidSpace n law) ≤
      scalarVariance law / ((n : Rat) * scalarMean law * scalarMean law) := by
  let mu := scalarMean law
  have hpoint : ∀ s ∈ iidSpace n law, 0 ≤ s.weight ∧
      normalizedShiftSq mu n s.coords ≤
        (centeredSum mu s.coords / ((n : Rat) * mu)) *
          (centeredSum mu s.coords / ((n : Rat) * mu)) := by
    intro s hs
    exact ⟨sample_weight_nonneg law hw n s hs,
      normalizedShiftSq_le mu n s.coords hn hmu (coords_length law n s hs)
        (coords_nonneg law hval n s hs)⟩
  have hle := iidExpect_le (iidSpace n law) hpoint
  have hbudget : iidExpect (fun s =>
      (centeredSum mu s.coords / ((n : Rat) * mu)) *
        (centeredSum mu s.coords / ((n : Rat) * mu))) (iidSpace n law) =
      scalarVariance law / ((n : Rat) * mu * mu) := by
    simpa [mu] using (iid_shift_anchor_budget law n hn hW hmu).1
  rw [← hbudget]
  exact hle

/-- The coordinate at `k`, or zero past the end. -/
private def nthCoord : Nat → List Rat → Rat
  | _, [] => 0
  | 0, x :: _ => x
  | k + 1, _ :: xs => nthCoord k xs

/-- Drop the first coordinate. -/
private def tailRat : List Rat → List Rat
  | [] => []
  | _ :: xs => xs

/-- A constant list of length `n`. -/
private def replicateRat : Nat → Rat → List Rat
  | 0, _ => []
  | n + 1, c => c :: replicateRat n c

/-- Constant lists have the requested length. -/
private theorem replicateRat_length (c : Rat) : ∀ n, (replicateRat n c).length = n
  | 0 => by simp [replicateRat]
  | n + 1 => by simp [replicateRat, List.length_cons, replicateRat_length c n]

/-- The sum of a constant list is length times the constant. -/
private theorem listSum_replicate (c : Rat) : ∀ n, listSum (replicateRat n c) = (n : Rat) * c
  | 0 => by simp [replicateRat, listSum]
  | n + 1 => by
    simp [replicateRat, listSum, listSum_replicate c n]
    grind

/-- Scalar multiplication preserves length. -/
private theorem smulList_length (c : Rat) : ∀ xs, (smulList c xs).length = xs.length
  | [] => by simp [smulList]
  | x :: xs => by simp [smulList, List.length_cons, smulList_length c xs]

/-- A list sum splits into its head and its tail. -/
private theorem listSum_head_tail : ∀ xs, listSum xs = nthCoord 0 xs + listSum (tailRat xs)
  | [] => by
    simp [listSum, nthCoord, tailRat]
    grind
  | x :: xs => by simp [listSum, nthCoord, tailRat]

/-- Dropping one coordinate shifts later indices by one. -/
private theorem nthCoord_tail : ∀ k xs, nthCoord k (tailRat xs) = nthCoord (k + 1) xs
  | 0, [] => by simp [tailRat, nthCoord]
  | 0, x :: xs => by simp [tailRat, nthCoord]
  | k + 1, [] => by simp [tailRat, nthCoord]
  | k + 1, x :: xs => by simp [tailRat, nthCoord]

/-- A tail of a list of length `n + 1` has length `n`. -/
private theorem tailRat_length : ∀ xs n, xs.length = n + 1 → (tailRat xs).length = n
  | [], n, h => by simp [List.length] at h
  | x :: xs, n, h => by
    simp [List.length_cons] at h
    exact h

/-- The dot product splits into the first coordinates and the tails. -/
private theorem dot_head_tail : ∀ xs ys,
    dot xs ys = nthCoord 0 xs * nthCoord 0 ys + dot (tailRat xs) (tailRat ys)
  | [], [] => by
    simp [dot, nthCoord, tailRat]
    grind
  | x :: xs, y :: ys => by simp [dot, nthCoord, tailRat]
  | [], y :: ys => by
    have hdot : ∀ zs, dot [] zs = 0 := by
      intro zs
      cases zs with
      | nil => simp [dot]
      | cons _ _ => simp [dot]
    simp [nthCoord, tailRat, hdot]
    grind
  | x :: xs, [] => by
    have hdot : ∀ zs, dot zs [] = 0 := by
      intro zs
      cases zs with
      | nil => simp [dot]
      | cons _ _ => simp [dot]
    simp [nthCoord, tailRat, hdot]
    grind

/-- Equal-length differences have the same length. -/
private theorem vsub_length : ∀ xs ys, xs.length = ys.length → (vsub xs ys).length = xs.length
  | [], [], _ => by simp [vsub]
  | x :: xs, y :: ys, h => by
    simp [vsub, List.length_cons,
      vsub_length xs ys (by simp [List.length_cons] at h; exact h)]
  | [], y :: ys, h => by simp [List.length_cons] at h
  | x :: xs, [], h => by simp [List.length_cons] at h

/-- The sum of a difference is the difference of the sums. -/
private theorem listSum_vsub : ∀ xs ys, xs.length = ys.length →
    listSum (vsub xs ys) = listSum xs - listSum ys
  | [], [], _ => by
    simp [vsub, listSum]
    grind
  | x :: xs, y :: ys, h => by
    simp [vsub, listSum, listSum_vsub xs ys
      (by simp [List.length_cons] at h; exact h)]
    grind
  | [], y :: ys, h => by simp [List.length_cons] at h
  | x :: xs, [], h => by simp [List.length_cons] at h

/-- Centered normalized weights `p − u`.
When the coordinate sum is positive and the length is `n`, this is the
normalized vector minus the uniform vector `1/n`. Otherwise it is the zero
vector of length `n`, so normalization is never used on a nonpositive sum. -/
public def centeredWeight (n : Nat) (xs : List Rat) : List Rat :=
  if xs.length = n ∧ 0 < listSum xs then
    vsub (smulList (listSum xs)⁻¹ xs) (replicateRat n ((n : Rat)⁻¹))
  else
    replicateRat n 0

/-- The centered vector always has length `n`. -/
private theorem centeredWeight_length (n : Nat) (xs : List Rat) :
    (centeredWeight n xs).length = n := by
  by_cases hc : xs.length = n ∧ 0 < listSum xs
  · unfold centeredWeight
    rw [ite_eq_left hc, vsub_length _ _ (by rw [smulList_length, replicateRat_length, hc.1]),
      smulList_length, hc.1]
  · unfold centeredWeight
    rw [ite_eq_right hc, replicateRat_length]

/-- The centered vector sums to zero, including the zero convention. -/
private theorem centeredWeight_sum (n : Nat) (xs : List Rat) :
    listSum (centeredWeight n xs) = 0 := by
  by_cases hc : xs.length = n ∧ 0 < listSum xs
  · have hn : 0 < n := by
      cases n with
      | zero =>
        have hnil : xs = [] := List.eq_nil_of_length_eq_zero hc.1
        have hsum : listSum xs = 0 := by simp [hnil, listSum]
        rw [hsum] at hc
        exact absurd hc.2 (by decide : ¬ (0 < (0 : Rat)))
      | succ n => exact Nat.succ_pos n
    unfold centeredWeight
    rw [ite_eq_left hc]
    have hlenv : (smulList (listSum xs)⁻¹ xs).length =
        (replicateRat n ((n : Rat)⁻¹)).length := by
      rw [smulList_length, replicateRat_length, hc.1]
    rw [listSum_vsub _ _ hlenv, listSum_smul, listSum_replicate,
      Rat.inv_mul_cancel (listSum xs) (Ne.symm (Rat.ne_of_lt hc.2)),
      Rat.mul_inv_cancel (n : Rat) (natCast_ne_zero hn)]
    grind
  · unfold centeredWeight
    rw [ite_eq_right hc, listSum_replicate]
    grind

/-- Expectation of a function of two independent finite samples. -/
public def pairExpect (f : IidSample → IidSample → Rat) :
    List IidSample → List IidSample → Rat
  | [], _ => 0
  | s :: ss, ts => s.weight * iidExpect (fun t => f s t) ts + pairExpect f ss ts

/-- The zero integrand has pair expectation zero. -/
private theorem pairExpect_zero : ∀ ss ts, pairExpect (fun _ _ => (0 : Rat)) ss ts = 0
  | [], _ => by simp [pairExpect]
  | s :: ss, ts => by
    simp [pairExpect, pairExpect_zero ss ts, iidExpect_const 0 ts]
    grind

/-- Equal pair integrands have equal expectations. -/
private theorem pairExpect_congr {f g : IidSample → IidSample → Rat} :
    ∀ ss ts, (∀ s ∈ ss, ∀ t ∈ ts, f s t = g s t) →
      pairExpect f ss ts = pairExpect g ss ts
  | [], _, _ => by simp [pairExpect]
  | s :: ss, ts, h => by
    simp [pairExpect]
    rw [iidExpect_congr (fun t => f s t) (fun t => g s t) ts
        (fun t ht => h s (List.mem_cons.2 (Or.inl rfl)) t ht),
      pairExpect_congr ss ts (fun u hu t ht => h u (List.mem_cons.2 (Or.inr hu)) t ht)]

/-- Pair expectation is additive. -/
private theorem pairExpect_add (f g : IidSample → IidSample → Rat) :
    ∀ ss ts, pairExpect (fun s t => f s t + g s t) ss ts =
      pairExpect f ss ts + pairExpect g ss ts
  | [], _ => by
    simp [pairExpect]
    grind
  | s :: ss, ts => by
    simp [pairExpect, pairExpect_add f g ss ts,
      iidExpect_add (fun t => f s t) (fun t => g s t) ts]
    grind

/-- A separated product factors into the two sample expectations. -/
private theorem pairExpect_mul (f g : IidSample → Rat) :
    ∀ ss ts, pairExpect (fun s t => f s * g t) ss ts =
      iidExpect f ss * iidExpect g ts
  | [], _ => by simp [pairExpect, iidExpect]
  | s :: ss, ts => by
    simp [pairExpect, iidExpect, pairExpect_mul f g ss ts,
      iidExpect_mul_left (f s) g ts]
    grind

/-- Sum of the first `n` coordinate expectations, reading from the head. -/
private def coordExpectSum : Nat → (IidSample → List Rat) → List IidSample → Rat
  | 0, _, _ => 0
  | n + 1, q, ss =>
      iidExpect (fun s => nthCoord 0 (q s)) ss +
        coordExpectSum n (fun s => tailRat (q s)) ss

/-- The dot expectation factors one coordinate at a time. -/
private def crossDot : Nat → (IidSample → List Rat) →
    List IidSample → List IidSample → Rat
  | 0, _, _, _ => 0
  | n + 1, q, ss, ts =>
      iidExpect (fun s => nthCoord 0 (q s)) ss *
          iidExpect (fun t => nthCoord 0 (q t)) ts +
        crossDot n (fun s => tailRat (q s)) ss ts

/-- For vectors of length `n`, the pair dot is the sum of coordinate products. -/
private theorem pairExpect_dot_cross :
    ∀ (n : Nat) (q : IidSample → List Rat) (ss ts : List IidSample),
      (∀ s ∈ ss, (q s).length = n) → (∀ t ∈ ts, (q t).length = n) →
        pairExpect (fun s t => dot (q s) (q t)) ss ts = crossDot n q ss ts
  | 0, q, ss, ts, hs, ht => by
    have hpt : ∀ s ∈ ss, ∀ t ∈ ts, dot (q s) (q t) = 0 := by
      intro s hs' t ht'
      have hsq : q s = [] := List.eq_nil_of_length_eq_zero (hs s hs')
      have htq : q t = [] := List.eq_nil_of_length_eq_zero (ht t ht')
      simp [hsq, htq, dot]
    rw [pairExpect_congr ss ts hpt, pairExpect_zero ss ts]
    simp [crossDot]
  | n + 1, q, ss, ts, hs, ht => by
    have hpt : ∀ s ∈ ss, ∀ t ∈ ts, dot (q s) (q t) =
        nthCoord 0 (q s) * nthCoord 0 (q t) +
          dot (tailRat (q s)) (tailRat (q t)) :=
      fun s _ t _ => dot_head_tail (q s) (q t)
    rw [pairExpect_congr ss ts hpt,
      pairExpect_add (fun s t => nthCoord 0 (q s) * nthCoord 0 (q t))
        (fun s t => dot (tailRat (q s)) (tailRat (q t))) ss ts,
      pairExpect_mul (fun s => nthCoord 0 (q s)) (fun t => nthCoord 0 (q t)) ss ts]
    have hs' : ∀ s ∈ ss, (tailRat (q s)).length = n :=
      fun s hs'' => tailRat_length (q s) n (hs s hs'')
    have ht' : ∀ t ∈ ts, (tailRat (q t)).length = n :=
      fun t ht'' => tailRat_length (q t) n (ht t ht'')
    rw [pairExpect_dot_cross n (fun s => tailRat (q s)) ss ts hs' ht']
    rfl

/-- A dot expectation vanishes when every coordinate expectation does. -/
private theorem crossDot_zero :
    ∀ n q ss ts,
      (∀ k, k < n → iidExpect (fun s => nthCoord k (q s)) ss = 0) →
      (∀ k, k < n → iidExpect (fun s => nthCoord k (q s)) ts = 0) →
        crossDot n q ss ts = 0
  | 0, _, _, _, _, _ => by simp [crossDot]
  | n + 1, q, ss, ts, hs, ht => by
    have hts : ∀ k, k < n →
        iidExpect (fun s => nthCoord k (tailRat (q s))) ss = 0 := by
      intro k hk
      simpa [nthCoord_tail] using hs (k + 1) (Nat.succ_lt_succ hk)
    have htt : ∀ k, k < n →
        iidExpect (fun s => nthCoord k (tailRat (q s))) ts = 0 := by
      intro k hk
      simpa [nthCoord_tail] using ht (k + 1) (Nat.succ_lt_succ hk)
    simp [crossDot, hs 0 (Nat.zero_lt_succ n), ht 0 (Nat.zero_lt_succ n),
      crossDot_zero n (fun s => tailRat (q s)) ss ts hts htt]
    grind

/-- The sum of coordinate expectations is the expectation of the coordinate sum. -/
private theorem coordExpectSum_listSum :
    ∀ n q ss, (∀ s ∈ ss, (q s).length = n) →
      coordExpectSum n q ss = iidExpect (fun s => listSum (q s)) ss
  | 0, q, ss, hs => by
    have hpt : ∀ s ∈ ss, listSum (q s) = 0 := by
      intro s hs'
      have hnil : q s = [] := List.eq_nil_of_length_eq_zero (hs s hs')
      simp [hnil, listSum]
    simp [coordExpectSum]
    rw [iidExpect_congr (fun s => listSum (q s)) (fun _ => 0) ss hpt,
      iidExpect_const 0 ss]
    grind
  | n + 1, q, ss, hs => by
    have hs' : ∀ s ∈ ss, (tailRat (q s)).length = n :=
      fun s hs'' => tailRat_length (q s) n (hs s hs'')
    have hpt : ∀ s ∈ ss, listSum (q s) =
        nthCoord 0 (q s) + listSum (tailRat (q s)) :=
      fun s _ => listSum_head_tail (q s)
    simp [coordExpectSum]
    rw [coordExpectSum_listSum n (fun s => tailRat (q s)) ss hs',
      iidExpect_congr (fun s => listSum (q s))
        (fun s => nthCoord 0 (q s) + listSum (tailRat (q s))) ss hpt,
      iidExpect_add (fun s => nthCoord 0 (q s)) (fun s => listSum (tailRat (q s))) ss]

/-- Equal coordinate expectations add up to length times that value. -/
private theorem coordExpectSum_const :
    ∀ n c q ss, (∀ k, k < n → iidExpect (fun s => nthCoord k (q s)) ss = c) →
      coordExpectSum n q ss = (n : Rat) * c
  | 0, _, _, _, _ => by simp [coordExpectSum]
  | n + 1, c, q, ss, h => by
    have htail : ∀ k, k < n →
        iidExpect (fun s => nthCoord k (tailRat (q s))) ss = c := by
      intro k hk
      simpa [nthCoord_tail] using h (k + 1) (Nat.succ_lt_succ hk)
    simp [coordExpectSum, h 0 (Nat.zero_lt_succ n),
      coordExpectSum_const n c (fun s => tailRat (q s)) ss htail]
    grind

/-- Swap the first two coordinates. Shorter lists stay put. -/
private def swapHead2 : List Rat → List Rat
  | x :: y :: xs => y :: x :: xs
  | xs => xs

/-- Swap coordinates `i` and `i + 1`. -/
private def swapAt : Nat → List Rat → List Rat
  | 0, xs => swapHead2 xs
  | _ + 1, [] => []
  | i + 1, x :: xs => x :: swapAt i xs

/-- Swapping the head pair preserves length. -/
private theorem swapHead2_length : ∀ xs, (swapHead2 xs).length = xs.length
  | [] => by simp [swapHead2]
  | [x] => by simp [swapHead2]
  | x :: y :: xs => by simp [swapHead2, List.length_cons]

/-- An adjacent swap preserves length. -/
private theorem swapAt_length : ∀ i xs, (swapAt i xs).length = xs.length
  | 0, xs => swapHead2_length xs
  | _ + 1, [] => by simp [swapAt]
  | i + 1, x :: xs => by simp [swapAt, List.length_cons, swapAt_length i xs]

/-- Swapping the head pair preserves the coordinate sum. -/
private theorem listSum_swapHead2 : ∀ xs, listSum (swapHead2 xs) = listSum xs
  | [] => by simp [swapHead2, listSum]
  | [x] => by simp [swapHead2, listSum]
  | x :: y :: xs => by
    simp [swapHead2, listSum]
    grind

/-- An adjacent swap preserves the coordinate sum. -/
private theorem listSum_swapAt : ∀ i xs, listSum (swapAt i xs) = listSum xs
  | 0, xs => listSum_swapHead2 xs
  | _ + 1, [] => by simp [swapAt, listSum]
  | i + 1, x :: xs => by simp [swapAt, listSum, listSum_swapAt i xs]

/-- A constant list is fixed by an adjacent swap. -/
private theorem swapHead2_replicate : ∀ n c, swapHead2 (replicateRat n c) = replicateRat n c
  | 0, _ => by simp [replicateRat, swapHead2]
  | 1, _ => by simp [replicateRat, swapHead2]
  | n + 2, c => by simp [replicateRat, swapHead2]

/-- A constant list is fixed by every adjacent swap. -/
private theorem swapAt_replicate : ∀ i n c, swapAt i (replicateRat n c) = replicateRat n c
  | 0, n, c => swapHead2_replicate n c
  | _ + 1, 0, _ => by simp [replicateRat, swapAt]
  | i + 1, n + 1, c => by simp [replicateRat, swapAt, swapAt_replicate i n c]

/-- Scalar multiplication commutes with the head swap. -/
private theorem smul_swapHead2 (c : Rat) : ∀ xs,
    smulList c (swapHead2 xs) = swapHead2 (smulList c xs)
  | [] => by simp [smulList, swapHead2]
  | [x] => by simp [smulList, swapHead2]
  | x :: y :: xs => by simp [smulList, swapHead2]

/-- Scalar multiplication commutes with an adjacent swap. -/
private theorem smul_swapAt (c : Rat) : ∀ i xs,
    smulList c (swapAt i xs) = swapAt i (smulList c xs)
  | 0, xs => smul_swapHead2 c xs
  | _ + 1, [] => by simp [smulList, swapAt]
  | i + 1, x :: xs => by simp [smulList, swapAt, smul_swapAt c i xs]

/-- The head swap commutes with differences of equal-length lists. -/
private theorem vsub_swapHead2 : ∀ xs ys, xs.length = ys.length →
    vsub (swapHead2 xs) (swapHead2 ys) = swapHead2 (vsub xs ys)
  | [], [], _ => by simp [swapHead2, vsub]
  | x :: xs, y :: ys, h => by
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [swapHead2, vsub]
      | cons y2 ys => simp [List.length_cons] at h
    | cons x2 xs =>
      cases ys with
      | nil => simp [List.length_cons] at h
      | cons y2 ys => simp [swapHead2, vsub]
  | [], y :: ys, h => by simp [List.length_cons] at h
  | x :: xs, [], h => by simp [List.length_cons] at h

/-- An adjacent swap commutes with differences of equal-length lists. -/
private theorem vsub_swapAt : ∀ i xs ys, xs.length = ys.length →
    vsub (swapAt i xs) (swapAt i ys) = swapAt i (vsub xs ys)
  | 0, xs, ys, h => vsub_swapHead2 xs ys h
  | _ + 1, [], [], _ => by simp [swapAt, vsub]
  | i + 1, x :: xs, y :: ys, h => by
    simp [swapAt, vsub, vsub_swapAt i xs ys
      (by simp [List.length_cons] at h; exact h)]
  | _ + 1, [], y :: ys, h => by simp [List.length_cons] at h
  | i + 1, x :: xs, [], h => by simp [List.length_cons] at h

/-- Centering commutes with an adjacent coordinate swap. -/
private theorem centeredWeight_swapAt (i n : Nat) (xs : List Rat) :
    centeredWeight n (swapAt i xs) = swapAt i (centeredWeight n xs) := by
  by_cases hc : xs.length = n ∧ 0 < listSum xs
  · have hc' : (swapAt i xs).length = n ∧ 0 < listSum (swapAt i xs) :=
      ⟨by rw [swapAt_length, hc.1], by rw [listSum_swapAt]; exact hc.2⟩
    have hL : centeredWeight n (swapAt i xs) =
        vsub (smulList (listSum (swapAt i xs))⁻¹ (swapAt i xs))
          (replicateRat n ((n : Rat)⁻¹)) := by
      unfold centeredWeight
      rw [ite_eq_left hc']
    have hR : centeredWeight n xs =
        vsub (smulList (listSum xs)⁻¹ xs) (replicateRat n ((n : Rat)⁻¹)) := by
      unfold centeredWeight
      rw [ite_eq_left hc]
    rw [hL, hR, listSum_swapAt, smul_swapAt]
    have hu := swapAt_replicate i n ((n : Rat)⁻¹)
    have hv := vsub_swapAt i (smulList (listSum xs)⁻¹ xs) (replicateRat n ((n : Rat)⁻¹))
      (by rw [smulList_length, replicateRat_length, hc.1])
    exact (congrArg (fun u => vsub (swapAt i (smulList (listSum xs)⁻¹ xs)) u) hu.symm).trans hv
  · have hnot : ¬ ((swapAt i xs).length = n ∧ 0 < listSum (swapAt i xs)) := by
      intro hc'
      rw [listSum_swapAt] at hc'
      exact hc ⟨(swapAt_length i xs).symm.trans hc'.1, hc'.2⟩
    have hLs : centeredWeight n (swapAt i xs) = replicateRat n 0 := by
      unfold centeredWeight
      rw [ite_eq_right hnot]
    have hRs : centeredWeight n xs = replicateRat n 0 := by
      unfold centeredWeight
      rw [ite_eq_right hc]
    rw [hLs, hRs]
    exact (swapAt_replicate i n 0).symm

/-- The head swap exchanges the first two indexed coordinates. -/
private theorem nth_swapAt : ∀ i xs, i + 1 < xs.length →
    nthCoord i (swapAt i xs) = nthCoord (i + 1) xs
  | 0, [], h => by
    simp [List.length] at h
  | 0, [x], h => by simp [List.length_cons] at h
  | 0, x :: y :: xs, _ => by simp [swapAt, swapHead2, nthCoord]
  | i + 1, [], h => by
    simp [List.length] at h
  | i + 1, x :: xs, h => by
    simp [swapAt, nthCoord]
    exact nth_swapAt i xs (Nat.lt_of_succ_lt_succ h)

/-- Sum of a scalar function over an ordered pair of laws. -/
private def doubleExpect (f : Rat → Rat → Rat) (xs ys : List ScalarAtom) : Rat :=
  scalarExpect (fun a => scalarExpect (fun b => f a.value b.value) ys) xs

/-- A double sum with an empty inner law is zero. -/
private theorem doubleExpect_zero_right (f : Rat → Rat → Rat) :
    ∀ xs, doubleExpect f xs [] = 0
  | [] => by simp [doubleExpect, scalarExpect]
  | a :: xs => by
    change a.weight * scalarExpect (fun b => f a.value b.value) [] +
        doubleExpect f xs [] = 0
    rw [doubleExpect_zero_right f xs]
    simp [scalarExpect]
    grind

/-- Push one inner atom out of a double sum. -/
private theorem doubleExpect_cons_right (f : Rat → Rat → Rat) (x : ScalarAtom) :
    ∀ ys xs, doubleExpect f ys (x :: xs) =
      x.weight * scalarExpect (fun y => f y.value x.value) ys + doubleExpect f ys xs
  | [], _ => by
    simp [doubleExpect, scalarExpect]
    grind
  | y :: ys, xs => by
    change y.weight * scalarExpect (fun b => f y.value b.value) (x :: xs) +
        doubleExpect f ys (x :: xs) =
      x.weight * scalarExpect (fun z => f z.value x.value) (y :: ys) +
        doubleExpect f (y :: ys) xs
    rw [doubleExpect_cons_right f x ys xs]
    simp [scalarExpect, doubleExpect]
    grind

/-- The two factors of a finite double sum may be renamed. -/
private theorem doubleExpect_comm (f : Rat → Rat → Rat) :
    ∀ xs ys, doubleExpect f xs ys = doubleExpect (fun u v => f v u) ys xs
  | [], ys => by
    change 0 = scalarExpect (fun a => scalarExpect (fun b => f b.value a.value) []) ys
    simp [scalarExpect]
    rw [scalarExpect_const 0 ys]
    grind
  | x :: xs, ys => by
    have hL : doubleExpect f (x :: xs) ys =
        x.weight * scalarExpect (fun b => f x.value b.value) ys + doubleExpect f xs ys := by
      simp [doubleExpect, scalarExpect]
    have hR : doubleExpect (fun u v => f v u) ys (x :: xs) =
        x.weight * scalarExpect (fun y => f x.value y.value) ys +
          doubleExpect (fun u v => f v u) ys xs := by
      simpa [doubleExpect] using doubleExpect_cons_right (fun u v => f v u) x ys xs
    rw [hL, hR, doubleExpect_comm f xs ys]

/-- The two newest atoms of one law can be integrated in either order. -/
private theorem scalarExpect_comm (f : Rat → Rat → Rat) (law : List ScalarAtom) :
    scalarExpect (fun a => scalarExpect (fun b => f a.value b.value) law) law =
      scalarExpect (fun a => scalarExpect (fun b => f b.value a.value) law) law := by
  simpa [doubleExpect] using doubleExpect_comm f law law

/-- Two outer binds are a double scalar expectation of the head coordinates. -/
private theorem iidExpect_two_binds (f : List Rat → Rat) (law : List ScalarAtom) (m : Nat) :
    iidExpect (fun s => f s.coords) (iidSpace (m + 2) law) =
      iidExpect (fun s => scalarExpect (fun b =>
        scalarExpect (fun a => f (a.value :: b.value :: s.coords)) law) law)
        (iidSpace m law) := by
  rw [show iidSpace (m + 2) law = bindSpace law (iidSpace (m + 1) law) from rfl]
  have h1 : iidExpect (fun s => f s.coords) (bindSpace law (iidSpace (m + 1) law)) =
      iidExpect (fun s => scalarExpect (fun a => f (a.value :: s.coords)) law)
        (iidSpace (m + 1) law) := by
    rw [expect_bindSpace (fun s => f s.coords) law (iidSpace (m + 1) law)]
    refine iidExpect_congr _ _ _ ?_
    intro s _
    refine scalarExpect_congr _ _ _ ?_
    intro a _
    simp [extendSample]
  rw [h1, show iidSpace (m + 1) law = bindSpace law (iidSpace m law) from rfl,
    expect_bindSpace (fun s => scalarExpect (fun a => f (a.value :: s.coords)) law) law
      (iidSpace m law)]
  refine iidExpect_congr _ _ _ ?_
  intro s _
  refine scalarExpect_congr _ _ _ ?_
  intro b _
  simp [extendSample]

/-- The product measure is invariant under swapping its two newest coordinates. -/
private theorem iidExpect_swapHead (law : List ScalarAtom) (f : List Rat → Rat) (m : Nat) :
    iidExpect (fun s => f s.coords) (iidSpace (m + 2) law) =
      iidExpect (fun s => f (swapHead2 s.coords)) (iidSpace (m + 2) law) := by
  rw [iidExpect_two_binds f law m,
    iidExpect_two_binds (fun xs => f (swapHead2 xs)) law m]
  refine iidExpect_congr _ _ _ ?_
  intro s _
  simpa [swapHead2] using scalarExpect_comm (fun u v => f (v :: u :: s.coords)) law

/-- The product measure is invariant under an adjacent coordinate swap. -/
private theorem iidExpect_swapAt (law : List ScalarAtom) (f : List Rat → Rat) :
    ∀ i n, i + 1 < n →
      iidExpect (fun s => f s.coords) (iidSpace n law) =
        iidExpect (fun s => f (swapAt i s.coords)) (iidSpace n law)
  | 0, n, hn => by
    have hle : 2 ≤ n := Nat.succ_le_of_lt hn
    rw [← Nat.sub_add_cancel hle]
    exact iidExpect_swapHead law f (n - 2)
  | i + 1, n, hn => by
    cases n with
    | zero => exact absurd hn (Nat.not_lt_zero ((i + 1) + 1))
    | succ n' =>
      have hn' : i + 1 < n' := Nat.lt_of_succ_lt_succ hn
      let phi : List Rat → Rat := fun rest =>
        scalarExpect (fun a => f (a.value :: rest)) law
      have hL : iidExpect (fun s => f s.coords) (iidSpace (n' + 1) law) =
          iidExpect (fun s => phi s.coords) (iidSpace n' law) := by
        rw [show iidSpace (n' + 1) law = bindSpace law (iidSpace n' law) from rfl,
          expect_bindSpace (fun s => f s.coords) law (iidSpace n' law)]
        refine iidExpect_congr _ _ _ ?_
        intro s _
        refine scalarExpect_congr _ _ _ ?_
        intro a _
        simp [extendSample]
      have hR : iidExpect (fun s => f (swapAt (i + 1) s.coords))
            (iidSpace (n' + 1) law) =
          iidExpect (fun s => phi (swapAt i s.coords)) (iidSpace n' law) := by
        rw [show iidSpace (n' + 1) law = bindSpace law (iidSpace n' law) from rfl,
          expect_bindSpace (fun s => f (swapAt (i + 1) s.coords)) law
            (iidSpace n' law)]
        refine iidExpect_congr _ _ _ ?_
        intro s _
        refine scalarExpect_congr _ _ _ ?_
        intro a _
        simp [extendSample, swapAt]
      rw [hL, hR]
      exact iidExpect_swapAt law phi i n' hn'

/-- Adjacent centered coordinates have the same product expectation. -/
private theorem coord_expect_succ (law : List ScalarAtom) (n i : Nat) (hi : i + 1 < n) :
    iidExpect (fun s => nthCoord (i + 1) (centeredWeight n s.coords)) (iidSpace n law) =
      iidExpect (fun s => nthCoord i (centeredWeight n s.coords)) (iidSpace n law) := by
  have hswap := iidExpect_swapAt law
    (fun xs => nthCoord i (centeredWeight n xs)) i n hi
  have hpt : ∀ s ∈ iidSpace n law,
      nthCoord i (centeredWeight n (swapAt i s.coords)) =
        nthCoord (i + 1) (centeredWeight n s.coords) := by
    intro s _
    rw [centeredWeight_swapAt i n s.coords]
    exact nth_swapAt i (centeredWeight n s.coords)
      (by rw [centeredWeight_length]; exact hi)
  rw [iidExpect_congr _ _ _ hpt] at hswap
  exact hswap.symm

/-- Every centered coordinate has the same expectation as the first. -/
private theorem coord_expect_eq (law : List ScalarAtom) :
    ∀ n k, k < n →
      iidExpect (fun s => nthCoord k (centeredWeight n s.coords)) (iidSpace n law) =
        iidExpect (fun s => nthCoord 0 (centeredWeight n s.coords)) (iidSpace n law)
  | _, 0, _ => rfl
  | n, k + 1, hk => by
    rw [coord_expect_succ law n k hk]
    exact coord_expect_eq law n k (Nat.lt_of_succ_lt hk)

/-- The expected coordinate sum of the centered weights is zero. -/
private theorem centeredWeight_expect_zero (law : List ScalarAtom) (n : Nat) :
    iidExpect (fun s => listSum (centeredWeight n s.coords)) (iidSpace n law) = 0 := by
  rw [iidExpect_congr (fun s => listSum (centeredWeight n s.coords)) (fun _ => 0)
      (iidSpace n law) (fun s _ => centeredWeight_sum n s.coords),
    iidExpect_const 0]
  grind

/-- Each centered coordinate has product expectation zero. -/
private theorem coord_marginal_zero (law : List ScalarAtom) :
    ∀ n k, k < n →
      iidExpect (fun s => nthCoord k (centeredWeight n s.coords)) (iidSpace n law) = 0
  | 0, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, k, hk => by
    let q : IidSample → List Rat := fun s => centeredWeight (n + 1) s.coords
    let ss := iidSpace (n + 1) law
    let c := iidExpect (fun s => nthCoord 0 (q s)) ss
    have heq : ∀ j, j < n + 1 → iidExpect (fun s => nthCoord j (q s)) ss = c :=
      fun j hj => coord_expect_eq law (n + 1) j hj
    have hsum := coordExpectSum_const (n + 1) c q ss heq
    have hsum0 : coordExpectSum (n + 1) q ss = 0 := by
      rw [coordExpectSum_listSum (n + 1) q ss (fun s _ => centeredWeight_length _ _)]
      exact centeredWeight_expect_zero law (n + 1)
    have hc : ((n + 1 : Nat) : Rat) * c = 0 := by
      rw [hsum] at hsum0
      exact hsum0
    have hc0 : c = 0 := by
      by_cases hz : c = 0
      · exact hz
      · exact absurd hc (rat_mul_ne_zero (natCast_ne_zero (Nat.succ_pos n)) hz)
    rw [heq k hk, hc0]

/-- For two independent copies of a finite i.i.d. product, the expected dot
product of the centered normalized weights is zero. On a nonpositive coordinate
sum the centered vector is the zero vector of length `n`. This does not assume
the sum is almost surely positive, and it does not enter `centeredConstant8_tail`
or state Lemma 6. -/
public theorem iid_centered_cross_zero (law : List ScalarAtom) (n : Nat) :
    pairExpect (fun s t =>
      dot (centeredWeight n s.coords) (centeredWeight n t.coords))
      (iidSpace n law) (iidSpace n law) = 0 := by
  let q : IidSample → List Rat := fun s => centeredWeight n s.coords
  have hlen : ∀ s ∈ iidSpace n law, (q s).length = n :=
    fun _ _ => centeredWeight_length n _
  rw [pairExpect_dot_cross n q (iidSpace n law) (iidSpace n law) hlen hlen]
  exact crossDot_zero n q (iidSpace n law) (iidSpace n law)
    (fun k hk => coord_marginal_zero law n k hk)
    (fun k hk => coord_marginal_zero law n k hk)

/-- A square of a nonzero rational is positive. -/
private theorem rat_sq_pos {a : Rat} (ha : a ≠ 0) : 0 < a * a := by
  have hnn : 0 ≤ a * a := rat_sq_nonneg a
  have hne : a * a ≠ 0 := rat_mul_ne_zero ha ha
  exact Rat.lt_of_le_of_ne hnn (Ne.symm hne)

/-- Sum of squared centered coordinates is nonnegative. -/
private theorem devSqSum_nonneg (mu : Rat) : ∀ xs, 0 ≤ devSqSum mu xs
  | [] => by simp [devSqSum]
  | x :: xs =>
    rat_add_nonneg (rat_sq_nonneg (x - mu)) (devSqSum_nonneg mu xs)

/-- Scaling by one is the identity. -/
private theorem smul_one : ∀ xs, smulList 1 xs = xs
  | [] => by simp [smulList]
  | x :: xs => by
    simp [smulList, smul_one xs]

/-- Scaling composes. -/
private theorem smul_smul (c d : Rat) : ∀ xs, smulList c (smulList d xs) = smulList (c * d) xs
  | [] => by simp [smulList]
  | x :: xs => by
    simp [smulList, smul_smul c d xs]
    grind

/-- A difference against a constant-length scalar multiple, coordinatewise. -/
private def affine (alpha beta : Rat) : List Rat → List Rat
  | [] => []
  | x :: xs => (alpha * x - beta) :: affine alpha beta xs

/-- `αx − β` is the difference of a scaled list and a constant list. -/
private theorem vsub_smul_replicate (alpha beta : Rat) :
    ∀ xs, vsub (smulList alpha xs) (replicateRat xs.length beta) = affine alpha beta xs
  | [] => by simp [vsub, smulList, replicateRat, affine]
  | x :: xs => by
    simp [vsub, smulList, replicateRat, List.length_cons, affine,
      vsub_smul_replicate alpha beta xs]

/-- Coordinates centered by `μ`. -/
private def subMean (mu : Rat) : List Rat → List Rat
  | [] => []
  | x :: xs => (x - mu) :: subMean mu xs

/-- The squared centered coordinates are `devSqSum`. -/
private theorem sumSq_subMean (mu : Rat) : ∀ xs, sumSq (subMean mu xs) = devSqSum mu xs
  | [] => by simp [subMean, sumSq, devSqSum]
  | x :: xs => by simp [subMean, sumSq, devSqSum, sumSq_subMean mu xs]

/-- `(Y − μ)/(Nμ)` is the centered anchor coordinate. -/
private theorem anchor_linear (mu x : Rat) (n : Nat) (hmu : mu ≠ 0) (hn : (n : Rat) ≠ 0) :
    (((n : Rat) * mu)⁻¹) * x - (n : Rat)⁻¹ = (((n : Rat) * mu)⁻¹) * (x - mu) := by
  have hmuN : (n : Rat) * mu ≠ 0 := rat_mul_ne_zero hn hmu
  have hcoef : (((n : Rat) * mu)⁻¹) * mu = (n : Rat)⁻¹ := by
    rw [rat_inv_mul hn hmu]
    grind
  calc
    (((n : Rat) * mu)⁻¹) * x - (n : Rat)⁻¹
        = (((n : Rat) * mu)⁻¹) * x - (((n : Rat) * mu)⁻¹) * mu := by rw [hcoef]
    _ = (((n : Rat) * mu)⁻¹) * (x - mu) := by grind

/-- The affine list is the scaled centered list. -/
private theorem affine_subMean (mu : Rat) (n : Nat) (hmu : mu ≠ 0) (hn : (n : Rat) ≠ 0) :
    ∀ xs, affine (((n : Rat) * mu)⁻¹) ((n : Rat)⁻¹) xs =
      smulList (((n : Rat) * mu)⁻¹) (subMean mu xs)
  | [] => by simp [affine, smulList, subMean]
  | x :: xs => by
    simp [affine, smulList, subMean, affine_subMean mu n hmu hn xs, anchor_linear mu x n hmu hn]

/-- On a positive sum of length `n`, `‖a − u‖² = ∑(Yᵢ − μ)² / (Nμ)²`. -/
private theorem anchorSq_active (mu : Rat) (n : Nat) (xs : List Rat)
    (hn : 0 < n) (hmu : mu ≠ 0) (hlen : xs.length = n) (hS : 0 < listSum xs) :
    sumSq (vsub (smulList (listSum xs / ((n : Rat) * mu)) (smulList (listSum xs)⁻¹ xs))
        (replicateRat n ((n : Rat)⁻¹))) =
      devSqSum mu xs / (((n : Rat) * mu) * ((n : Rat) * mu)) := by
  have hN := natCast_ne_zero hn
  have hSm : (n : Rat) * mu ≠ 0 := rat_mul_ne_zero hN hmu
  have hS0 : listSum xs ≠ 0 := Ne.symm (Rat.ne_of_lt hS)
  have halpha : (listSum xs / ((n : Rat) * mu)) * (listSum xs)⁻¹ = ((n : Rat) * mu)⁻¹ := by
    rw [Rat.div_def]
    calc
      (listSum xs * ((n : Rat) * mu)⁻¹) * (listSum xs)⁻¹
          = ((n : Rat) * mu)⁻¹ * (listSum xs * (listSum xs)⁻¹) := by grind
      _ = ((n : Rat) * mu)⁻¹ := by rw [Rat.mul_inv_cancel (listSum xs) hS0]; grind
  have hv :
      vsub (smulList (((n : Rat) * mu)⁻¹) xs) (replicateRat xs.length ((n : Rat)⁻¹)) =
        smulList (((n : Rat) * mu)⁻¹) (subMean mu xs) := by
    rw [vsub_smul_replicate]
    exact affine_subMean mu n hmu hN xs
  have hsm : smulList (listSum xs / ((n : Rat) * mu)) (smulList (listSum xs)⁻¹ xs) =
      smulList (((n : Rat) * mu)⁻¹) xs := by
    rw [smul_smul, halpha]
  have hlenr : replicateRat n ((n : Rat)⁻¹) = replicateRat xs.length ((n : Rat)⁻¹) := by
    rw [hlen]
  rw [hsm, hlenr, hv, sumSq_smul, sumSq_subMean, Rat.div_def, rat_inv_mul hSm hSm]
  grind

/-- Normalized vector. It is `Y/S` on a positive sum of length `n`, and the
uniform vector otherwise, so it stays the same length. -/
public def copyProb (n : Nat) (xs : List Rat) : List Rat :=
  if xs.length = n ∧ 0 < listSum xs then smulList (listSum xs)⁻¹ xs
  else replicateRat n ((n : Rat)⁻¹)

/-- Mean-scaled vector. On the positive branch it is `(S/(Nμ)) • p`; otherwise
it equals `copyProb`, so the shift vanishes. -/
public def copyAnchor (mu : Rat) (n : Nat) (xs : List Rat) : List Rat :=
  if xs.length = n ∧ 0 < listSum xs then
    smulList (listSum xs / ((n : Rat) * mu)) (copyProb n xs)
  else
    copyProb n xs

/-- The uniform center `1/N`, used for every copy. -/
public def copyCenter (n : Nat) : List Rat :=
  replicateRat n ((n : Rat)⁻¹)

/-- `copyProb` has length `n`. -/
private theorem copyProb_length (n : Nat) (xs : List Rat) : (copyProb n xs).length = n := by
  by_cases hc : xs.length = n ∧ 0 < listSum xs
  · simp [copyProb, hc, smulList_length]
  · simp [copyProb, hc, replicateRat_length]

/-- `copyAnchor` has length `n`. -/
private theorem copyAnchor_length (mu : Rat) (n : Nat) (xs : List Rat) :
    (copyAnchor mu n xs).length = n := by
  by_cases hc : xs.length = n ∧ 0 < listSum xs
  · simp [copyAnchor, hc, smulList_length, copyProb_length]
  · simp [copyAnchor, hc, copyProb_length]

/-- The centered weight is `p − u` for this convention. -/
private theorem centeredWeight_eq_vsub (n : Nat) (xs : List Rat) :
    centeredWeight n xs = vsub (copyProb n xs) (copyCenter n) := by
  by_cases hc : xs.length = n ∧ 0 < listSum xs
  · simp [centeredWeight, copyProb, copyCenter, hc]
  · have hself : vsub (copyProb n xs) (copyCenter n) = replicateRat n 0 := by
      simp [copyProb, copyCenter, hc]
      -- vsub of a list with itself
      have hrep : ∀ m c, vsub (replicateRat m c) (replicateRat m c) = replicateRat m 0 := by
        intro m c
        induction m with
        | zero => simp [replicateRat, vsub]
        | succ m ih =>
          simp [replicateRat, vsub, ih]
          grind
      exact hrep n ((n : Rat)⁻¹)
    simp [centeredWeight, hc, hself]

/-- A list minus itself is the zero list of the same length. -/
private theorem vsub_self : ∀ xs, vsub xs xs = replicateRat xs.length 0
  | [] => by simp [vsub, replicateRat]
  | x :: xs => by
    simp [vsub, replicateRat, vsub_self xs]
    grind

/-- The zero list has squared norm zero. -/
private theorem sumSq_replicate_zero : ∀ n, sumSq (replicateRat n 0) = 0
  | 0 => by simp [replicateRat, sumSq]
  | n + 1 => by
    simp [replicateRat, sumSq, sumSq_replicate_zero n]
    grind

/-- Squared shift under the same convention as `normalizedShiftSq`. -/
public def copyShiftSq (mu : Rat) (n : Nat) (xs : List Rat) : Rat :=
  sumSq (vsub (copyProb n xs) (copyAnchor mu n xs))

/-- Squared anchor under the same convention. -/
public def copyAnchorSq (mu : Rat) (n : Nat) (xs : List Rat) : Rat :=
  sumSq (vsub (copyAnchor mu n xs) (copyCenter n))

/-- On a sample of length `n`, the convention shift is `normalizedShiftSq`. -/
private theorem copyShiftSq_eq (mu : Rat) (n : Nat) (xs : List Rat) (hlen : xs.length = n) :
    copyShiftSq mu n xs = normalizedShiftSq mu n xs := by
  by_cases hS : 0 < listSum xs
  · have hc : xs.length = n ∧ 0 < listSum xs := ⟨hlen, hS⟩
    simp [copyShiftSq, copyProb, copyAnchor, normalizedShiftSq, hc]
  · have hc : ¬ (xs.length = n ∧ 0 < listSum xs) := fun h => hS h.2
    unfold copyShiftSq copyAnchor copyProb normalizedShiftSq
    rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hS, vsub_self, sumSq_replicate_zero]

/-- On a sample of length `n`, the convention anchor is at most `‖a − u‖²`. -/
private theorem copyAnchorSq_le (mu : Rat) (n : Nat) (xs : List Rat)
    (hn : 0 < n) (hmu : mu ≠ 0) (hlen : xs.length = n) :
    copyAnchorSq mu n xs ≤
      devSqSum mu xs / (((n : Rat) * mu) * ((n : Rat) * mu)) := by
  by_cases hS : 0 < listSum xs
  · have hc : xs.length = n ∧ 0 < listSum xs := ⟨hlen, hS⟩
    have heq : copyAnchorSq mu n xs =
        devSqSum mu xs / (((n : Rat) * mu) * ((n : Rat) * mu)) := by
      unfold copyAnchorSq copyAnchor copyProb copyCenter
      rw [ite_eq_left hc, ite_eq_left hc]
      exact anchorSq_active mu n xs hn hmu hlen hS
    rw [heq]
    exact Rat.le_refl
  · have hc : ¬ (xs.length = n ∧ 0 < listSum xs) := fun h => hS h.2
    have hzero : copyAnchorSq mu n xs = 0 := by
      unfold copyAnchorSq copyAnchor copyProb copyCenter
      rw [ite_eq_right hc, ite_eq_right hc, vsub_self, sumSq_replicate_zero]
    rw [hzero]
    exact rat_div_nonneg (devSqSum_nonneg mu xs)
      (rat_sq_pos (rat_mul_ne_zero (natCast_ne_zero hn) hmu))

/-- One pair of finite samples, packaged as a two-copy atom.
On a nonpositive coordinate sum both the normalized vector and the anchor
equal the uniform vector, so `p − u` is zero. -/
public def twoCopyAtom (mu : Rat) (n : Nat) (s t : IidSample) : TwoCopyAtom where
  weight := s.weight * t.weight
  shift := copyShiftSq mu n s.coords
  anchor := copyAnchorSq mu n s.coords
  shift' := copyShiftSq mu n t.coords
  anchor' := copyAnchorSq mu n t.coords
  center := sumSq (vsub (copyProb n s.coords) (copyCenter n))
  center' := sumSq (vsub (copyProb n t.coords) (copyCenter n))
  cross := dot (vsub (copyProb n s.coords) (copyCenter n))
      (vsub (copyProb n t.coords) (copyCenter n))
  delta := sumSq (vsub (copyProb n s.coords) (copyProb n t.coords))

/-- The product of two finite sample lists. -/
public def pairAtoms (mu : Rat) (n : Nat) : List IidSample → List IidSample → List TwoCopyAtom
  | [], _ => []
  | s :: ss, ts => ts.map (fun t => twoCopyAtom mu n s t) ++ pairAtoms mu n ss ts

/-- Two independent copies of the length-`n` product. -/
public def iidTwoCopies (law : List ScalarAtom) (n : Nat) : List TwoCopyAtom :=
  pairAtoms (scalarMean law) n (iidSpace n law) (iidSpace n law)

/-- A pair with nonnegative masses satisfies the deterministic package. -/
private theorem twoCopy_pointwise (mu : Rat) (n : Nat) (s t : IidSample)
    (hs : 0 ≤ s.weight) (ht : 0 ≤ t.weight) :
    pointwiseCentered (twoCopyAtom mu n s t) := by
  exact pointwiseCentered_of_vectors (s.weight * t.weight) (rat_mul_nonneg hs ht)
    (copyProb n s.coords) (copyAnchor mu n s.coords) (copyCenter n)
    (copyProb n t.coords) (copyAnchor mu n t.coords)
    (by simp [copyProb_length, copyAnchor_length])
    (by simp [copyAnchor_length, copyCenter, replicateRat_length])
    (by simp [copyProb_length, copyAnchor_length])
    (by simp [copyAnchor_length, copyCenter, replicateRat_length])

/-- Every image of one fixed sample stays pointwise centered. -/
private theorem map_twoCopy_pointwise (mu : Rat) (n : Nat) (s : IidSample)
    (hs : 0 ≤ s.weight) :
    ∀ ts : List IidSample, (∀ t ∈ ts, 0 ≤ t.weight) →
      ∀ a ∈ ts.map (fun t => twoCopyAtom mu n s t), pointwiseCentered a
  | [], _, a, ha => by
    cases ha
  | t :: ts, ht, a, ha => by
    simp only [List.map_cons] at ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact twoCopy_pointwise mu n s t hs (ht t (List.mem_cons.2 (Or.inl rfl)))
    · exact map_twoCopy_pointwise mu n s hs ts
        (fun u hu => ht u (List.mem_cons.2 (Or.inr hu))) a ha

/-- Every pair atom is pointwise centered when both masses are nonnegative. -/
private theorem pairs_pointwise (mu : Rat) (n : Nat) :
    ∀ ss ts, (∀ s ∈ ss, 0 ≤ s.weight) → (∀ t ∈ ts, 0 ≤ t.weight) →
      ∀ a ∈ pairAtoms mu n ss ts, pointwiseCentered a
  | [], _, _, _, a, ha => by simp [pairAtoms] at ha
  | s :: ss, ts, hs, ht, a, ha => by
    change a ∈ ts.map (fun t => twoCopyAtom mu n s t) ++ pairAtoms mu n ss ts at ha
    exact mem_append_prop _ _
      (map_twoCopy_pointwise mu n s (hs s (List.mem_cons.2 (Or.inl rfl))) ts ht)
      (pairs_pointwise mu n ss ts
        (fun u hu => hs u (List.mem_cons.2 (Or.inr hu))) ht)
      a ha

/-- Atomic expectation splits across append. -/
private theorem atomExpect_append (g : TwoCopyAtom → Rat) :
    ∀ xs ys, atomExpect g (xs ++ ys) = atomExpect g xs + atomExpect g ys
  | [], _ => by
    simp [atomExpect]
    grind
  | x :: xs, ys => by
    simp [List.cons_append, atomExpect, atomExpect_append g xs ys]
    grind

/-- Mapping one sample against a list is a weighted sample expectation. -/
private theorem atomExpect_map (g : TwoCopyAtom → Rat) (mu : Rat) (n : Nat) (s : IidSample) :
    ∀ ts, atomExpect g (ts.map (fun t => twoCopyAtom mu n s t)) =
      s.weight * iidExpect (fun t => g (twoCopyAtom mu n s t)) ts
  | [] => by simp [List.map, atomExpect, iidExpect]
  | t :: ts => by
    simp only [List.map_cons, atomExpect, iidExpect]
    rw [atomExpect_map g mu n s ts]
    simp [twoCopyAtom]
    grind

/-- Pair atoms compute the pair expectation. -/
private theorem atomExpect_pairs (g : TwoCopyAtom → Rat) (mu : Rat) (n : Nat) :
    ∀ ss ts, atomExpect g (pairAtoms mu n ss ts) =
      pairExpect (fun s t => g (twoCopyAtom mu n s t)) ss ts
  | [], _ => by simp [pairAtoms, atomExpect, pairExpect]
  | s :: ss, ts => by
    simp only [pairAtoms, pairExpect]
    rw [atomExpect_append, atomExpect_map, atomExpect_pairs g mu n ss ts]

/-- The constant integrand `1` recovers the atomic mass. -/
private theorem atomExpect_one : ∀ as, atomExpect (fun _ => (1 : Rat)) as = atomWeightSum as
  | [] => by simp [atomExpect, atomWeightSum]
  | a :: as => by
    simp [atomExpect, atomWeightSum, atomExpect_one as]

/-- An integrand of the first sample factors out the second mass. -/
private theorem pairExpect_left (h : IidSample → Rat) :
    ∀ ss ts, pairExpect (fun s _ => h s) ss ts = iidExpect h ss * iidWeightSum ts := by
  intro ss ts
  have hmul := pairExpect_mul h (fun _ => (1 : Rat)) ss ts
  rw [pairExpect_congr (f := fun s _ => h s) (g := fun s t => h s * 1) ss ts
    (fun _ _ _ _ => by grind), hmul, iidExpect_const 1 ts]
  grind

/-- An integrand of the second sample factors out the first mass. -/
private theorem pairExpect_right (h : IidSample → Rat) :
    ∀ ss ts, pairExpect (fun _ t => h t) ss ts = iidWeightSum ss * iidExpect h ts := by
  intro ss ts
  have hmul := pairExpect_mul (fun _ => (1 : Rat)) h ss ts
  rw [pairExpect_congr (f := fun _ t => h t) (g := fun s t => 1 * h t) ss ts
    (fun _ _ _ _ => by grind), hmul, iidExpect_const 1 ss]
  grind

/-- A positive natural number is a positive rational. -/
private theorem natCast_pos {n : Nat} (hn : 0 < n) : 0 < (n : Rat) := by
  have hnn : 0 ≤ (n : Rat) := by
    rw [← Rat.num_nonneg, Rat.num_natCast]
    exact Int.natCast_nonneg n
  exact Rat.lt_of_le_of_ne hnn (Ne.symm (natCast_ne_zero hn))

/-- The inverse of a nonzero rational is nonzero. -/
private theorem rat_inv_ne_zero {a : Rat} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a ha
  rw [h] at h1
  have h0 : a * 0 = 0 := by grind
  rw [h0] at h1
  exact absurd h1 (by decide : (0 : Rat) ≠ 1)

/-- A quotient of positive rationals is positive. -/
private theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  have hnn : 0 ≤ a / b := rat_div_nonneg (Rat.le_of_lt ha) hb
  have hne : a / b ≠ 0 := by
    intro h
    rw [Rat.div_def] at h
    exact rat_mul_ne_zero (Ne.symm (Rat.ne_of_lt ha))
      (rat_inv_ne_zero (Ne.symm (Rat.ne_of_lt hb))) h
  exact Rat.lt_of_le_of_ne hnn (Ne.symm hne)

/-- Finite-product constant-8 tail. The budget is `c = σ²/(Nμ²)`.
`centeredConstant8_tail` supplies the Markov transfer, and
`pointwiseCentered_of_vectors` supplies the deterministic triangle.
Nonnegativity is used for `E‖p − a‖² ≤ c` and for the masses.
On a nonpositive coordinate sum the normalized vector is the uniform vector,
so this is not the hypothesis that the sum is almost surely positive.
Lemma 6 (105) is not stated, and these atoms are not a general probability space. -/
public theorem iid_centered_constant8_tail
    (law : List ScalarAtom) (n : Nat) (t : Rat)
    (hn : 0 < n) (hW : scalarWeightSum law = 1) (hmu : scalarMean law ≠ 0)
    (hval : ∀ a ∈ law, 0 ≤ a.value) (hw : ∀ a ∈ law, 0 ≤ a.weight)
    (ht : 0 < t) :
    atomMassGe t (iidTwoCopies law n) ≤
      (8 * (scalarVariance law / ((n : Rat) * scalarMean law * scalarMean law))) / t := by
  let mu := scalarMean law
  let c := scalarVariance law / ((n : Rat) * mu * mu)
  let ss := iidSpace n law
  let as := iidTwoCopies law n
  have hmass : iidWeightSum ss = 1 := iidWeightSum_space law hW n
  have hwS : ∀ s ∈ ss, 0 ≤ s.weight := fun s hs => sample_weight_nonneg law hw n s hs
  have hp : ∀ a ∈ as, pointwiseCentered a := by
    simpa [as, iidTwoCopies, mu] using pairs_pointwise mu n ss ss hwS hwS
  have hshiftI : iidExpect (fun s => copyShiftSq mu n s.coords) ss ≤ c := by
    have heq := iidExpect_congr (fun s => copyShiftSq mu n s.coords)
      (fun s => normalizedShiftSq mu n s.coords) ss
      (fun s hs => copyShiftSq_eq mu n s.coords (coords_length law n s hs))
    rw [heq]
    unfold c mu
    exact iid_normalized_shift_le law n hn hW hmu hval hw
  have hanchorI : iidExpect (fun s => copyAnchorSq mu n s.coords) ss ≤ c := by
    have hpt : ∀ s ∈ ss, 0 ≤ s.weight ∧
        copyAnchorSq mu n s.coords ≤
          devSqSum mu s.coords / (((n : Rat) * mu) * ((n : Rat) * mu)) := by
      intro s hs
      exact ⟨hwS s hs, copyAnchorSq_le mu n s.coords hn hmu (coords_length law n s hs)⟩
    unfold c mu
    rw [← iid_anchor_second_moment law n hn hW hmu]
    exact iidExpect_le ss hpt
  have hshift : atomExpect (fun a => a.shift) as ≤ c := by
    have hpair : atomExpect (fun a => a.shift) as =
        pairExpect (fun s _ => copyShiftSq mu n s.coords) ss ss := by
      simpa [as, iidTwoCopies, mu, twoCopyAtom] using
        atomExpect_pairs (fun a => a.shift) mu n ss ss
    rw [hpair, pairExpect_left (fun s => copyShiftSq mu n s.coords) ss ss]
    have h1 : iidExpect (fun s => copyShiftSq mu n s.coords) ss * iidWeightSum ss =
        iidExpect (fun s => copyShiftSq mu n s.coords) ss := by
      rw [hmass]
      grind
    rw [h1]
    exact hshiftI
  have hshift' : atomExpect (fun a => a.shift') as ≤ c := by
    have hpair : atomExpect (fun a => a.shift') as =
        pairExpect (fun _ t => copyShiftSq mu n t.coords) ss ss := by
      simpa [as, iidTwoCopies, mu, twoCopyAtom] using
        atomExpect_pairs (fun a => a.shift') mu n ss ss
    rw [hpair, pairExpect_right (fun t => copyShiftSq mu n t.coords) ss ss]
    have h1 : iidWeightSum ss * iidExpect (fun t => copyShiftSq mu n t.coords) ss =
        iidExpect (fun t => copyShiftSq mu n t.coords) ss := by
      rw [hmass]
      grind
    rw [h1]
    exact hshiftI
  have hanchor : atomExpect (fun a => a.anchor) as ≤ c := by
    have hpair : atomExpect (fun a => a.anchor) as =
        pairExpect (fun s _ => copyAnchorSq mu n s.coords) ss ss := by
      simpa [as, iidTwoCopies, mu, twoCopyAtom] using
        atomExpect_pairs (fun a => a.anchor) mu n ss ss
    rw [hpair, pairExpect_left (fun s => copyAnchorSq mu n s.coords) ss ss]
    have h1 : iidExpect (fun s => copyAnchorSq mu n s.coords) ss * iidWeightSum ss =
        iidExpect (fun s => copyAnchorSq mu n s.coords) ss := by
      rw [hmass]
      grind
    rw [h1]
    exact hanchorI
  have hanchor' : atomExpect (fun a => a.anchor') as ≤ c := by
    have hpair : atomExpect (fun a => a.anchor') as =
        pairExpect (fun _ t => copyAnchorSq mu n t.coords) ss ss := by
      simpa [as, iidTwoCopies, mu, twoCopyAtom] using
        atomExpect_pairs (fun a => a.anchor') mu n ss ss
    rw [hpair, pairExpect_right (fun t => copyAnchorSq mu n t.coords) ss ss]
    have h1 : iidWeightSum ss * iidExpect (fun s => copyAnchorSq mu n s.coords) ss =
        iidExpect (fun s => copyAnchorSq mu n s.coords) ss := by
      rw [hmass]
      grind
    rw [h1]
    exact hanchorI
  have hcross : atomExpect (fun a => a.cross) as = 0 := by
    have hpair : atomExpect (fun a => a.cross) as =
        pairExpect (fun s t =>
          dot (vsub (copyProb n s.coords) (copyCenter n))
            (vsub (copyProb n t.coords) (copyCenter n))) ss ss := by
      simpa [as, iidTwoCopies, mu, twoCopyAtom] using
        atomExpect_pairs (fun a => a.cross) mu n ss ss
    have hdot : pairExpect (fun s t =>
        dot (vsub (copyProb n s.coords) (copyCenter n))
          (vsub (copyProb n t.coords) (copyCenter n))) ss ss =
        pairExpect (fun s t =>
          dot (centeredWeight n s.coords) (centeredWeight n t.coords)) ss ss := by
      refine pairExpect_congr
        (f := fun s t =>
          dot (vsub (copyProb n s.coords) (copyCenter n))
            (vsub (copyProb n t.coords) (copyCenter n)))
        (g := fun s t =>
          dot (centeredWeight n s.coords) (centeredWeight n t.coords))
        ss ss ?_
      intro s _ t _
      rw [← centeredWeight_eq_vsub n s.coords, ← centeredWeight_eq_vsub n t.coords]
    rw [hpair, hdot]
    simpa [ss] using iid_centered_cross_zero law n
  have hprob : atomWeightSum as = 1 := by
    have hpair : atomWeightSum as =
        pairExpect (fun _ _ => (1 : Rat)) ss ss := by
      have hE : atomExpect (fun _ => (1 : Rat)) as =
          pairExpect (fun _ _ => (1 : Rat)) ss ss := by
        simpa [as, iidTwoCopies, mu] using
          atomExpect_pairs (fun _ => (1 : Rat)) mu n ss ss
      rw [atomExpect_one] at hE
      exact hE
    have hone : pairExpect (fun _ _ => (1 : Rat)) ss ss =
        pairExpect (fun _ _ => (1 : Rat) * 1) ss ss := by
      refine pairExpect_congr (f := fun _ _ => (1 : Rat)) (g := fun _ _ => (1 : Rat) * 1)
        ss ss ?_
      intro _ _ _ _
      grind
    rw [hpair, hone, pairExpect_mul (fun _ => (1 : Rat)) (fun _ => (1 : Rat)),
      iidExpect_const 1 ss, hmass]
    grind
  exact centeredConstant8_tail as c t hp hshift hshift' hanchor hanchor' hcross hprob ht

/-- The same tail at the threshold `t = k²/N`, for `k > 0`. -/
public theorem iid_centered_constant8_scale
    (law : List ScalarAtom) (n : Nat) (k : Rat)
    (hn : 0 < n) (hW : scalarWeightSum law = 1) (hmu : scalarMean law ≠ 0)
    (hval : ∀ a ∈ law, 0 ≤ a.value) (hw : ∀ a ∈ law, 0 ≤ a.weight)
    (hk : 0 < k) :
    atomMassGe (k * k / (n : Rat)) (iidTwoCopies law n) ≤
      (8 * (scalarVariance law / ((n : Rat) * scalarMean law * scalarMean law))) /
        (k * k / (n : Rat)) := by
  have ht : 0 < k * k / (n : Rat) :=
    rat_div_pos (rat_sq_pos (Ne.symm (Rat.ne_of_lt hk))) (natCast_pos hn)
  exact iid_centered_constant8_tail law n (k * k / (n : Rat)) hn hW hmu hval hw ht

end QuantumMachineLearning.TrainabilityConcentration
