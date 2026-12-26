import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace Journal.Zonal

open scoped InnerProductSpace BigOperators

def ultra (k : ℕ) (u : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => 2 * u
  | 2 => 4 * u ^ 2 - 1
  | 3 => 8 * u ^ 3 - 4 * u
  | 4 => 16 * u ^ 4 - 12 * u ^ 2 + 1
  | _ + 5 => 0

abbrev V := EuclideanSpace ℝ (Fin 4)

private def coordDot (x y : V) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private def coordSq (x : V) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

private theorem coordDot_eq (x y : V) : coordDot x y = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [Fin.sum_univ_four, Pi.star_apply, star_trivial, coordDot]
  ring

private theorem coordSq_eq (x : V) : coordSq x = ‖x‖ ^ 2 := by
  simp only [coordSq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

private abbrev Feature := ℝ × (V → ℝ)

private def kernel (q : List Feature) (x y : V) : ℝ :=
  (q.map fun (c, f) => c * f x * f y).sum

/-- A finite sum of weighted rank-one kernels is nonnegative on every
finite configuration. -/
private theorem sum_kernel_nonneg {ι : Type*} [Fintype ι] (x : ι → V)
    (q : List Feature) (hq : ∀ p ∈ q, 0 ≤ p.1) :
    0 ≤ ∑ i, ∑ j, kernel q (x i) (x j) := by
  induction q with
  | nil => simp [kernel]
  | cons p q ih =>
    obtain ⟨c, f⟩ := p
    have hc : 0 ≤ c := hq _ (List.mem_cons_self)
    have hq' : ∀ p ∈ q, 0 ≤ p.1 := fun p hp => hq p (List.mem_cons_of_mem _ hp)
    have hsum : (∑ i, ∑ j, c * f (x i) * f (x j)) = c * (∑ i, f (x i)) ^ 2 := by
      calc
        _ = ∑ i, (c * f (x i)) * (∑ j, f (x j)) := by simp only [Finset.mul_sum]
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, pow_two]
    simp only [kernel, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
    rw [hsum]
    exact add_nonneg (mul_nonneg hc (sq_nonneg _)) (ih hq')

private def features0 : List Feature := [(1, fun _ => 1)]

private def features1 : List Feature :=
  [(2, fun x => x 0), (2, fun x => x 1), (2, fun x => x 2), (2, fun x => x 3)]

/- The weighted factors diagonalize the homogeneous kernels in the
monomial coordinates of symmetric tensors. The homogeneous norm terms
implement the trace corrections. The polynomial identities below
check all coefficients directly in Lean. -/

private noncomputable def features2 : List Feature :=
  [(1 / 3, fun x => 3 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2),
   (8, fun x => x 0 * x 1),
   (8, fun x => x 0 * x 2),
   (8, fun x => x 0 * x 3),
   (2 / 3, fun x => 2 * x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2),
   (8, fun x => x 1 * x 2),
   (8, fun x => x 1 * x 3),
   (2, fun x => x 2 ^ 2 - x 3 ^ 2),
   (8, fun x => x 2 * x 3)]

private noncomputable def features3 : List Feature :=
  [(4, fun x => x 0 ^ 3 - x 0 * x 1 ^ 2 - x 0 * x 2 ^ 2 - x 0 * x 3 ^ 2),
   (4 / 5, fun x => 5 * x 0 ^ 2 * x 1 - x 1 ^ 3 - x 1 * x 2 ^ 2 - x 1 * x 3 ^ 2),
   (4 / 5, fun x => 5 * x 0 ^ 2 * x 2 - x 1 ^ 2 * x 2 - x 2 ^ 3 - x 2 * x 3 ^ 2),
   (4 / 5, fun x => 5 * x 0 ^ 2 * x 3 - x 1 ^ 2 * x 3 - x 2 ^ 2 * x 3 - x 3 ^ 3),
   (4, fun x => 2 * x 0 * x 1 ^ 2 - x 0 * x 2 ^ 2 - x 0 * x 3 ^ 2),
   (48, fun x => x 0 * x 1 * x 2),
   (48, fun x => x 0 * x 1 * x 3),
   (12, fun x => x 0 * x 2 ^ 2 - x 0 * x 3 ^ 2),
   (48, fun x => x 0 * x 2 * x 3),
   (4 / 5, fun x => 2 * x 1 ^ 3 - 3 * x 1 * x 2 ^ 2 - 3 * x 1 * x 3 ^ 2),
   (6 / 5, fun x => 4 * x 1 ^ 2 * x 2 - x 2 ^ 3 - x 2 * x 3 ^ 2),
   (6 / 5, fun x => 4 * x 1 ^ 2 * x 3 - x 2 ^ 2 * x 3 - x 3 ^ 3),
   (12, fun x => x 1 * x 2 ^ 2 - x 1 * x 3 ^ 2),
   (48, fun x => x 1 * x 2 * x 3),
   (2, fun x => x 2 ^ 3 - 3 * x 2 * x 3 ^ 2),
   (2, fun x => 3 * x 2 ^ 2 * x 3 - x 3 ^ 3)]

private noncomputable def features4 : List Feature :=
  [(1 / 5, fun x => 5 * x 0 ^ 4 - 10 * x 0 ^ 2 * x 1 ^ 2 - 10 * x 0 ^ 2 * x 2 ^ 2 - 10 * x 0 ^ 2 * x 3 ^ 2 + x 1 ^ 4 + 2 * x 1 ^ 2 * x 2 ^ 2 + 2 * x 1 ^ 2 * x 3 ^ 2 + x 2 ^ 4 + 2 * x 2 ^ 2 * x 3 ^ 2 + x 3 ^ 4),
   (8 / 5, fun x => 5 * x 0 ^ 3 * x 1 - 3 * x 0 * x 1 ^ 3 - 3 * x 0 * x 1 * x 2 ^ 2 - 3 * x 0 * x 1 * x 3 ^ 2),
   (8 / 5, fun x => 5 * x 0 ^ 3 * x 2 - 3 * x 0 * x 1 ^ 2 * x 2 - 3 * x 0 * x 2 ^ 3 - 3 * x 0 * x 2 * x 3 ^ 2),
   (8 / 5, fun x => 5 * x 0 ^ 3 * x 3 - 3 * x 0 * x 1 ^ 2 * x 3 - 3 * x 0 * x 2 ^ 2 * x 3 - 3 * x 0 * x 3 ^ 3),
   (2 / 7, fun x => 14 * x 0 ^ 2 * x 1 ^ 2 - 7 * x 0 ^ 2 * x 2 ^ 2 - 7 * x 0 ^ 2 * x 3 ^ 2 - 2 * x 1 ^ 4 - x 1 ^ 2 * x 2 ^ 2 - x 1 ^ 2 * x 3 ^ 2 + x 2 ^ 4 + 2 * x 2 ^ 2 * x 3 ^ 2 + x 3 ^ 4),
   (24 / 7, fun x => 7 * x 0 ^ 2 * x 1 * x 2 - x 1 ^ 3 * x 2 - x 1 * x 2 ^ 3 - x 1 * x 2 * x 3 ^ 2),
   (24 / 7, fun x => 7 * x 0 ^ 2 * x 1 * x 3 - x 1 ^ 3 * x 3 - x 1 * x 2 ^ 2 * x 3 - x 1 * x 3 ^ 3),
   (6 / 7, fun x => 7 * x 0 ^ 2 * x 2 ^ 2 - 7 * x 0 ^ 2 * x 3 ^ 2 - x 1 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 3 ^ 2 - x 2 ^ 4 + x 3 ^ 4),
   (24 / 7, fun x => 7 * x 0 ^ 2 * x 2 * x 3 - x 1 ^ 2 * x 2 * x 3 - x 2 ^ 3 * x 3 - x 2 * x 3 ^ 3),
   (32 / 5, fun x => 2 * x 0 * x 1 ^ 3 - 3 * x 0 * x 1 * x 2 ^ 2 - 3 * x 0 * x 1 * x 3 ^ 2),
   (48 / 5, fun x => 4 * x 0 * x 1 ^ 2 * x 2 - x 0 * x 2 ^ 3 - x 0 * x 2 * x 3 ^ 2),
   (48 / 5, fun x => 4 * x 0 * x 1 ^ 2 * x 3 - x 0 * x 2 ^ 2 * x 3 - x 0 * x 3 ^ 3),
   (96, fun x => x 0 * x 1 * x 2 ^ 2 - x 0 * x 1 * x 3 ^ 2),
   (384, fun x => x 0 * x 1 * x 2 * x 3),
   (16, fun x => x 0 * x 2 ^ 3 - 3 * x 0 * x 2 * x 3 ^ 2),
   (16, fun x => 3 * x 0 * x 2 ^ 2 * x 3 - x 0 * x 3 ^ 3),
   (2 / 35, fun x => 8 * x 1 ^ 4 - 24 * x 1 ^ 2 * x 2 ^ 2 - 24 * x 1 ^ 2 * x 3 ^ 2 + 3 * x 2 ^ 4 + 6 * x 2 ^ 2 * x 3 ^ 2 + 3 * x 3 ^ 4),
   (16 / 7, fun x => 4 * x 1 ^ 3 * x 2 - 3 * x 1 * x 2 ^ 3 - 3 * x 1 * x 2 * x 3 ^ 2),
   (16 / 7, fun x => 4 * x 1 ^ 3 * x 3 - 3 * x 1 * x 2 ^ 2 * x 3 - 3 * x 1 * x 3 ^ 3),
   (8 / 7, fun x => 6 * x 1 ^ 2 * x 2 ^ 2 - 6 * x 1 ^ 2 * x 3 ^ 2 - x 2 ^ 4 + x 3 ^ 4),
   (32 / 7, fun x => 6 * x 1 ^ 2 * x 2 * x 3 - x 2 ^ 3 * x 3 - x 2 * x 3 ^ 3),
   (16, fun x => x 1 * x 2 ^ 3 - 3 * x 1 * x 2 * x 3 ^ 2),
   (16, fun x => 3 * x 1 * x 2 ^ 2 * x 3 - x 1 * x 3 ^ 3),
   (2, fun x => x 2 ^ 4 - 6 * x 2 ^ 2 * x 3 ^ 2 + x 3 ^ 4),
   (32, fun x => x 2 ^ 3 * x 3 - x 2 * x 3 ^ 3)]

private theorem kernel0 (x y : V) : kernel features0 x y = 1 := by
  norm_num [kernel, features0]

private theorem kernel1 (x y : V) : kernel features1 x y = 2 * coordDot x y := by
  simp only [kernel, features1, coordDot, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem kernel2 (x y : V) :
    kernel features2 x y = 4 * coordDot x y ^ 2 - coordSq x * coordSq y := by
  simp only [kernel, features2, coordDot, coordSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem kernel3 (x y : V) :
    kernel features3 x y = 8 * coordDot x y ^ 3 - 4 * coordSq x * coordSq y * coordDot x y := by
  simp only [kernel, features3, coordDot, coordSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

set_option maxHeartbeats 400000 in
private theorem kernel4 (x y : V) :
    kernel features4 x y = 16 * coordDot x y ^ 4 - 12 * coordSq x * coordSq y * coordDot x y ^ 2
      + (coordSq x * coordSq y) ^ 2 := by
  simp only [kernel, features4, coordDot, coordSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

private noncomputable def features (k : ℕ) : List Feature :=
  match k with
  | 0 => features0
  | 1 => features1
  | 2 => features2
  | 3 => features3
  | 4 => features4
  | _ + 5 => []

private theorem features_nonneg (k : ℕ) (hk : k ≤ 4) :
    ∀ p ∈ features k, 0 ≤ p.1 := by
  interval_cases k <;>
    simp [features, features0, features1, features2, features3, features4] <;> norm_num

private theorem kernel_eq_ultra (k : ℕ) (hk : k ≤ 4) (x y : V) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    kernel (features k) x y = ultra k ⟪x, y⟫_ℝ := by
  interval_cases k <;>
    simp [features, ultra, kernel0, kernel1, kernel2, kernel3, kernel4, coordDot_eq, coordSq_eq, hx, hy]

/-- The first five ultraspherical kernels on the unit sphere in four
dimensions have nonnegative total mass on any finite configuration. -/
theorem ultra_nonneg_fintype {ι : Type*} [Fintype ι] (k : ℕ) (hk : k ≤ 4)
    (x : ι → V) (hu : ∀ i, ‖x i‖ = 1) : 0 ≤ ∑ i, ∑ j, ultra k ⟪x i, x j⟫_ℝ := by
  have h := sum_kernel_nonneg x (features k) (features_nonneg k hk)
  simpa only [kernel_eq_ultra k hk _ _ (hu _) (hu _)] using h

theorem ultra_nonneg (k : ℕ) (hk : k ≤ 4) (x : Fin 25 → EuclideanSpace ℝ (Fin 4))
    (hu : ∀ i, ‖x i‖ = 1) : 0 ≤ ∑ i, ∑ j, ultra k ⟪x i, x j⟫_ℝ :=
  ultra_nonneg_fintype k hk x hu

#print axioms ultra_nonneg_fintype
#print axioms ultra_nonneg

end Journal.Zonal
