import Cell.Coordinates
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Journal.Cell

open scoped BigOperators

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2
noncomputable def ψ : ℝ := φ - 1
noncomputable def cStar : ℝ := Real.sqrt 5 - 2

theorem sqrtFive_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem sqrtFive_bounds : (221 : ℝ) / 100 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor
  · by_contra! h
    nlinarith [sqrtFive_sq, Real.sqrt_nonneg (5 : ℝ),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 221 / 100 + Real.sqrt 5 by positivity)]
  · by_contra! h
    nlinarith [sqrtFive_sq,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ Real.sqrt 5 + 3 by positivity)]

theorem phi_bounds : (3 : ℝ) / 2 < φ ∧ φ < 2 := by
  unfold φ
  constructor <;> linarith [sqrtFive_bounds.1, sqrtFive_bounds.2]

theorem cStar_bounds : (21 : ℝ) / 100 < cStar ∧ cStar < 1 := by
  unfold cStar
  constructor <;> linarith [sqrtFive_bounds.1, sqrtFive_bounds.2]

theorem phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  nlinarith [sqrtFive_sq]

theorem cStar_balance : cStar + (1 - cStar) * (-ψ / 2) = 0 := by
  unfold cStar ψ φ
  nlinarith [sqrtFive_sq]

namespace Golden

noncomputable def evalAt (r : ℝ) (x : Golden) : ℝ := x.a + x.b * r

@[simp] theorem evalAt_ofInt (r : ℝ) (a : Int) : evalAt r (ofInt a) = a := by
  simp [evalAt, ofInt]

@[simp] theorem evalAt_phi (r : ℝ) : evalAt r phi = r := by simp [evalAt, phi]

@[simp] theorem evalAt_psi (r : ℝ) : evalAt r psi = r - 1 := by
  simp [evalAt, psi, sub_eq_add_neg, add_comm]

@[simp] theorem evalAt_add (r : ℝ) (x y : Golden) : evalAt r (x + y) = evalAt r x + evalAt r y := by
  change ((x.a + y.a : Int) : ℝ) + ((x.b + y.b : Int) : ℝ) * r = _
  push_cast
  unfold evalAt
  ring

@[simp] theorem evalAt_neg (r : ℝ) (x : Golden) : evalAt r (-x) = -evalAt r x := by
  change ((-x.a : Int) : ℝ) + ((-x.b : Int) : ℝ) * r = _
  push_cast
  unfold evalAt
  ring

theorem evalAt_mul {r : ℝ} (hr : r ^ 2 = r + 1) (x y : Golden) :
    evalAt r (x * y) = evalAt r x * evalAt r y := by
  change ((x.a * y.a + x.b * y.b : Int) : ℝ) +
    ((x.a * y.b + x.b * y.a + x.b * y.b : Int) : ℝ) * r = _
  push_cast
  unfold evalAt
  linear_combination -((x.b : ℝ) * (y.b : ℝ)) * hr

theorem evalAt_conjugate (x : Golden) : evalAt φ x.conjugate = evalAt (1 - φ) x := by
  unfold evalAt conjugate
  push_cast
  ring

end Golden

theorem conjugate_root_sq : (1 - φ) ^ 2 = (1 - φ) + 1 := by nlinarith [phi_sq]

/-- Divide the integer-coefficient coordinates by two after evaluating at a root. -/
noncomputable def realize (r : ℝ) (x : Four Golden) : Four ℝ :=
  x.map (fun k => Golden.evalAt r k / 2)

theorem realize_dot {r : ℝ} (hr : r ^ 2 = r + 1) (x y : Four Golden) :
    (realize r x).dot (realize r y) = Golden.evalAt r (x.dot y) / 4 := by
  simp only [realize, Four.dot, Four.map, Golden.evalAt_add, Golden.evalAt_mul hr]
  ring

noncomputable def direction (i : Fin 120) : Four ℝ := realize φ (row i)
noncomputable def conjugated (i : Fin 120) : Four ℝ := realize (1 - φ) (row i)

theorem conjugated_coordinates (i : Fin 120) :
    conjugated i = realize φ ((row i).map Golden.conjugate) := by
  simp [conjugated, realize, Four.map, Golden.evalAt_conjugate]

theorem direction_unit (i : Fin 120) : (direction i).dot (direction i) = 1 := by
  rw [direction, realize_dot phi_sq, doubled_norm]
  norm_num

theorem conjugated_unit (i : Fin 120) : (conjugated i).dot (conjugated i) = 1 := by
  rw [conjugated, realize_dot conjugate_root_sq, doubled_norm]
  norm_num

theorem direction_dot_cases {i j : Fin 120} (h : i ≠ j) :
    (direction i).dot (direction j) ∈
      ([-1, 0, 1 / 2, -(1 / 2), φ / 2, -(φ / 2), ψ / 2, -(ψ / 2)] : List ℝ) := by
  have hd := doubled_dot_cases h
  simp only [distinctDots, List.mem_cons, List.not_mem_nil, or_false] at hd
  rw [direction, direction, realize_dot phi_sq]
  rcases hd with hh | hh | hh | hh | hh | hh | hh | hh <;>
    rw [hh] <;> simp [Golden.evalAt_mul phi_sq, ψ] <;> ring_nf <;> tauto

theorem direction_injective : Function.Injective direction := by
  intro i j he
  by_contra h
  have hd := direction_dot_cases h
  rw [he, direction_unit] at hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hh | hh | hh | hh | hh | hh | hh | hh <;>
    unfold ψ at * <;> linarith [phi_bounds.1, phi_bounds.2]

theorem direction_range : Set.range direction = {x | ∃ r ∈ doubledRows, realize φ r = x} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨row i, row_mem i, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨i, hi⟩ := row_surjective_on hr
    exact ⟨i, congrArg (realize φ) hi⟩

theorem signed_axis (k : Fin 4) (s : Int) (hs : s = 1 ∨ s = -1) :
    ∃ i : Fin 120, ∀ j : Fin 4, (direction i).get j = if j = k then (s : ℝ) else 0 := by
  let coord (j : Fin 4) := if j = k then Golden.ofInt s * Golden.ofInt 2 else Golden.ofInt 0
  let r : Four Golden := ⟨coord 0, coord 1, coord 2, coord 3⟩
  have hk : k ∈ Four.indices := List.mem_ofFn.mpr ⟨k, rfl⟩
  have hs' : Golden.ofInt s ∈ signs := by rcases hs with rfl | rfl <;> simp [signs]
  have hr : r ∈ axes := List.mem_flatMap.mpr ⟨k, hk, List.mem_map.mpr ⟨_, hs', rfl⟩⟩
  obtain ⟨i, hi⟩ := row_surjective_on (show r ∈ doubledRows by simp [doubledRows, hr])
  refine ⟨i, fun j => ?_⟩
  have he (j : Fin 4) : (realize φ r).get j = Golden.evalAt φ (coord j) / 2 := by
    fin_cases j <;> rfl
  rw [direction, hi, he]
  unfold coord
  split <;> simp [Golden.evalAt_mul phi_sq]

/-- The direction set contains the signed coordinate basis and positively spans R⁴. -/
theorem direction_positive_span (x : Fin 4 → ℝ) :
    ∃ ip im : Fin 4 → Fin 120,
      ∀ j, x j = ∑ k : Fin 4,
        (max (x k) 0 * (direction (ip k)).get j +
         max (-x k) 0 * (direction (im k)).get j) := by
  choose ip hp using fun k => signed_axis k 1 (Or.inl rfl)
  choose im hm using fun k => signed_axis k (-1) (Or.inr rfl)
  refine ⟨ip, im, fun j => ?_⟩
  simp only [hp, hm, Int.cast_one, Int.cast_neg, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one, mul_neg]
  rcases le_total (x j) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -x j)]
    ring
  · rw [max_eq_left h, max_eq_right (by linarith : -x j ≤ 0)]
    ring

private theorem conjugate_neighbor_dot {i j : Fin 120} (h : i ≠ j)
    (he : (direction i).dot (direction j) = φ / 2) :
    (conjugated i).dot (conjugated j) = -ψ / 2 := by
  have hd := doubled_dot_cases h
  simp only [distinctDots, List.mem_cons, List.not_mem_nil, or_false] at hd
  rw [direction, direction, realize_dot phi_sq] at he
  rw [conjugated, conjugated, realize_dot conjugate_root_sq]
  rcases hd with hh | hh | hh | hh | hh | hh | hh | hh <;>
    rw [hh] at he ⊢ <;>
    simp [Golden.evalAt_mul phi_sq, Golden.evalAt_mul conjugate_root_sq, ψ] at he ⊢ <;>
    linarith [phi_bounds.1, phi_bounds.2]

def scaledDifference (a : ℝ) (x y : Four ℝ) : Four ℝ :=
  ⟨a * (x.x₀ - y.x₀), a * (x.x₁ - y.x₁), a * (x.x₂ - y.x₂), a * (x.x₃ - y.x₃)⟩

/-- Distinct physical centers of radius `a` at Euclidean distance strictly below two. -/
noncomputable def StrictConflict (a : ℝ) (i j : Fin 120) : Prop :=
  let d := scaledDifference a (direction i) (direction j)
  i ≠ j ∧ Real.sqrt (d.dot d) < 2

theorem scaledDifference_sq (a : ℝ) (i j : Fin 120) :
    let d := scaledDifference a (direction i) (direction j)
    d.dot d = 2 * a ^ 2 * (1 - (direction i).dot (direction j)) := by
  dsimp only [scaledDifference, Four.dot]
  have hi := direction_unit i
  have hj := direction_unit j
  unfold Four.dot at hi hj
  linear_combination a ^ 2 * hi + a ^ 2 * hj

theorem strictConflict_iff {a : ℝ} (ha : 2 < a) (ha' : a < 21 / 10)
    {i j : Fin 120} (hij : i ≠ j) :
    StrictConflict a i j ↔ (direction i).dot (direction j) = φ / 2 := by
  have hs : 0 < a ^ 2 := by positivity
  have hlo : 4 < a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ha) (show 0 < a + 2 by linarith)]
  have hhi : a ^ 2 < 8 := by
    nlinarith [mul_pos (sub_pos.mpr ha') (show 0 < 21 / 10 + a by linarith)]
  have htlo : 1 / 2 < 1 - 2 / a ^ 2 := by
    have : 2 / a ^ 2 < 1 / 2 := (div_lt_iff₀ hs).mpr (by linarith)
    linarith
  have hthi : 1 - 2 / a ^ 2 < φ / 2 := by
    have : 1 / 4 < 2 / a ^ 2 := (lt_div_iff₀ hs).mpr (by linarith)
    linarith [phi_bounds.1]
  unfold StrictConflict
  dsimp only
  rw [and_iff_right hij, Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2), scaledDifference_sq]
  have threshold (d : ℝ) : 2 * a ^ 2 * (1 - d) < (2 : ℝ) ^ 2 ↔ 1 - 2 / a ^ 2 < d := by
    rw [show 1 - 2 / a ^ 2 < d ↔ 1 - d < 2 / a ^ 2 by constructor <;> intro hd <;> linarith,
      lt_div_iff₀ hs]
    constructor <;> intro hd <;> linarith only [hd]
  rw [threshold]
  have hd := direction_dot_cases hij
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hh | hh | hh | hh | hh | hh | hh | hh <;> rw [hh] <;>
    constructor <;> intro hc <;> unfold ψ at * <;>
    first | exact hthi | rfl | linarith [phi_bounds.1, phi_bounds.2]

theorem sum_get_mul (x y : Four ℝ) : ∑ k : Fin 4, x.get k * y.get k = x.dot y := by
  simp [Fin.sum_univ_four, Four.get, Four.dot]

/-- The five coordinates used in the manuscript's orthogonal representation. -/
noncomputable def ray (i : Fin 120) : Fin 5 → ℝ :=
  Fin.cons (Real.sqrt cStar) (fun k => Real.sqrt (1 - cStar) * (conjugated i).get k)

theorem ray_dot (i j : Fin 120) :
    (∑ k : Fin 5, ray i k * ray j k) =
      cStar + (1 - cStar) * (conjugated i).dot (conjugated j) := by
  rw [Fin.sum_univ_succ]
  simp only [ray, Fin.cons_zero, Fin.cons_succ]
  rw [← sq, Real.sq_sqrt (by linarith [cStar_bounds.1] : 0 ≤ cStar), ← sum_get_mul,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = Real.sqrt (1 - cStar) ^ 2 * ((conjugated i).get k * (conjugated j).get k) := by ring
    _ = _ := by rw [Real.sq_sqrt (sub_nonneg.mpr cStar_bounds.2.le)]

theorem ray_unit (i : Fin 120) : (∑ k : Fin 5, ray i k * ray i k) = 1 := by
  rw [ray_dot, conjugated_unit]
  ring

theorem conflict_ray_orthogonal {a : ℝ} (ha : 2 < a) (ha' : a < 21 / 10)
    {i j : Fin 120} (h : StrictConflict a i j) :
    (∑ k : Fin 5, ray i k * ray j k) = 0 := by
  have he := (strictConflict_iff ha ha' h.1).mp h
  rw [ray_dot, conjugate_neighbor_dot h.1 he, cStar_balance]

#print axioms direction_injective
#print axioms direction_unit
#print axioms direction_positive_span
#print axioms strictConflict_iff
#print axioms conflict_ray_orthogonal

end Journal.Cell
