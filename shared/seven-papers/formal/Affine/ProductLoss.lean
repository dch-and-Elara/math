import Affine.CoordinateLoss

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

variable {I A B : Type*} [Fintype I] [DecidableEq I]
  [CommRing A] [CommRing B] [Fintype A] [Fintype B]

def zipFactors (x : I → A) (y : I → B) (i : I) := (x i,y i)

def headSlice (f : (I → A × B) → ℝ) (y : I → B) (x : I → A) := f (zipFactors x y)
def tailSlice (f : (I → A × B) → ℝ) (x : I → A) (y : I → B) := f (zipFactors x y)

omit [Fintype I] [Fintype A] [Fintype B] in
theorem stepAt_zip (x : I → A) (y : I → B) (i : I) (a : A) (b : B) :
    stepAt i (a,b) (zipFactors x y) = zipFactors (stepAt i a x) (stepAt i b y) := by
  funext k
  by_cases h : k = i <;> simp [stepAt_update,zipFactors,h]

/-- Split the loss exactly. Terms with two different first-symbol values
    are bilinear losses of two different tail slices. -/
theorem coordinateLoss_product (i : I) (f : (I → A × B) → ℝ) :
    coordinateLoss i f f =
      (𝔼 y, coordinateLoss i (headSlice f y) (headSlice f y)) +
      𝔼 x, 𝔼 a, coordinateLoss i (tailSlice f x) (tailSlice f (stepAt i a x)) := by
  unfold coordinateLoss
  rw [mean_factors,expect_comm (univ : Finset (I → B)) (univ : Finset (I → A)),
    ← expect_add_distrib]
  apply expect_congr rfl
  intro x _
  rw [expect_comm (univ : Finset A) (univ : Finset (I → B)),← expect_add_distrib]
  apply expect_congr rfl
  intro y _
  rw [mean_prod, ← expect_add_distrib]
  apply expect_congr rfl
  intro a _
  change (𝔼 b, f (zipFactors x y) *
    (f (zipFactors x y) - f (stepAt i (a,b) (zipFactors x y)))) = _
  rw [← Fintype.expect_const (ι := B)
    (headSlice f y x * (headSlice f y x - headSlice f y (stepAt i a x))), ← expect_add_distrib]
  apply expect_congr rfl
  intro b _
  rw [stepAt_zip]
  unfold headSlice tailSlice
  ring

theorem average_ge_zero_term (q : A → ℝ) (hq : ∀ a, 0 ≤ q a) :
    q 0 / (Fintype.card A : ℝ) ≤ 𝔼 a, q a := by
  rw [Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (single_le_sum (fun a _ => hq a) (mem_univ 0)) (by positivity)

theorem average_eq_zero_term (q : A → ℝ) (hq : ∀ a, a ≠ 0 → q a = 0) :
    (𝔼 a, q a) = q 0 / (Fintype.card A : ℝ) := by
  classical
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single_of_mem 0 (mem_univ _) (fun a _ ha => hq a ha)]

noncomputable def splitMoment (f : (I → A × B) → ℝ) :=
  (𝔼 y, degreeMoment 1 (headSlice f y)) +
    (𝔼 x, degreeMoment 1 (tailSlice f x)) / (Fintype.card A : ℝ)

theorem splitMoment_sum (f : (I → A × B) → ℝ) :
    splitMoment f = ∑ i, ((𝔼 y, coordinateLoss i (headSlice f y) (headSlice f y)) +
      𝔼 x, coordinateLoss i (tailSlice f x) (tailSlice f x) / (Fintype.card A : ℝ)) := by
  simp only [splitMoment,degreeMoment_one_loss,sum_add_distrib,expect_sum_comm,
    ← expect_div, ← sum_div]

theorem splitMoment_lower (f : (I → A × B) → ℝ)
    (h : ∀ (x x' : I → A) (i : I), 0 ≤ coordinateLoss i (tailSlice f x) (tailSlice f x')) :
    splitMoment f ≤ degreeMoment 1 f := by
  rw [splitMoment_sum,degreeMoment_one_loss]
  apply sum_le_sum
  intro i _
  rw [coordinateLoss_product]
  apply add_le_add le_rfl
  apply expect_le_expect
  intro x _
  simpa only [stepAt_zero] using average_ge_zero_term
    (fun a => coordinateLoss i (tailSlice f x) (tailSlice f (stepAt i a x))) (fun a => h _ _ _)

theorem splitMoment_exact (f : (I → A × B) → ℝ)
    (h : ∀ (x : I → A) (i : I) (a : A), a ≠ 0 →
      coordinateLoss i (tailSlice f x) (tailSlice f (stepAt i a x)) = 0) :
    degreeMoment 1 f = splitMoment f := by
  rw [splitMoment_sum,degreeMoment_one_loss]
  apply sum_congr rfl
  intro i _
  rw [coordinateLoss_product]
  congr 1
  apply expect_congr rfl
  intro x _
  simpa only [stepAt_zero] using average_eq_zero_term
    (fun a => coordinateLoss i (tailSlice f x) (tailSlice f (stepAt i a x))) (h x i)

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.coordinateLoss_product
#print axioms Affine.FiniteAlphabet.splitMoment_lower
#print axioms Affine.FiniteAlphabet.splitMoment_exact
