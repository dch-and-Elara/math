import Affine.ProductLoss
import Affine.LexPrefix

open scoped BigOperators
open Finset

namespace Affine.FiniteAlphabet

variable {I A B : Type*} [DecidableEq I] [CommRing A] [CommRing B]

@[instance_reducible] def pairLex (O : LinearOrder A) (P : LinearOrder B) :
    LinearOrder (A × B) :=
  let _ := O
  let _ := P
  LinearOrder.lift' (toLex : A × B ≃ A ×ₗ B) toLex.injective

omit [CommRing A] [CommRing B] in
theorem ordered_lex_head (O : I → LinearOrder A) (P : I → LinearOrder B)
    (f : (I → A × B) → ℝ) (hf : OrderedCoordinates (fun i => pairLex (O i) (P i)) f)
    (y : I → B) : OrderedCoordinates O (headSlice f y) := by
  intro i x a c hac
  have he (u : A) : zipFactors (Function.update x i u) y =
      Function.update (zipFactors x y) i (u,y i) := by
    funext j
    by_cases h : j = i <;> simp [zipFactors,h]
  simp only [headSlice, he]
  apply hf i
  let _ := O i
  let _ := P i
  change toLex (a,y i) ≤ toLex (c,y i)
  exact Prod.Lex.toLex_le_toLex.mpr ((lt_or_eq_of_le hac).imp_right fun h => ⟨h, le_rfl⟩)

omit [CommRing A] [CommRing B] in
theorem ordered_lex_tail (O : I → LinearOrder A) (P : I → LinearOrder B)
    (f : (I → A × B) → ℝ) (hf : OrderedCoordinates (fun i => pairLex (O i) (P i)) f)
    (x : I → A) : OrderedCoordinates P (tailSlice f x) := by
  intro i y a c hac
  have he (u : B) : zipFactors x (Function.update y i u) =
      Function.update (zipFactors x y) i (x i,u) := by
    funext j
    by_cases h : j = i <;> simp [zipFactors,h]
  simp only [tailSlice, he]
  apply hf i
  let _ := O i
  let _ := P i
  change toLex (x i,a) ≤ toLex (x i,c)
  exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl,hac⟩)

private theorem bool_mul_lower {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a ≤ b) : a * b = a := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num at *

variable [Fintype I] [Fintype A] [Fintype B]

private theorem bool_cross_zero (i : I) (F H : (I → B) → ℝ)
    (hF : BoolValued F) (hH : BoolValued H)
    (h : ∀ (y : I → B) (s t : B), F (stepAt i s y) ≤ H (stepAt i t y)) :
    coordinateLoss i F H = 0 ∧ coordinateLoss i H F = 0 := by
  have hm (y : I → B) (s t : B) :
      F (stepAt i s y) * H (stepAt i t y) = F (stepAt i s y) :=
    bool_mul_lower (hF _) (hH _) (h y s t)
  have h0 (y : I → B) : F y * H y = F y := by simpa using hm y 0 0
  have h1 (y : I → B) (t : B) : F y * H (stepAt i t y) = F y := by simpa using hm y 0 t
  have h2 (y : I → B) (t : B) : H y * F (stepAt i t y) = F (stepAt i t y) := by
    rw [mul_comm]; simpa using hm y t 0
  constructor
  · simp only [coordinateLoss,mul_sub,h0,h1,sub_self, Fintype.expect_const]
  · unfold coordinateLoss
    rw [expect_comm]
    have hz (r : B) : (𝔼 y, H y * (F y - F (stepAt i r y))) = 0 := by
      have h3 (y : I → B) : H y * F y = F y := (mul_comm _ _).trans (h0 y)
      simp only [mul_sub,h3,h2,expect_sub_distrib,sub_eq_zero]
      exact (Fintype.expect_equiv (Equiv.addRight (Pi.single i r : I → B))
        (fun y => F (stepAt i r y)) F (fun _ => rfl)).symm
    simp only [hz,Fintype.expect_const]

/-- Lex priority makes distinct first-symbol slices ordered across the entire tail line. -/
theorem boolean_lex_splitMoment (O : I → LinearOrder A) (P : I → LinearOrder B)
    (f : (I → A × B) → ℝ) (hf : OrderedCoordinates (fun i => pairLex (O i) (P i)) f)
    (hb : BoolValued f) : degreeMoment 1 f = splitMoment f := by
  apply splitMoment_exact
  intro x i a ha
  let _ := O i
  let _ := P i
  let D (u : A) := tailSlice f (Function.update x i u)
  have hD (u : A) : BoolValued (D u) := fun _ => hb _
  have hs (u v : A) (huv : u < v) (y : I → B) (s t : B) :
      D u (stepAt i s y) ≤ D v (stepAt i t y) := by
    have he (w : A) (r : B) :
        zipFactors (Function.update x i w) (stepAt i r y) =
          Function.update (zipFactors x y) i (w,y i + r) := by
      funext j
      by_cases h : j = i <;> simp [zipFactors,h,stepAt_update]
    unfold D tailSlice
    rw [he,he]
    apply hf i
    change toLex (u,y i + s) ≤ toLex (v,y i + t)
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl huv)
  have hne : x i ≠ x i + a := fun h => ha (add_left_cancel ((h.symm).trans (add_zero _).symm))
  rw [stepAt_update]
  have he : D (x i) = tailSlice f x := by simp [D]
  rw [← he]
  rcases lt_or_gt_of_ne hne with h|h
  · exact (bool_cross_zero i _ _ (hD _) (hD _) (hs _ _ h)).1
  · exact (bool_cross_zero i _ _ (hD _) (hD _) (hs _ _ h)).2

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.boolean_lex_splitMoment
