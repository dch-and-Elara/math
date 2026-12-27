import Affine.FactorEnergy

open scoped BigOperators
open Finset Matrix

namespace Affine.FiniteAlphabet

variable {I R : Type*} [Fintype I] [DecidableEq I] [Fintype R] [CommRing R]

def stepAt (i : I) (r : R) (x : I → R) : I → R := x + Pi.single i r

omit [Fintype I] [Fintype R] in
theorem stepAt_update (i : I) (r : R) (x : I → R) :
    stepAt i r x = Function.update x i (x i + r) := by
  funext j
  by_cases h : j = i <;> simp [stepAt,h]

omit [Fintype I] [Fintype R] in
@[simp] theorem stepAt_zero (i : I) (x : I → R) : stepAt i 0 x = x := by simp [stepAt]

/-- Bilinear loss under independent replacement of coordinate i, parametrized by a shift. -/
noncomputable def coordinateLoss (i : I) (f h : (I → R) → ℝ) : ℝ :=
  𝔼 x, 𝔼 r, f x * (h x - h (stepAt i r x))

theorem coordinateLoss_self (i : I) (f : (I → R) → ℝ) :
    coordinateLoss i f f = energy univ f - energy (univ.erase i) f := by
  rw [energy_resampling_pair,energy_resampling_pair,← expect_sub_distrib]
  apply expect_congr rfl
  intro x _
  have hu (y : I → R) : splice univ x y = x := by funext j; simp [splice]
  have he (y : I → R) : splice (univ.erase i) x y = Function.update x i (y i) := by
    funext j
    by_cases hj : j = i <;> simp [splice,hj]
  simp only [hu,he,← expect_sub_distrib,← mul_sub]
  rw [mean_coordinate i (fun t => f x * (f x - f (Function.update x i t)))]
  exact Fintype.expect_equiv (Equiv.addLeft (x i)) _ _ (fun r => by rw [stepAt_update]; rfl)

theorem degreeMoment_one_loss (f : (I → R) → ℝ) :
    degreeMoment 1 f = ∑ i, coordinateLoss i f f := by
  simp only [coordinateLoss_self,degreeMoment_one_complements]

/-- After an invertible affine change the shift is the corresponding matrix column. -/
theorem coordinateLoss_affine_nonneg (L : Matrix I I R) (b : I → R) (hL : IsUnit L.det)
    (ord : I → LinearOrder R) (f h : (I → R) → ℝ)
    (hf : OrderedCoordinates ord f) (hh : OrderedCoordinates ord h) (i : I) :
    0 ≤ coordinateLoss i (f ∘ affineMap L b) (h ∘ affineMap L b) := by
  unfold coordinateLoss
  rw [expect_comm]
  apply expect_nonneg
  intro r _
  let d := L *ᵥ Pi.single i r
  have he (x : I → R) : affineMap L b (stepAt i r x) = affineMap L b x + d := by
    simp only [stepAt,affineMap,mulVec_add,d]
    abel
  simp only [Function.comp_apply,he]
  rw [Fintype.expect_equiv (affineBijection L b hL)
    (fun x => f (affineMap L b x) * (h (affineMap L b x) - h (affineMap L b x + d)))
    (fun y => f y * (h y - h (y + d))) (fun x => rfl)]
  simp only [mul_sub,expect_sub_distrib,sub_nonneg]
  exact product_correlation_rearrange ord f h hf hh d

end Affine.FiniteAlphabet

#print axioms Affine.FiniteAlphabet.degreeMoment_one_loss
#print axioms Affine.FiniteAlphabet.coordinateLoss_affine_nonneg
