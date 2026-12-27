import Affine.Peeling

open scoped BigOperators
open Finset Matrix

namespace Affine

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem real_fixed_of_alignment (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (hd : ∀ i, A i i = 1) (f : Cube ι → ℝ) (hf : IsIncreasing f)
    (hal : ∀ j i, Allowed A j i → Align f (fun x => affine A b x j) i) :
    f ∘ affine A b = f := by
  have thresholds (t : ℝ) := aligned_bool_fixed A b hA hd
    (fun x => decide (t ≤ f x)) (increasing_threshold hf t)
    (fun j i h x hx => hal j i h x (fun e => hx (congrArg (fun v : ℝ => decide (t ≤ v)) e)))
  funext x
  change f (affine A b x) = f x
  have h (t : ℝ) : (t ≤ f (affine A b x)) ↔ (t ≤ f x) := by
    have ht := congrFun (thresholds t) x
    exact decide_eq_decide.mp ht
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

noncomputable def inverseOffset (A : Matrix ι ι Bit) (b : Cube ι) : Cube ι :=
  -(A⁻¹ *ᵥ b)

theorem affine_inverse_det (A : Matrix ι ι Bit) (hA : A.det ≠ 0) : A⁻¹.det ≠ 0 := by
  intro h
  simpa [h] using det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.mpr hA)

theorem affine_cancel (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0) (x : Cube ι) :
    affine A b (affine A⁻¹ (inverseOffset A b) x) = x := by
  simp [affine, inverseOffset, mulVec_add, mulVec_neg, mulVec_inverse_cancel A hA]

theorem levelOne_eq_of_both_increasing (A : Matrix ι ι Bit) (b : Cube ι)
    (hA : A.det ≠ 0) (f : Cube ι → ℝ) (hf : IsIncreasing f)
    (hg : IsIncreasing (f ∘ affine A b)) : levelOne (f ∘ affine A b) = levelOne f := by
  have he : (f ∘ affine A b) ∘ affine A⁻¹ (inverseOffset A b) = f := by
    funext x
    simp only [Function.comp_apply, affine_cancel A b hA]
  refine le_antisymm ?_ (levelOne_comparison A b hA f hg)
  have hh := levelOne_comparison A⁻¹ (inverseOffset A b) (affine_inverse_det A hA)
    (f ∘ affine A b) (by rw [he]; exact hf)
  rwa [he] at hh

theorem diagonal_fixed_of_levelOne_eq (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0)
    (hd : ∀ i, A i i = 1) (g : Cube ι → ℝ)
    (hg : ∀ i, 0 ≤ corr g (fun x => x i)) (hf : IsIncreasing (g ∘ affine A b))
    (he : levelOne g = levelOne (g ∘ affine A b)) : g ∘ affine A b = g := by
  have fixed := real_fixed_of_alignment A b hA hd (g ∘ affine A b) hf
    (fun j i h => align_allowed_of_levelOne_eq A b hA g hf hg he h)
  funext y
  obtain ⟨x, hx⟩ := (affineEquiv A b hA).surjective y
  change affine A b x = y at hx
  have he' := congrFun fixed x
  change g (affine A b (affine A b x)) = g (affine A b x) at he'
  rwa [hx] at he'

/-- The diagonal-one conclusion of manuscript 2246, Theorem 2. -/
theorem monotone_affine_diagonal_fixed (A : Matrix ι ι Bit) (b : Cube ι)
    (hA : A.det ≠ 0) (hd : ∀ i, A i i = 1) (f : Cube ι → ℝ) (hf : IsIncreasing f)
    (hg : IsIncreasing (f ∘ affine A b)) : f ∘ affine A b = f :=
  diagonal_fixed_of_levelOne_eq A b hA hd f (corr_native_nonneg f hf) hg
    (levelOne_eq_of_both_increasing A b hA f hf hg).symm

def coord (e : Equiv.Perm ι) : Equiv.Perm (Cube ι) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem coord_flip (e : Equiv.Perm ι) (x : Cube ι) (i : ι) :
    coord e (x + axis i) = coord e x + axis (e.symm i) := by
  funext j
  by_cases h : j = e.symm i
  · subst j
    change x (e (e.symm i)) + axis i (e (e.symm i)) =
      x (e (e.symm i)) + axis (e.symm i) (e.symm i)
    simp
  · have hj : e j ≠ i := fun he => h (e.eq_symm_apply.mpr he)
    change x (e j) + axis i (e j) = x (e j) + axis (e.symm i) j
    simp [h, hj]

theorem increasing_coord {f : Cube ι → ℝ} (hf : IsIncreasing f) (e : Equiv.Perm ι) :
    IsIncreasing (f ∘ coord e) := by
  intro x i hx
  change f (coord e x) ≤ f (coord e (x + axis i))
  rw [coord_flip]
  exact hf _ _ (by change x (e (e.symm i)) = 0; simpa using hx)

theorem affine_permute_columns (A : Matrix ι ι Bit) (b : Cube ι)
    (e : Equiv.Perm ι) (x : Cube ι) :
    affine (A.submatrix id e) b x = affine A b (coord e.symm x) := by
  funext i
  simp only [affine, Pi.add_apply, mulVec, dotProduct]
  congr 1
  trans ∑ j, A i (e j) * (coord e.symm x) (e j)
  · apply sum_congr rfl
    intro j _
    change A i (e j) * x j = A i (e j) * x (e.symm (e j))
    rw [e.symm_apply_apply]
  · exact Equiv.sum_comp e (fun j => A i j * (coord e.symm x) j)

theorem permute_columns_det_ne_zero (A : Matrix ι ι Bit) (e : Equiv.Perm ι)
    (hA : A.det ≠ 0) : (A.submatrix id e).det ≠ 0 := by
  rw [det_permute']
  have hu := Units.ne_zero (Equiv.Perm.sign e |>.map (Int.castRingHom Bit).toMonoidHom)
  exact mul_ne_zero hu hA

/-- The coordinate-permutation conclusion of manuscript 2246, Theorem 2. -/
theorem monotone_affine_rigidity (A : Matrix ι ι Bit) (b : Cube ι)
    (hA : A.det ≠ 0) (f : Cube ι → ℝ) (hf : IsIncreasing f)
    (hg : IsIncreasing (f ∘ affine A b)) :
    ∃ e : Equiv.Perm ι, f ∘ affine A b = f ∘ coord e := by
  obtain ⟨e, he⟩ := support_matching A hA
  have hcomp : f ∘ affine (A.submatrix id e) b = (f ∘ affine A b) ∘ coord e.symm := by
    funext x
    exact congrArg f (affine_permute_columns A b e x)
  have hd : ∀ i, A.submatrix id e i i = 1 := he
  have hincr : IsIncreasing (f ∘ affine (A.submatrix id e) b) := by
    rw [hcomp]
    exact increasing_coord hg e.symm
  have hfix := monotone_affine_diagonal_fixed (A.submatrix id e) b
    (permute_columns_det_ne_zero A e hA) hd f hf hincr
  rw [hcomp] at hfix
  refine ⟨e, ?_⟩
  funext x
  have h := congrFun hfix (coord e x)
  change f (affine A b (coord e.symm (coord e x))) = f (coord e x) at h
  have hcancel : coord e.symm (coord e x) = x := by funext i; simp [coord]
  rwa [hcancel] at h

#print axioms monotone_affine_diagonal_fixed
#print axioms monotone_affine_rigidity

end Affine

