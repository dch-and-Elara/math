import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Finset Matrix
set_option linter.unusedSectionVars false

namespace Affine

abbrev Bit := ZMod 2
abbrev Cube (ι : Type*) := ι → Bit

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

def sign (x : Bit) : ℝ := if x = 0 then -1 else 1

@[simp] theorem sign_zero : sign 0 = -1 := rfl
@[simp] theorem sign_one : sign 1 = 1 := rfl

@[simp] theorem sign_flip (x : Bit) : sign (x + 1) = - sign x := by
  rcases bit_cases x with rfl | rfl <;> simp [show (1 : Bit) + 1 = 0 by decide]

@[simp] theorem bit_add_self (x : Bit) : x + x = 0 := by
  rcases bit_cases x with rfl | rfl <;> simp [show (1 : Bit) + 1 = 0 by decide]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def axis (i : ι) : Cube ι := Pi.single i 1

@[simp] theorem axis_same (i : ι) : axis i i = 1 := by simp [axis]
@[simp] theorem axis_other {i j : ι} (h : j ≠ i) : axis i j = 0 := by simp [axis, h]

def IsIncreasing (f : Cube ι → ℝ) : Prop :=
  ∀ (x : Cube ι) (i : ι), x i = 0 → f x ≤ f (x + axis i)

def IsIncreasingBool (f : Cube ι → Bool) : Prop :=
  ∀ (x : Cube ι) (i : ι), x i = 0 → f x ≤ f (x + axis i)

theorem increasing_threshold {f : Cube ι → ℝ} (hf : IsIncreasing f) (t : ℝ) :
    IsIncreasingBool (fun x => decide (t ≤ f x)) := by
  intro x i hi
  by_cases h : t ≤ f x
  · simp [h, h.trans (hf x i hi)]
  · simp [h]

def affine (A : Matrix ι ι Bit) (b : Cube ι) (x : Cube ι) : Cube ι := A *ᵥ x + b

theorem affine_add (A : Matrix ι ι Bit) (b x d : Cube ι) :
    affine A b (x + d) = affine A b x + A *ᵥ d := by
  unfold affine
  rw [mulVec_add]
  abel

@[simp] theorem mulVec_axis (A : Matrix ι ι Bit) (i j : ι) :
    (A *ᵥ axis j) i = A i j := by
  classical
  rw [mulVec, dotProduct, Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp

theorem support_matching (A : Matrix ι ι Bit) (hA : A.det ≠ 0) :
    ∃ e : Equiv.Perm ι, ∀ i, A i (e i) = 1 := by
  classical
  by_contra! h
  apply hA
  rw [Matrix.det_apply]
  apply sum_eq_zero
  intro e he
  obtain ⟨j, hj⟩ := h e.symm
  have hz : A j (e.symm j) = 0 := (bit_cases _).resolve_right hj
  have hp : (∏ i, A (e i) i) = 0 := by
    apply Finset.prod_eq_zero (mem_univ (e.symm j))
    simpa using hz
  simp [hp]

theorem mulVec_cancel_inverse (A : Matrix ι ι Bit) (hA : A.det ≠ 0) (x : Cube ι) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]

theorem mulVec_inverse_cancel (A : Matrix ι ι Bit) (hA : A.det ≠ 0) (x : Cube ι) :
    A *ᵥ (A⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA), one_mulVec]

noncomputable def affineEquiv (A : Matrix ι ι Bit) (b : Cube ι) (hA : A.det ≠ 0) :
    Equiv.Perm (Cube ι) where
  toFun := affine A b
  invFun x := A⁻¹ *ᵥ (x - b)
  left_inv x := by simp [affine, mulVec_cancel_inverse A hA]
  right_inv x := by simp [affine, mulVec_inverse_cancel A hA]

#print axioms support_matching

end Affine


