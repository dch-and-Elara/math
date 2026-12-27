import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-! The integral character table of `(Z/2)^n`. The dual is enumerated by
coordinate evaluations, so completeness does not rely on a dimension count. -/

namespace Seven.Characters

open Finset
open scoped BigOperators

abbrev Bit := ZMod 2
abbrev Cube (n : ℕ) := Fin n → Bit

variable {n : ℕ}

theorem bit_cases (a : Bit) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem bit_add_self (a : Bit) : a + a = 0 := by
  fin_cases a <;> decide

@[simp] theorem cube_add_self (a : Cube n) : a + a = 0 := by
  funext i
  exact bit_add_self (a i)

@[simp] theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube, ZMod.card]

def basis (i : Fin n) : Cube n := Pi.single i 1

def dot (a g : Cube n) : Bit := ∑ i, a i * g i

theorem dot_symm (a g : Cube n) : dot a g = dot g a := by
  simp only [dot, mul_comm]

theorem dot_add_left (a b g : Cube n) : dot (a+b) g = dot a g + dot b g := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

theorem dot_add_right (a g h : Cube n) : dot a (g+h) = dot a g + dot a h := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

@[simp] theorem dot_zero_left (g : Cube n) : dot 0 g = 0 := by simp [dot]
@[simp] theorem dot_zero_right (g : Cube n) : dot g 0 = 0 := by simp [dot]

@[simp] theorem dot_basis_right (a : Cube n) (i : Fin n) : dot a (basis i) = a i := by
  unfold dot
  rw [sum_eq_single i]
  · simp [basis]
  · intro j _ hj
    simp [basis, Pi.single_eq_of_ne hj]
  · simp

def dotCharacter (a : Cube n) : Cube n →+ Bit where
  toFun := dot a
  map_zero' := dot_zero_right a
  map_add' := dot_add_right a

theorem cube_sum_basis (g : Cube n) :
    (∑ i, if g i = 0 then 0 else basis i) = g := by
  funext j
  change Pi.evalAddMonoidHom (fun _ : Fin n ↦ Bit) j (∑ i, if g i = 0 then 0 else basis i) = _
  rw [map_sum]
  change (∑ i, (if g i = 0 then (0 : Cube n) else basis i) j) = g j
  rw [sum_eq_single j]
  · rcases bit_cases (g j) with h | h <;> simp [h, basis]
  · intro i _ hij
    by_cases h : g i = 0 <;> simp [h, basis, Pi.single_eq_of_ne (Ne.symm hij)]
  · simp

theorem dot_character_complete (χ : Cube n →+ Bit) (g : Cube n) :
    dot (fun i ↦ χ (basis i)) g = χ g := by
  calc
    _ = ∑ i, χ (if g i = 0 then 0 else basis i) := by
      apply sum_congr rfl
      intro i _
      rcases bit_cases (g i) with h | h <;> simp [h]
    _ = _ := by rw [← map_sum, cube_sum_basis]

/-- Every binary additive character occurs at exactly one row. -/
def binaryDualEquiv (n : ℕ) : Cube n ≃ (Cube n →+ Bit) where
  toFun := dotCharacter
  invFun χ i := χ (basis i)
  left_inv a := funext fun i ↦ dot_basis_right a i
  right_inv χ := AddMonoidHom.ext fun g ↦ dot_character_complete χ g

def sign (a : Bit) : ℤ := if a = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by decide
@[simp] theorem sign_one : sign 1 = -1 := by decide

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  fin_cases a <;> fin_cases b <;> decide

theorem sign_injective : Function.Injective sign := by
  intro a b h
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    first | rfl | (simp only [sign_zero, sign_one] at h; omega)

def entry (a g : Cube n) : ℤ := sign (dot a g)

theorem entry_symm (a g : Cube n) : entry a g = entry g a := by
  rw [entry, entry, dot_symm]

@[simp] theorem entry_zero_right (a : Cube n) : entry a 0 = 1 := by simp [entry]

/-- Completeness also holds for characters written with integral signs. -/
theorem signed_character_complete (χ : Cube n → ℤ) (h0 : χ 0 = 1)
    (hadd : ∀ x y, χ (x+y) = χ x * χ y)
    (hs : ∀ x, χ x = 1 ∨ χ x = -1) :
    ∃! a, ∀ g, entry a g = χ g := by
  let c (g : Cube n) : Bit := if χ g = 1 then 0 else 1
  have hc g : sign (c g) = χ g := by
    rcases hs g with h | h <;> simp [c, h]
  let B : Cube n →+ Bit :=
    { toFun := c
      map_zero' := by simp [c, h0]
      map_add' := fun a b ↦ sign_injective (by rw [sign_add, hc, hc, hc, hadd]) }
  let a := (binaryDualEquiv n).symm B
  have ha : (binaryDualEquiv n) a = B := (binaryDualEquiv n).apply_symm_apply B
  refine ⟨a, fun g ↦ ?_, fun b hb ↦ ?_⟩
  · change sign (((binaryDualEquiv n) a) g) = _
    rw [ha]
    exact hc g
  · apply (binaryDualEquiv n).injective
    rw [ha]
    apply AddMonoidHom.ext
    intro g
    exact sign_injective ((hb g).trans (hc g).symm)

/-- Sum of a row, or equivalently of a column. For a nontrivial row a
single coordinate translation negates all its entries. -/
theorem sum_entry (a : Cube n) :
    ∑ g : Cube n, entry a g = if a = 0 then (2:ℤ)^n else 0 := by
  classical
  by_cases h : a = 0
  · subst a
    simp [entry, sum_const]
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, a i ≠ 0 := by
      by_contra! H
      exact h (funext H)
    have h1 : a i = 1 := (bit_cases (a i)).resolve_left hi
    have he := Fintype.sum_equiv (Equiv.addRight (basis i))
      (fun g ↦ entry a (g+basis i)) (entry a) (fun _ ↦ rfl)
    simp only [entry, dot_add_right, dot_basis_right, h1, sign_add, sign_one,
      mul_neg_one, sum_neg_distrib] at he
    rw [ite_eq_right h]
    change (∑ g : Cube n, sign (dot a g)) = 0
    omega

theorem sum_entry_column (g : Cube n) :
    ∑ a : Cube n, entry a g = if g = 0 then (2:ℤ)^n else 0 := by
  simpa only [entry_symm _ g] using sum_entry g

theorem rows_orthogonal (a b : Cube n) :
    ∑ g : Cube n, entry a g * entry b g = if a = b then (2:ℤ)^n else 0 := by
  classical
  simp_rw [entry, ← sign_add, ← dot_add_left]
  change (∑ g, entry (a+b) g) = _
  rw [sum_entry]
  have he : a+b = 0 ↔ a=b :=
    ⟨fun h ↦ add_right_cancel (h.trans (cube_add_self b).symm),
      fun h ↦ h ▸ cube_add_self a⟩
  simp only [he]

theorem columns_orthogonal (g h : Cube n) :
    ∑ a : Cube n, entry a g * entry a h = if g = h then (2:ℤ)^n else 0 := by
  simpa only [entry_symm _ g, entry_symm _ h] using rows_orthogonal g h

def table (n : ℕ) : Matrix (Cube n) (Cube n) ℤ := entry

theorem table_mul_transpose (n : ℕ) :
    table n * (table n).transpose = Matrix.diagonal (fun _ : Cube n ↦ (2:ℤ)^n) := by
  ext a b
  exact rows_orthogonal a b

theorem table_transpose_mul (n : ℕ) :
    (table n).transpose * table n = Matrix.diagonal (fun _ : Cube n ↦ (2:ℤ)^n) := by
  ext g h
  exact columns_orthogonal g h

end Seven.Characters
