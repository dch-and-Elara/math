import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Seven.Richelot
variable {K : Type} [Field K] [CharZero K]

def original (x : K) := x * (x^4-76*x^3-306*x^2-316*x-71)
def neighbor (x : K) := x * (x^4-60*x^3+798*x^2-3852*x+297)
def sextic (u : K) := (u^2-4) * (4-3*(u^2+u-1)^2)
def slope (u : K) := -18*u^5-30*u^4+60*u^3+90*u^2-22*u-24

omit [CharZero K] in
/-- Bézout certificate valid over every characteristic-zero extension. -/
theorem bezout (u : K) :
    (977868*u^4-243372*u^3-2632314*u^2+58104*u+743522)*sextic u +
    (-162978*u^5-13764*u^4+814413*u^3+76599*u^2-622669*u-142404)*slope u =
    443608 := by unfold sextic slope; ring

theorem simple (u : K) (hu : sextic u = 0) : slope u ≠ 0 := by
  intro e
  have h := bezout u
  rw [hu,e] at h
  norm_num at h

def first (d u : K) := -3*d*(u^2-4)
def second (s u : K) := u^2+u-1+2*s/3
def delta (s : K) := 4*s/3
def determinant (d s : K) := Matrix.det
  !![12*d, 0, -3*d; -1+2*s/3, 1, 1; -1-2*s/3, 1, 1]

theorem det_formula (d s : K) : determinant d s = -3*d*delta s := by
  rw [determinant,Matrix.det_fin_three]
  simp [delta]
  ring

theorem split (d s u : K) (hs : s^2=3) :
    first d u * second s u * second (-s) u = d * sextic u := by
  unfold first second sextic
  linear_combination 4*d*(u^2-4)/3 * hs

theorem det_ne (d s : K) (hd : d ≠ 0) (hs : s^2=3) : determinant d s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  rw [det_formula, delta]
  exact mul_ne_zero (mul_ne_zero (by norm_num) hd)
    (div_ne_zero (mul_ne_zero (by norm_num) hs0) (by norm_num))

omit [CharZero K] in
theorem original_change (x : K) (h : x ≠ 1) :
    sextic (2*(1+x)/(1-x)) * (1-x)^6 = 16 * original x := by
  have h' : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  unfold sextic original
  field_simp
  ring

def bracket (f df g dg : K) := df * g - f * dg
def product (d s u : K) :=
  bracket (second (-s) u) (2*u+1) (first d u) (-6*d*u) *
  bracket (first d u) (-6*d*u) (second s u) (2*u+1) *
  bracket (second s u) (2*u+1) (second (-s) u) (2*u+1)

/-- Equation (4.5) has twist *on the left* and each bracket is divided
by the determinant. This identity retains all three factors. -/
theorem bracket_identity (d s u : K) (hs : s^2=3) :
    36^2*(12*d)^2 * product d s u =
      3 * determinant d s ^ 3 * (d * neighbor (-3*(2*u+1))) := by
  rw [det_formula]
  have h : -432 * product 1 s u = delta s * neighbor (-3*(2*u+1)) := by
    unfold product first second bracket delta neighbor
    linear_combination 9216*s*u^2*(2*u+1) * hs
  have fac : product d s u = d^2 * product 1 s u := by
    unfold product first bracket
    ring
  have sq : 3 * delta s ^ 2 = 16 := by
    unfold delta
    linear_combination 16/3 * hs
  rw [fac]
  linear_combination -432*d^4 * h + 27*d^4*delta s*neighbor (-3*(2*u+1)) * sq

theorem dual_change (d s u y : K) (hs : s^2=3) (hd : d ≠ 0) :
    3*y^2 = product d s u / (determinant d s)^3 ↔
    (36*(12*d)*y)^2 = d * neighbor (-3*(2*u+1)) := by
  rw [eq_div_iff (pow_ne_zero _ (det_ne d s hd hs))]
  have h := bracket_identity d s u hs
  constructor
  · intro he
    apply mul_left_cancel₀ (show 3 * (determinant d s)^3 ≠ 0 from
      mul_ne_zero (by norm_num) (pow_ne_zero _ (det_ne d s hd hs)))
    rw [← h,← he]
    ring
  · intro he
    apply mul_left_cancel₀ (show (36:K)^2*(12*d)^2 ≠ 0 from
      mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero (by norm_num) hd)))
    rw [h,← he]
    ring

#print axioms dual_change
#print axioms simple
#print axioms original_change
end Seven.Richelot
