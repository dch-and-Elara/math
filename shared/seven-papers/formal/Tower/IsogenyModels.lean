import Tower.Richelot
import Descent.GlobalCurve

namespace Seven.Tower.Isogeny
open Seven.Descent Seven.Descent.Global Seven.Richelot Polynomial
noncomputable section

section Models
variable {k : Type} [Field k] [CharZero k]

/-- Monic factors of the two quartics over the common field of pairs. -/
def pairQuadratic (a : Side) (s x : k) : k :=
  match a with
  | .J => x^2 - (38-24*s)*x - 11 + 8*s
  | .B => x^2 - (30+8*s)*x + 45 - 24*s

omit [CharZero k] in
theorem pair_product (a : Side) {s : k} (hs : s^2 = 3) (x : k) :
    pairQuadratic a s x * pairQuadratic a (-s) x = a.quartic x := by
  cases a
  · unfold pairQuadratic Side.quartic
    linear_combination -(24*x+8)^2 * hs
  · unfold pairQuadratic Side.quartic
    linear_combination -(8*x+24)^2 * hs

theorem source_pair {s x : k} (hs : s^2 = 3) (hx : x ≠ 1) :
    (1-x)^2 * second s (2*(1+x)/(1-x)) =
      (1+2*s/3)*pairQuadratic .J s x := by
  have h : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have e : (1-x)^2 * second s (2*(1+x)/(1-x)) =
      x^2+10*x+5+(2*s/3)*(1-x)^2 := by
    unfold second
    field_simp [h]
    ring
  rw [e]
  unfold pairQuadratic
  linear_combination -(16*x+16/3) * hs

theorem target_pair (d s u : k) :
    -12 * Richelot.bracket (first d u) (-6*d*u) (second s u) (2*u+1) =
      d * pairQuadratic .B s (-3*(2*u+1)) := by
  unfold Richelot.bracket first second pairQuadratic
  ring

omit [CharZero k] in
theorem target_rational_pair (s u : k) :
    Richelot.bracket (second s u) (2*u+1) (second (-s) u) (2*u+1) =
      -Richelot.delta s * (2*u+1) := by
  unfold Richelot.bracket second Richelot.delta
  ring

theorem source_change (d x y : k) (hx : x ≠ 1) :
    (4*y/(1-x)^3)^2 = d * sextic (2*(1+x)/(1-x)) ↔
      y^2 = d * original x := by
  have h : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have e := original_change x hx
  have scale : (4*y/(1-x)^3)^2*(1-x)^6 = 16*y^2 := by
    field_simp [h]
    ring
  have orig : (d * sextic (2*(1+x)/(1-x)))*(1-x)^6 = 16*(d*original x) := by
    rw [mul_assoc,e]
    ring
  constructor
  · intro he
    rw [he,orig] at scale
    exact mul_left_cancel₀ (by norm_num : (16:k) ≠ 0) scale.symm
  · intro he
    apply mul_right_cancel₀ (pow_ne_zero 6 h)
    rw [scale,orig,he]

/-- The published quotient has the discriminant class on the left. -/
theorem target_change (d s u y : k) (hs : s^2 = 3) (hd : d ≠ 0) :
    3*y^2 = product d s u / (determinant d s)^3 ↔
      (36*(12*d)*y)^2 = d * neighbor (-3*(2*u+1)) :=
  dual_change d s u y hs hd

end Models

theorem pair_theta (a : Side) :
    pairQuadratic a (rad a) (theta a) = 0 := by
  cases a <;> decide +kernel

theorem pair_three (a : Side) : (rad a)^2 = 3 := by
  cases a <;> decide +kernel

theorem pair_one_ne (a : Side) : theta a ≠ 1 := by
  cases a <;> decide +kernel

section Polynomial
variable {k : Type} [Field k] [CharZero k]

def sexticPoly (d : k) : k[X] :=
  C d * ((X^2-4) * (4-3*(X^2+X-1)^2))

theorem sexticPoly_degree (d : k) (hd : d ≠ 0) : (sexticPoly d).natDegree = 6 := by
  unfold sexticPoly
  rw [natDegree_C_mul hd]
  compute_degree!

theorem sexticPoly_separable (d : k) (hd : d ≠ 0) : (sexticPoly d).Separable := by
  let P : k[X] := (X^2-4) * (4-3*(X^2+X-1)^2)
  let A : k[X] := 977868*X^4-243372*X^3-2632314*X^2+58104*X+743522
  let B : k[X] := -162978*X^5-13764*X^4+814413*X^3+76599*X^2-622669*X-142404
  have h : A*P+B*P.derivative = C (443608:k) := by
    simp only [A,B,P,derivative_mul,derivative_add,derivative_sub,derivative_pow,
      derivative_X,derivative_one,derivative_ofNat,C_ofNat]
    simp only [C_eq_natCast]
    ring
  have hd' : d*443608 ≠ 0 := mul_ne_zero hd (by norm_num)
  refine ⟨C ((d*443608)⁻¹) * A,C ((d*443608)⁻¹) * B,?_⟩
  change _ * (C d * P) + _ * (C d * P).derivative = 1
  rw [derivative_C_mul]
  calc
    _ = C ((d*443608)⁻¹) * (C d * (A*P+B*P.derivative)) := by ring
    _ = _ := by rw [h,← C_mul,← C_mul,inv_mul_cancel₀ hd',C_1]

end Polynomial
end

end Seven.Tower.Isogeny
