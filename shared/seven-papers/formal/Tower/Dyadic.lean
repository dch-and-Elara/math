import Tower.LocalLifts

namespace Seven.Tower.Seed
open Polynomial PadicInt
noncomputable section
local instance dyadicPrimeTwo : Fact (Nat.Prime 2) := ⟨by norm_num⟩

def cub (t : ℤ_[2]) :=
  531441*t^3-36157671*t^2+749520135*t-4981112929

/-- Rescale the cubic at -3 by 2^7 and divide by 2^9 to expose
a simple residue root. -/
theorem dyadic_cubic :
    ∃ t : ℤ_[2], cub t = 0 ∧ PadicInt.toZModPow 7 t = -3 ∧
      ∃ s : ℤ_[2], t = 13*s^2 ∧ IsUnit s := by
  let R : ℤ[X] := 2176782336*X^3-1310100480*X^2+245203767*X-14784065
  obtain ⟨w,hw,_⟩ := lift_root (p:=2) R 1 (by norm_num [R])
    (by norm_num [R,derivative_mul,derivative_pow])
  let t := -3+128*w
  have he : cub t = 0 := by
    simp only [R,map_sub,map_add,map_mul,map_ofNat,map_pow,aeval_X] at hw
    unfold cub t
    linear_combination 512*hw
  let F : ℤ_[2][X] := 26*X^2+13*X+2-C (16*w)
  have h₁ : ‖aeval (0:ℤ_[2]) F‖ < 1 := by
    rw [← toZMod_eq_zero]
    simp [F,map_ofNat, show (2:ZMod 2)=0 by decide,show (16:ZMod 2)=0 by decide]
  have h₂ : ‖aeval (0:ℤ_[2]) F.derivative‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,← toZMod_eq_zero]
    norm_num [F,derivative_mul,derivative_pow,map_ofNat]
    <;> decide
  obtain ⟨y,hy,_⟩ := hensels_lemma (F:=F) (a:=(0:ℤ_[2])) (by rw [h₂,one_pow]; exact h₁)
  refine ⟨t,he,?_,1+4*y,?_,?_⟩
  · have hz : (128 : ZMod (2^7)) = 0 := by decide
    simp [t,map_ofNat,hz]
  · simp only [F,map_sub,map_add,map_mul,map_ofNat,map_pow,aeval_X,aeval_C] at hy
    unfold t
    linear_combination -8*hy
  · apply PadicInt.isUnit_iff.mpr
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,← toZMod_eq_zero]
    have hz : (4:ZMod 2) = 0 := by decide
    simp [map_ofNat,hz]

theorem dyadic_ratio :
    ∃ r : ℤ_[2], 19*r^2 = 1027 ∧ PadicInt.toZModPow 3 r = 1 ∧
      PadicInt.toZModPow 11 (-262656*r-10621440) = 1024 := by
  let R : ℤ[X] := 76*X^2+19*X-63
  obtain ⟨w,hw,_⟩ := lift_root (p:=2) R 1 (by norm_num [R])
    (by norm_num [R,derivative_mul,derivative_pow])
  refine ⟨1+8*w,?_,?_,?_⟩
  · simp only [R,map_sub,map_add,map_mul,map_ofNat,map_pow,aeval_X] at hw
    linear_combination 16*hw
  · have hz : (8:ZMod (2^3)) = 0 := by decide
    simp [map_ofNat,hz]
  · simp only [map_sub,map_neg,map_mul,map_add,map_one,map_ofNat]
    rw [mul_add,← mul_assoc,show -(262656:ZMod (2^11))*8 = 0 by decide,zero_mul,add_zero]
    decide

section Algebra
variable {K : Type} [Field K] [CharZero K]

def localG (x : K) := x^4+148/9*x^3-3986/9*x^2+5996/3*x+361
def localH (x : K) := -6*x^3+115*x^2-1416*x+171
def localU (x : K) := x^2-105/4*x+9/4

theorem local_quartic (x : K) :
    localH x ^ 2 + 1027*(x*(x^4-60*x^3+798*x^2-3852*x+297)) =
      36*localU x*localG x := by
  unfold localG localH localU
  ring

omit [CharZero K] in
theorem norm_expression (r : K) (h : 19*r^2 = 1027) :
    (72*r-24)^2+30*(72*r-24)*(360*r-3384)-3*(360*r-3384)^2 =
      -262656*r-10621440 := by
  linear_combination 20736*h

def conjugateFactor (t z x : K) :=
  x^2 + ((148/9 + z)/2)*x +
    ((16*t-41350/81) + ((148/9)*(16*t-41350/81)-2*(5996/3))/z)/2

theorem conjugate_factors (t z x : K) (hz : z^2 = 64*t) (hne : z ≠ 0)
    (ht : 531441*t^3-36157671*t^2+749520135*t-4981112929 = 0) :
    conjugateFactor t z x * conjugateFactor t (-z) x = localG x := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  unfold conjugateFactor localG
  field_simp
  ring_nf
  rw [show z^4 = (z^2)^2 by ring,hz]
  linear_combination 147456*ht

end Algebra
end
#print axioms dyadic_cubic
#print axioms dyadic_ratio
#print axioms conjugate_factors
end Seven.Tower.Seed
