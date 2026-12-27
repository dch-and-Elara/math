import Tower.SplitPlaces
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic

/-! The exceptional norm factorizations over the two actual local quadratic
fields. The calculation at 71 uses a simple root of the quartic resolvent. -/
namespace Seven.Tower.Pairing
open Seed Polynomial
open scoped QuadraticAlgebra
noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local instance pairingConjugatePrime2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance pairingConjugatePrime71 : Fact (Nat.Prime 71) := ⟨by norm_num⟩

private theorem thirteen_nonsquare : ¬ IsSquare (13 : ℚ_[2]) := by
  have h : ResidueNonSquare (13 : ℤ_[2]) 1 := by
    refine ⟨by simp,?_⟩
    intro u hu
    have he := congrArg (PadicInt.toZModPow 3) hu
    have hm (x : ZMod 8) : x^2 ≠ (13 : ZMod 8) := by
      intro h
      fin_cases x <;> revert h <;> decide
    apply hm (PadicInt.toZModPow 3 u)
    simpa [map_ofNat] using he
  have hh := field_nonsquare h
  exact fun hs => hh (by rw [Int.cast_one,div_one]; exact hs)

local instance quadraticTwo : Fact (∀ r : ℚ_[2], r^2 ≠ 13 + 0*r) :=
  ⟨fun r hr => thirteen_nonsquare ⟨r,by simpa [pow_two] using hr.symm⟩⟩

local instance quadratic71 : Fact (∀ r : ℚ_[71], r^2 ≠ 85121 + 0*r) :=
  ⟨fun r hr => inert85121 (p:=71) (Or.inr rfl) ⟨r,by simpa [pow_two] using hr.symm⟩⟩

abbrev QuadTwo := QuadraticAlgebra ℚ_[2] 13 0
abbrev Quad71 := QuadraticAlgebra ℚ_[71] 85121 0

theorem dyadic_conjugate_chart :
    ∃ t z : QuadTwo, z ≠ 0 ∧ z^2 = 64*t ∧ star z = -z ∧
      ∀ x : QuadTwo, conjugateFactor t z x * conjugateFactor t (-z) x = localG x := by
  obtain ⟨t,ht,_,s,hs,hu⟩ := dyadic_cubic
  let i : ℚ_[2] →+* QuadTwo := algebraMap _ _
  let w : QuadTwo := ω
  let v := i (8*(s : ℚ_[2])) * w
  have hsq : w^2 = i 13 := by
    change (ω : QuadTwo)^2 = algebraMap ℚ_[2] QuadTwo 13
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hst : star w = -w := by ext <;> simp [w]
  have hfix (a : ℚ_[2]) : star (i a) = i a := QuadraticAlgebra.starAlgEquiv.commutes a
  have hs' : (t : ℚ_[2]) = 13*(s : ℚ_[2])^2 := by
    exact congrArg PadicInt.Coe.ringHom hs
  have hv : v^2 = 64*i (t : ℚ_[2]) := by
    change (i (8*(s : ℚ_[2])) * w)^2 = _
    rw [mul_pow,hsq,← map_pow,← map_mul,hs']
    rw [← map_ofNat i (n:=64),← map_mul]
    congr 1
    ring
  have hn : v ≠ 0 := by
    intro h
    apply PadicInt.coe_ne_zero.mpr hu.ne_zero
    have he : v.im = 0 := by simp [h]
    have h8 : (8 : ℚ_[2]) ≠ 0 := by norm_num
    simpa [v,w,i,h8] using he
  have ht' := congrArg (i.comp PadicInt.Coe.ringHom) ht
  have hc :
      531441*(i (t : ℚ_[2]))^3-36157671*(i (t : ℚ_[2]))^2+
        749520135*i (t : ℚ_[2])-4981112929=0 := by
    simpa only [cub,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,
      RingHom.comp_apply, PadicInt.Coe.ringHom_apply] using ht'
  refine ⟨_,v,hn,hv,?_,fun x => conjugate_factors _ _ x hv hn hc⟩
  simp only [v,star_mul,hfix,hst,neg_mul,mul_comm w]

def resolvent71 : ℤ[X] :=
  244140625*X^3 - 2967626171875*X^2 + 10188836252401875*X - 8508693917992166721

private theorem resolvent71_lift :
    ∃ t s : ℤ_[71], aeval t resolvent71 = 0 ∧ t = 85121*s^2 ∧ IsUnit s := by
  obtain ⟨t,ht,hr⟩ := lift_root (p:=71) resolvent71 35
    (by norm_num [resolvent71]) (by norm_num [resolvent71,derivative_mul,derivative_pow])
  let F : ℤ_[71][X] := 85121*X^2 - C t
  have hf : ‖aeval (18:ℤ_[71]) F‖ < 1 := by
    rw [← toZMod_eq_zero]
    norm_num [F,hr,map_ofNat]
    decide
  have hd : ‖aeval (18:ℤ_[71]) F.derivative‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,← toZMod_eq_zero]
    norm_num [F,derivative_mul,derivative_pow,map_ofNat]
    decide
  obtain ⟨s,hs,hnear,_⟩ := hensels_lemma (F:=F) (a:=(18:ℤ_[71])) (by rwa [hd,one_pow])
  have hs' : t = 85121*s^2 := by
    symm
    simpa [F,sub_eq_zero] using hs
  have hu : IsUnit s := by
    apply PadicInt.isUnit_iff.mpr
    apply le_antisymm (PadicInt.norm_le_one _)
    rw [← not_lt,← toZMod_eq_zero]
    rw [hd, ← toZMod_eq_zero, map_sub, sub_eq_zero] at hnear
    rw [hnear,map_ofNat]
    decide
  exact ⟨t,s,ht,hs',hu⟩

section Quartic
variable {K : Type*} [Field K] [CharZero K]

def quarticFactor (a b c z x : K) : K :=
  let t := (4*b-a^2+z^2)/4
  x^2 + ((a+z)/2)*x + (t+(a*t-2*c)/z)/2

theorem quartic_factorization (a b c d z x : K) (hz : z ≠ 0)
    (h : let t := (4*b-a^2+z^2)/4; z^2*(t^2-4*d)=(a*t-2*c)^2) :
    quarticFactor a b c z x * quarticFactor a b c (-z) x =
      x^4+a*x^3+b*x^2+c*x+d := by
  let t := (4*b-a^2+z^2)/4
  change z^2*(t^2-4*d)=(a*t-2*c)^2 at h
  have ht : (4*b-a^2+(-z)^2)/4 = t := by unfold t; ring
  unfold quarticFactor
  dsimp only
  rw [ht]
  change (x^2+(a+z)/2*x+(t+(a*t-2*c)/z)/2) *
    (x^2+(a+(-z))/2*x+(t+(a*t-2*c)/(-z))/2) = _
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:K) ≠ 0) (pow_ne_zero 2 hz))
  field_simp [hz]
  dsimp [t] at h ⊢
  linear_combination h

end Quartic

theorem place71_conjugate_chart :
    ∃ z : Quad71, z ≠ 0 ∧ star z = -z ∧
      ∀ x : Quad71,
        quarticFactor (461/25) (-173989/125) (6074079/625) z x *
        quarticFactor (461/25) (-173989/125) (6074079/625) (-z) x = Seed.P71.g x := by
  obtain ⟨t,s,ht,hs,hu⟩ := resolvent71_lift
  let i : ℚ_[71] →+* Quad71 := algebraMap _ _
  let w : Quad71 := ω
  let v := i (s : ℚ_[71]) * w
  have hsq : w^2 = i 85121 := by
    change (ω : Quad71)^2 = algebraMap ℚ_[71] Quad71 85121
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp
  have hst : star w = -w := by ext <;> simp [w]
  have hfix (a : ℚ_[71]) : star (i a) = i a := QuadraticAlgebra.starAlgEquiv.commutes a
  have hs' : (t : ℚ_[71]) = 85121*(s : ℚ_[71])^2 := by
    exact congrArg PadicInt.Coe.ringHom hs
  have hv : v^2 = i (t : ℚ_[71]) := by
    change (i (s : ℚ_[71]) * w)^2 = _
    rw [mul_pow,hsq,← map_pow,← map_mul,hs']
    congr 1
    ring
  have hn : v ≠ 0 := by
    intro h
    apply PadicInt.coe_ne_zero.mpr hu.ne_zero
    have he : v.im = 0 := by simp [h]
    simpa [v,w,i] using he
  have ht' := congrArg (i.comp PadicInt.Coe.ringHom) ht
  have hc : 244140625*v^6 - 2967626171875*v^4 + 10188836252401875*v^2 -
      8508693917992166721 = 0 := by
    rw [show v^6 = (v^2)^3 by ring,show v^4 = (v^2)^2 by ring,hv]
    simpa only [resolvent71,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero,
      aeval_X, RingHom.comp_apply, PadicInt.Coe.ringHom_apply] using ht'
  refine ⟨v,hn,by simp only [v,star_mul,hfix,hst,neg_mul,mul_comm w],fun x => ?_⟩
  have he := quartic_factorization (461/25) (-173989/125) (6074079/625) (509796/625) v x hn
    (by dsimp only; linear_combination (1/(16*244140625))*hc)
  convert he using 1
  unfold Seed.P71.g
  ring

#print axioms dyadic_conjugate_chart
#print axioms place71_conjugate_chart
end
end Seven.Tower.Pairing
