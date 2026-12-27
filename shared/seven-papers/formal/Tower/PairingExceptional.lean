import Tower.PairingFactorGraphs
import Mathlib.Algebra.CharZero.Infinite

namespace Seven.Tower.Pairing
open Seven.Mumford Polynomial
noncomputable section

variable {K : Type} [Field K] [CharZero K]

private theorem quartic_graph {d e A k : K} {U G H W Wbar : K[X]}
    (hd : d = -A*e^2) (hk : -(e^2*k) ≠ 0)
    (hh : H^2 + C A*qpol f = C k*U*G)
    (hG : W*Wbar = G)
    (hs : ∀ x : AlgebraicClosure K, aeval x G = 0 →
      aeval x U ≠ 0 ∧ aeval x (2*(C e*H)) ≠ 0 ∧ aeval x (derivative G) ≠ 0) :
    curveGraph d U (C e*H) * curveGraph d W (C e*H) * Ideal.span {coordC d Wbar} =
      Ideal.span {coordY d - coordC d (C e*H)} * curveGraph d Wbar (-(C e*H)) := by
  apply conjugate_factor_from_support (Units.mk0 _ hk) _ hG hs
  rw [neighbor_eq,hd]
  change C (-A*e^2)*qpol f - (C e*H)^2 = C (-(e^2*k))*U*G
  simp only [map_mul,map_neg,map_pow] at hh ⊢
  linear_combination -(C e)^2*hh

private theorem dyadic_derivative : derivative (qpol (K:=K) g2) = qpol (qDerivative g2) := by
  norm_num [qpol,g2,qDerivative,QPoly.eval,Polynomial.algebraMap_eq,derivative_add,derivative_mul]
  have h₁ : (2 : K[X])*C (3986/9) = C (7972/9) := by rw [← map_ofNat C,← map_mul]; norm_num
  have h₂ : (3 : K[X])*C (148/9) = C (148/3) := by rw [← map_ofNat C,← map_mul]; norm_num
  rw [map_ofNat C (n:=4)]
  linear_combination -X*h₁+X^2*h₂

private theorem place71_derivative : derivative (qpol (K:=K) g71) = qpol (qDerivative g71) := by
  norm_num [qpol,g71,qDerivative,QPoly.eval,Polynomial.algebraMap_eq,derivative_add,derivative_mul]
  have h₁ : (2 : K[X])*C (173989/125) = C (347978/125) := by rw [← map_ofNat C,← map_mul]; norm_num
  have h₂ : (3 : K[X])*C (461/25) = C (1383/25) := by rw [← map_ofNat C,← map_mul]; norm_num
  rw [map_ofNat C (n:=4)]
  linear_combination -X*h₁+X^2*h₂

def dyadicAbscissa {F : Type*} [Field F] (t z : F) : F[X] := quadratic ((148/9+z)/2)
  ((16*t-41350/81+((148/9)*(16*t-41350/81)-2*(5996/3))/z)/2)

theorem dyadic_abscissa_map {E : Type*} [Field E] (i : K →+* E) (t z : K) :
    (dyadicAbscissa t z).map i = dyadicAbscissa (i t) (i z) := by
  simp [dyadicAbscissa,quadratic,map_div₀,map_ofNat]

theorem dyadic_abscissa_product (t z : K)
    (hG : ∀ x : K, Seed.conjugateFactor t z x * Seed.conjugateFactor t (-z) x = Seed.localG x) :
    dyadicAbscissa t z * dyadicAbscissa t (-z) = qpol g2 := by
  apply Polynomial.funext
  intro x
  convert hG x using 1 <;>
    simp [dyadicAbscissa,quadratic,Seed.conjugateFactor,Seed.localG,qpol,g2,QPoly.eval,map_div₀,map_ofNat,
      sub_eq_add_neg] <;> ring

/-- The two distinct quadratic factors of the dyadic chart give the
principal relation used at 2, without appealing to an octic half there. -/
theorem dyadic_factor_graph (t z e : K) (he : e^2 = 1/13)
    (hG : ∀ x : K, Seed.conjugateFactor t z x * Seed.conjugateFactor t (-z) x = Seed.localG x) :
    let W := dyadicAbscissa t z
    let Wbar := dyadicAbscissa t (-z)
    let H := C e * qpol h2
    curveGraph (-79) (qpol P2.U) H * curveGraph (-79) W H * Ideal.span {coordC (-79) Wbar} =
      Ideal.span {coordY (-79) - coordC (-79) H} * curveGraph (-79) Wbar (-H) := by
  dsimp only
  apply quartic_graph (A:=1027) (k:=36) (G:=qpol g2)
  · rw [he]; norm_num
  · rw [he]; norm_num
  · have h : QPoly.trim (QPoly.add (QPoly.pow h2 2) (QPoly.scale 1027 f)) =
        QPoly.trim (QPoly.scale 36 (QPoly.mul P2.U g2)) := by decide +kernel
    simpa [qpol,Polynomial.algebraMap_eq,map_ofNat,mul_assoc] using
      QPoly.eval_eq_of_trim_eq (X : K[X]) h
  · exact dyadic_abscissa_product t z hG
  · intro x hx
    rw [aeval_qpol] at hx
    obtain ⟨_,hU,_,hH,hD⟩ := dyadic_support x hx
    rw [dyadic_derivative,aeval_qpol,aeval_qpol,map_mul,map_mul,aeval_C,aeval_qpol,map_ofNat]
    have hn : e ≠ 0 := by rintro rfl; norm_num at he
    have hn' : algebraMap K (AlgebraicClosure K) e ≠ 0 :=
      fun h => hn ((algebraMap K (AlgebraicClosure K)).injective (h.trans (map_zero _).symm))
    exact ⟨hU,mul_ne_zero (by norm_num) (mul_ne_zero hn' hH),hD⟩

/-- The common-character chart at 71 uses the two conjugate quadratics
coming from the lifted resolvent. -/
def place71Abscissa {F : Type*} [Field F] (z : F) : F[X] :=
  let t := (4*(-173989/125)-(461/25:F)^2+z^2)/4
  quadratic ((461/25+z)/2) ((t+((461/25)*t-2*(6074079/625))/z)/2)

theorem place71_abscissa_map {E : Type*} [Field E] (i : K →+* E) (z : K) :
    (place71Abscissa z).map i = place71Abscissa (i z) := by
  simp [place71Abscissa,quadratic,map_div₀,map_ofNat]

theorem place71_abscissa_product (z : K)
    (hG : ∀ x : K,
      quarticFactor (461/25) (-173989/125) (6074079/625) z x *
      quarticFactor (461/25) (-173989/125) (6074079/625) (-z) x = Seed.P71.g x) :
    place71Abscissa z * place71Abscissa (-z) = qpol g71 := by
  apply Polynomial.funext
  intro x
  convert hG x using 1 <;>
    simp [place71Abscissa,quadratic,quarticFactor,Seed.P71.g,qpol,g71,QPoly.eval,map_div₀,map_ofNat,
      sub_eq_add_neg] <;> ring

theorem place71_factor_graph (z e : K) (he : e^2 = 85121)
    (hG : ∀ x : K,
      quarticFactor (461/25) (-173989/125) (6074079/625) z x *
      quarticFactor (461/25) (-173989/125) (6074079/625) (-z) x = Seed.P71.g x) :
    let W := place71Abscissa z
    let Wbar := place71Abscissa (-z)
    let H := C e * qpol h71
    let d : K := -19*85121
    curveGraph d (qpol P1.U) H * curveGraph d W H * Ideal.span {coordC d Wbar} =
      Ideal.span {coordY d - coordC d H} * curveGraph d Wbar (-H) := by
  dsimp only
  apply quartic_graph (A:=19) (k:=1) (G:=qpol g71)
  · rw [he]
  · rw [he]; norm_num
  · have h : QPoly.trim (QPoly.add (QPoly.pow h71 2) (QPoly.scale 19 f)) =
        QPoly.trim (QPoly.mul P1.U g71) := by decide +kernel
    simpa [qpol,Polynomial.algebraMap_eq] using QPoly.eval_eq_of_trim_eq (X : K[X]) h
  · exact place71_abscissa_product z hG
  · intro x hx
    rw [aeval_qpol] at hx
    obtain ⟨_,hU,_,hH,hD⟩ := place71_support x hx
    rw [place71_derivative,aeval_qpol,aeval_qpol,map_mul,map_mul,aeval_C,aeval_qpol,map_ofNat]
    have hn : e ≠ 0 := by rintro rfl; norm_num at he
    have hn' : algebraMap K (AlgebraicClosure K) e ≠ 0 :=
      fun h => hn ((algebraMap K (AlgebraicClosure K)).injective (h.trans (map_zero _).symm))
    exact ⟨hU,mul_ne_zero (by norm_num) (mul_ne_zero hn' hH),hD⟩

#print axioms dyadic_factor_graph
#print axioms place71_factor_graph

/-- Direct numerator evaluation on the two points of the second divisor
over the dyadic chart. The ratio of the two quadratic multipliers is r. -/
theorem dyadic_q_norm (r x y : K) (hr : 19*r^2 = 1027) (hxy : x+y = 30) (hpr : x*y = -3) :
    (Seed.localH x + r*(72+360*x)) * (Seed.localH y + r*(72+360*y)) =
      -262656*r-10621440 := by
  have root (w v : K) (h₁ : w+v=30) (h₂ : w*v = -3) : w^2-30*w-3=0 := by
    linear_combination w*h₁-h₂
  have evalQ (w : K) (hw : w^2-30*w-3 = 0) :
      Seed.localH w+r*(72+360*w) = (72*r-24)+(360*r-3384)*w := by
    unfold Seed.localH
    linear_combination (-6*w-65)*hw
  rw [evalQ x (root x y hxy hpr),evalQ y (root y x (by rw [add_comm,hxy]) (by rw [mul_comm,hpr])),
    norm_on_roots (-30) (-3) _ _ _ _ (by simpa using hxy) hpr]
  unfold linearNorm
  convert Seed.norm_expression r hr using 1 <;> ring

/-- The corresponding numerator at 71, before dividing by square and
norm factors in the local two-cocycle. -/
theorem place71_q_norm (x y : K) (hxy : x+y=22) (hpr : x*y = -11) :
    (Seed.P71.h x+304*x)*(Seed.P71.h y+304*y) = -9936764928/15625 := by
  have root (w v : K) (h₁ : w+v=22) (h₂ : w*v = -11) : Seed.P71.uq w = 0 := by
    unfold Seed.P71.uq
    linear_combination w*h₁-h₂
  rw [Seed.P71.reduction x,Seed.P71.reduction y,root x y hxy hpr,
    root y x (by rw [add_comm,hxy]) (by rw [mul_comm,hpr]),mul_zero,mul_zero,zero_add,zero_add]
  exact Seed.P71.norm x y hxy hpr

#print axioms dyadic_q_norm
#print axioms place71_q_norm

section CompletedFields
open scoped QuadraticAlgebra

local instance exceptionalPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance exceptionalPrime71 : Fact (Nat.Prime 71) := ⟨by decide⟩
local instance exceptionalFieldTwo : Fact (∀ r : ℚ_[2], r^2 ≠ 13 + 0*r) := quadraticTwo
local instance exceptionalField71 : Fact (∀ r : ℚ_[71], r^2 ≠ 85121 + 0*r) := quadratic71

local instance exceptionalCharZeroTwo : CharZero QuadTwo := Algebra.charZero_of_charZero ℚ_[2] QuadTwo
local instance exceptionalCharZero71 : CharZero Quad71 := Algebra.charZero_of_charZero ℚ_[71] Quad71

theorem dyadic_graph_in_completion :
    ∃ t z e : QuadTwo,
      z ≠ 0 ∧ star z = -z ∧ e^2 = 1/13 ∧
      let H := C e * qpol h2
      curveGraph (-79) (qpol P2.U) H * curveGraph (-79) (dyadicAbscissa t z) H *
        Ideal.span {coordC (-79) (dyadicAbscissa t (-z))} =
      Ideal.span {coordY (-79) - coordC (-79) H} *
        curveGraph (-79) (dyadicAbscissa t (-z)) (-H) := by
  obtain ⟨t,z,hz,_,hstar,hG⟩ := dyadic_conjugate_chart
  let e : QuadTwo := ω / 13
  have hw : (ω : QuadTwo)^2 = 13 := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_ofNat,map_zero,zero_mul,add_zero]
  have he : e^2 = 1/13 := by dsimp [e]; rw [div_pow,hw]; norm_num
  exact ⟨t,z,e,hz,hstar,he,dyadic_factor_graph t z e he hG⟩

theorem place71_graph_in_completion :
    ∃ z e : Quad71,
      z ≠ 0 ∧ star z = -z ∧ e^2 = 85121 ∧
      let H := C e * qpol h71
      let d : Quad71 := -19*85121
      curveGraph d (qpol P1.U) H * curveGraph d (place71Abscissa z) H *
        Ideal.span {coordC d (place71Abscissa (-z))} =
      Ideal.span {coordY d - coordC d H} * curveGraph d (place71Abscissa (-z)) (-H) := by
  obtain ⟨z,hz,hstar,hG⟩ := place71_conjugate_chart
  have he : (ω : Quad71)^2 = 85121 := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp only [map_ofNat,map_zero,zero_mul,add_zero]
  exact ⟨z,ω,hz,hstar,he,place71_factor_graph z ω he hG⟩

#print axioms dyadic_graph_in_completion
#print axioms place71_graph_in_completion
end CompletedFields
end
end Seven.Tower.Pairing
