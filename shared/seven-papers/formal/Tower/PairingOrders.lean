import Tower.PairingEvaluation
import Mathlib.RingTheory.Valuation.Basic

/-! Local orders of the functions on the two affine charts. The valuation
parameter is multiplicative, so a zero of order two has value π². -/
namespace Seven.Tower.Pairing

section Valuation
variable {K : Type*} [Field K]
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

/-- At a nonbranch affine point on one sheet, the opposite sheet's value
is a unit. The product equation then computes the exact order. -/
theorem graph_sheet_value (y H ell m U W : K)
    (h : (y-ell*H)*(y+ell*H) = -ell^2*m^2*U*W^2)
    (hunit : v (y+ell*H) = 1) (he : v ell = 1) (hm : v m = 1) :
    v (y-ell*H) = v U * v W ^ 2 := by
  have hh := congrArg v h
  simpa only [map_mul,map_pow,v.map_neg,hunit,he,hm,one_pow,one_mul,mul_one] using hh

theorem graph_conjugate_value (y H ell c U W Wbar : K)
    (h : (y-ell*H)*(y+ell*H) = c*U*W*Wbar)
    (hunit : v (y+ell*H) = 1) (hc : v c = 1) :
    v (y-ell*H) = v U * v W * v Wbar := by
  simpa only [map_mul,hunit,hc,one_mul,mul_one] using congrArg v h

theorem quadratic_simple_order (x r s q : K)
    (h : q = (x-r)*(x-s)) (hu : v (x-s) = 1) :
    v q = v (x-r) := by rw [h,map_mul,hu,mul_one]

/-- The exact order of x at the branch with x=0 (where y is a parameter). -/
theorem branch_zero_order (x y D : K) (h : y^2 = x*D) (hu : v D = 1) :
    v x = v y ^ 2 := by
  simpa only [map_mul, map_pow, hu, mul_one] using (congrArg v h).symm

/-- The exact pole orders of x and y at infinity, given the smooth chart's
uniformizer s=y/x³. The unit D is the other factor of s²=tD. -/
theorem infinity_pole_orders (x y t s D : K)
    (hxt : x*t = 1) (hs : s = y*t^3)
    (hD : s^2 = t*D) (hu : v D = 1) (hs0 : v s ≠ 0) :
    v x = (v s)^(-2 : ℤ) ∧ v y = (v s)^(-5 : ℤ) := by
  have ht := branch_zero_order v t s D hD hu
  have hx : v x * v t = 1 := by simpa only [map_mul,map_one] using congrArg v hxt
  have hxs : v x = (v s)^(-2 : ℤ) := by
    rw [ht] at hx
    rw [zpow_neg,zpow_ofNat]
    exact eq_inv_of_mul_eq_one_left hx
  have hy : v s = v y * (v s)^6 := by
    simpa only [map_mul,map_pow,ht,← pow_mul] using congrArg v hs
  refine ⟨hxs,?_⟩
  calc
    v y = v s / (v s)^6 := (eq_div_iff (pow_ne_zero _ hs0)).2 hy.symm
    _ = (v s)^(-5 : ℤ) := by
      rw [show (-5:ℤ) = 1 - 6 by decide, zpow_sub₀ hs0, zpow_one, zpow_ofNat]

/-- The two chart computations for the correction from 2∞ to 2O₀. -/
theorem base_correction_orders (x₀ y₀ D₀ xInf yInf t s dInf : K)
    (h₀ : y₀^2 = x₀*D₀) (u₀ : v D₀ = 1) (hInf : xInf*t = 1) (hs : s = yInf*t^3)
    (hD : s^2 = t*dInf) (uInf : v dInf = 1) (hs0 : v s ≠ 0) :
    v x₀ = v y₀^2 ∧ v xInf = (v s)^(-2 : ℤ) :=
  ⟨branch_zero_order v x₀ y₀ D₀ h₀ u₀,
    (infinity_pole_orders v _ _ _ _ _ hInf hs hD uInf hs0).1⟩

end Valuation

#print axioms graph_sheet_value
#print axioms infinity_pole_orders
#print axioms base_correction_orders
end Seven.Tower.Pairing
