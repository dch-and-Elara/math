import Tower.PairingEntries

namespace Seven.Tower.Pairing
open Seed Polynomial Seven.Mumford
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {K : Type*} [Field K] [CharZero K]

theorem octic19_eval (m : K) :
    QPoly.eval m octic19 = aeval m octicPoly := by
  simp only [octicPoly,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
  norm_num [octic19, QPoly.eval]
  ring

theorem octic1027_eval (m : K) :
    QPoly.eval m octic1027 = aeval m f1027 := by
  simp only [f1027,map_add,map_mul,map_neg,map_pow,map_ofNat,aeval_X]
  norm_num [octic1027, QPoly.eval]
  ring

theorem C19_eval (m : K) :
    QPoly.eval m scalarC19 = aeval m numCPoly / (denC : K) := by
  apply (eq_div_iff (by norm_num [denC])).2
  simp only [numCPoly,map_add,map_mul,map_neg,map_pow,map_ofNat,aeval_X]
  norm_num [scalarC19, QPoly.eval, denC]
  ring

theorem C1027_eval (m : K) :
    QPoly.eval m scalarC1027 = aeval m Seed.n1027 / (d1027 : K) := by
  apply (eq_div_iff (by norm_num [d1027])).2
  simp only [Seed.n1027,map_add,map_mul,map_neg,map_pow,map_ofNat,aeval_X]
  norm_num [scalarC1027, QPoly.eval, d1027]
  ring

theorem L_eval (m : K) :
    QPoly.eval m scalarL = aeval m numLPoly / (denL : K) := by
  apply (eq_div_iff (by norm_num [denL])).2
  simp only [numLPoly,map_add,map_mul,map_neg,map_pow,map_ofNat,aeval_X]
  norm_num [scalarL, QPoly.eval, denL]
  ring

section PAdic
variable {p : ℕ} [Fact p.Prime]

theorem aeval_padic (z : ℤ_[p]) (q : ℤ[X]) :
    aeval (z : ℚ_[p]) q = (↑(aeval z q) : ℚ_[p]) := by
  exact aeval_algHom_apply PadicInt.Coe.ringHom.toIntAlgHom z q

theorem half19_padic (z : ℤ_[p]) (h : aeval z octicPoly = 0) :
    (∀ x : ℚ_[p],
      BPoly.eval (z : ℚ_[p]) x (hExpression P1 n19)^2 + 19 * QPoly.eval x f =
      (z : ℚ_[p])^2 * QPoly.eval x P1.U *
        BPoly.eval (z : ℚ_[p]) x (wExpression wLinear19 wConstant19)^2) ∧
    ScalarRelations input19 data19 (z : ℚ_[p]) ∧
    (∀ u ∈ support19, QPoly.eval (z : ℚ_[p]) u ≠ 0) ∧
    QPoly.eval (z : ℚ_[p]) scalarC19 = (↑(aeval z numCPoly) : ℚ_[p])/(denC : ℚ_[p]) ∧
    QPoly.eval (z : ℚ_[p]) scalarL = (↑(aeval z numLPoly) : ℚ_[p])/(denL : ℚ_[p]) := by
  have hz : QPoly.eval (z : ℚ_[p]) octic19 = 0 := by
    rw [octic19_eval,aeval_padic,h,PadicInt.coe_zero]
  refine ⟨fun x => ?_, scalar19_checked.sound _ hz, support19_at_root _ hz, ?_, ?_⟩
  · simpa only [map_ofNat] using half19_at_root (z : ℚ_[p]) x hz
  · rw [C19_eval,aeval_padic]
  · rw [L_eval,aeval_padic]

theorem half1027_padic (z : ℤ_[p]) (h : aeval z f1027 = 0) :
    (∀ x : ℚ_[p],
      BPoly.eval (z : ℚ_[p]) x (hExpression P2 Seven.Mumford.n1027)^2 + 1027 * QPoly.eval x f =
      (z : ℚ_[p])^2 * QPoly.eval x P2.U *
        BPoly.eval (z : ℚ_[p]) x (wExpression wLinear1027 wConstant1027)^2) ∧
    ScalarRelations input1027 data1027 (z : ℚ_[p]) ∧
    (∀ u ∈ support1027, QPoly.eval (z : ℚ_[p]) u ≠ 0) ∧
    QPoly.eval (z : ℚ_[p]) scalarC1027 = (↑(aeval z Seed.n1027) : ℚ_[p])/(d1027 : ℚ_[p]) := by
  have hz : QPoly.eval (z : ℚ_[p]) octic1027 = 0 := by
    rw [octic1027_eval,aeval_padic,h,PadicInt.coe_zero]
  refine ⟨fun x => ?_, scalar1027_checked.sound _ hz, support1027_at_root _ hz, ?_⟩
  · simpa only [map_ofNat] using half1027_at_root (z : ℚ_[p]) x hz
  · rw [C1027_eval,aeval_padic]
end PAdic

theorem real19_eval (m : ℝ) :
    QPoly.eval m octic19 = realF m ∧ QPoly.eval m scalarC19 = realNum m / denC := by
  rw [octic19_eval,C19_eval]
  constructor
  · simp only [octicPoly,realF,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_X]
  · congr 1
    simp only [numCPoly,realNum,map_add,map_mul,map_neg,map_pow,map_ofNat,aeval_X]

omit [CharZero K] in
/-- Identify the scalar used after changing cochains with the actual norm of 1+K/z. -/
theorem trace_ratio (κ R k0 k1 z0 z1 Δ ω : K)
    (hω : ω^2 = Δ) (hκ : κ ≠ 0)
    (hk : k0^2 - Δ*k1^2 = κ) (hz : z0^2 - Δ*z1^2 = κ) :
      ((1+(k0+ω*k1)/(z0+ω*z1)) * (1+(k0-ω*k1)/(z0-ω*z1)))/R =
        (2+2*(z0*k0-Δ*z1*k1)/κ)/R := by
  have hz' : (z0+ω*z1)*(z0-ω*z1) = κ := by
    linear_combination hz - z1^2*hω
  have h1 := left_ne_zero_of_mul (hz'.trans_ne hκ)
  have h2 := right_ne_zero_of_mul (hz'.trans_ne hκ)
  congr 1
  rw [one_add_div h1, one_add_div h2, div_mul_div_comm, hz']
  have hnum : (z0+ω*z1+(k0+ω*k1))*(z0-ω*z1+(k0-ω*k1)) =
      2*κ+2*(z0*k0-Δ*z1*k1) := by
    linear_combination hz + hk - (z1+k1)^2*hω
  rw [hnum,add_div,mul_div_cancel_right₀ _ hκ, mul_div_assoc]

omit [CharZero K] in
/-- Common-character evaluation: the conjugate in the first quotient combines
with the second cup to give the norm denominator. -/
theorem conjugate_denominator (N h0 R Rbar z : K) :
    (N/(h0^2*Rbar))/(R*z) = N/(h0^2*(R*Rbar)*z) := by
  rw [div_div]
  congr 1
  ring

#print axioms half19_padic
#print axioms half1027_padic
#print axioms real19_eval
#print axioms trace_ratio
#print axioms conjugate_denominator
end
end Seven.Tower.Pairing
