import Tower.PairingChartConditions

namespace Seven.Tower.Pairing
noncomputable section

local instance signPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

def dyadicNumerator (r : ℚ_[2]) : ℚ_[2] := -262656*r-10621440

theorem dyadic_numerator_product (r : ℚ_[2]) (hr : 19*r^2 = 1027) :
    dyadicNumerator r * dyadicNumerator (-r) = 109085995302912 := by
  unfold dyadicNumerator
  linear_combination -(262656 : ℚ_[2])^2 / 19 * hr

theorem dyadic_numerator_ne (r : ℚ_[2]) (hr : 19*r^2 = 1027) :
    dyadicNumerator r ≠ 0 ∧ dyadicNumerator (-r) ≠ 0 :=
  mul_ne_zero_iff.mp ((dyadic_numerator_product r hr).trans_ne (by norm_num))

/-- The product of the two possible numerator values is an explicit norm.
This permits a fixed global choice of the right ordinate in localization. -/
theorem dyadic_numerator_product_norm (r : ℚ_[2]) (hr : 19*r^2 = 1027) :
    QNorm (79/19 : ℚ_[2]) (dyadicNumerator r * dyadicNumerator (-r)) := by
  obtain ⟨w,hw⟩ := minus_dyadic_squareclass
  have hn : w ≠ 0 := by rintro rfl; norm_num at hw
  rw [dyadic_numerator_product r hr,hw]
  refine ⟨2^14*9*83,(2^14*9*12)/w,?_⟩
  field_simp [hn]
  ring

theorem dyadic_sign_normClass (r : ℚ_[2]) (hr : 19*r^2 = 1027) :
    normClass (79/19 : ℚ_[2]) (Units.mk0 (dyadicNumerator r) (dyadic_numerator_ne r hr).1) =
      normClass (79/19 : ℚ_[2]) (Units.mk0 (dyadicNumerator (-r)) (dyadic_numerator_ne r hr).2) := by
  let x := Units.mk0 (dyadicNumerator r) (dyadic_numerator_ne r hr).1
  let y := Units.mk0 (dyadicNumerator (-r)) (dyadic_numerator_ne r hr).2
  let d := (79/19 : ℚ_[2])
  letI : CommGroup (ℚ_[2]ˣ ⧸ normSubgroup d) := QuotientGroup.Quotient.commGroup (normSubgroup d)
  have h := (normClass_one_iff d (x*y)).mpr (dyadic_numerator_product_norm r hr)
  rw [map_mul] at h
  have hy := normClass_square d y
  change normClass d x = normClass d y
  exact mul_right_cancel (h.trans (hy.symm.trans (pow_two _)))

#print axioms dyadic_sign_normClass
end
end Seven.Tower.Pairing
