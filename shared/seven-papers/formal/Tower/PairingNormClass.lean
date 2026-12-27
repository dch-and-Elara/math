import Tower.PairingEntries

namespace Seven.Tower.Pairing
noncomputable section

variable {K : Type*} [Field K]

def normSubgroup (d : K) : Subgroup Kˣ :=
  (Units.map (QuadraticAlgebra.norm (a:=d) (b:=(0:K)))).range

def normClass (d : K) : Kˣ →* (Kˣ ⧸ normSubgroup d) := QuotientGroup.mk' _

/-- The quotient is the genuine norm quotient of the quadratic étale
algebra. This also covers a split quadratic algebra. -/
theorem normClass_one_iff (d : K) (c : Kˣ) :
    normClass d c = 1 ↔ QNorm d (c : K) := by
  rw [normClass,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨(w : QuadraticAlgebra K d 0).re,(w : QuadraticAlgebra K d 0).im,?_⟩
    have he := congrArg (fun u : Kˣ => (u : K)) hw
    simpa [QuadraticAlgebra.norm_def,pow_two,mul_assoc] using he.symm
  · rintro ⟨x,y,hxy⟩
    let w : QuadraticAlgebra K d 0 := ⟨x,y⟩
    have hw : QuadraticAlgebra.norm w = c := by
      simpa [w,QuadraticAlgebra.norm_def,pow_two,mul_assoc] using hxy.symm
    have hu : IsUnit w := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hw ▸ c.isUnit)
    refine ⟨hu.unit,Units.ext ?_⟩
    rw [Units.coe_map,IsUnit.unit_spec,hw]

theorem normClass_square (d : K) (c : Kˣ) :
    normClass d c ^ 2 = 1 := by
  rw [← map_pow,normClass_one_iff]
  exact norm_of_square _ ⟨c,by simp [pow_two]⟩

private lemma clean {G : Type*} [Group G] (a b : G) : a / (1 * 1 * b) = a / b := by simp

/-- Square factors and the conjugate divisor's norm factor disappear from
the local cyclic class. -/
theorem conjugate_norm_class (d : K) (N z h : Kˣ) (R : (QuadraticAlgebra K d 0)ˣ) :
    normClass d (N/(h^2*(Units.map QuadraticAlgebra.norm R)*z)) = normClass d (N/z) := by
  have hR : normClass d (Units.map QuadraticAlgebra.norm R) = 1 :=
    (QuotientGroup.eq_one_iff _).2 ⟨R,rfl⟩
  simp only [map_div,map_mul,map_pow,normClass_square,hR]
  exact clean (normClass d N) (normClass d z)

theorem normClass_unit_at_good_place {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (d c : ℤ_[p]) (hd : IsUnit d) (hc : IsUnit c) :
    normClass (d : ℚ_[p]) (Units.mk0 (c : ℚ_[p]) (PadicInt.coe_ne_zero.mpr hc.ne_zero)) = 1 := by
  apply (normClass_one_iff _ _).2
  have ne (z : ℤ_[p]) (hz : IsUnit z) : PadicInt.toZMod z ≠ 0 := by
    rw [Ne,Seed.toZMod_eq_zero,PadicInt.isUnit_iff.mp hz]
    exact lt_irrefl _
  exact norm_even_digit (n:=0) (ne d hd) (residue_digit c rfl (ne c hc)) hp

#print axioms normClass_one_iff
#print axioms conjugate_norm_class
#print axioms normClass_unit_at_good_place
end
end Seven.Tower.Pairing
