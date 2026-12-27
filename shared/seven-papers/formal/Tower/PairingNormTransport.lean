import Tower.PairingChartConditions

namespace Seven.Tower.Pairing
open RationalSites
noncomputable section

variable {K : Type*} [Field K]

theorem norm_square_multiplier {d t a : K} (ht : t ≠ 0) (h : QNorm d a) :
    QNorm (d*t^2) a := by
  obtain ⟨x,y,rfl⟩ := h
  refine ⟨x,y/t,?_⟩
  field_simp [ht]

theorem quadratic_norm_has_witness {d : K} (x : QuadraticAlgebra K d 0) :
    QNorm d (QuadraticAlgebra.norm x) :=
  ⟨x.re,x.im,by simp [QuadraticAlgebra.norm_def,pow_two,mul_assoc]⟩

theorem remove_norm_denominator (d : K) (n den : Kˣ) (hden : QNorm d (den : K)) :
    normClass d (n/den) = normClass d n := by
  rw [map_div,(normClass_one_iff d den).mpr hden,div_one]

theorem norm_denominator_with_square (d : K) (den h z : Kˣ) (hn : QNorm d (den : K)) :
    normClass d ((h^2*den)*z) = normClass d z := by
  letI : CommGroup (Kˣ ⧸ normSubgroup d) := QuotientGroup.Quotient.commGroup (normSubgroup d)
  simp only [map_mul,map_pow,normClass_square,(normClass_one_iff d den).mpr hn,one_mul]

/-- The norm comparison is applied to the two base-field parameters
before taking a local invariant. -/
theorem LocalBrauerComparison.compare_normClass {B : RelativeBrauer} (F : LocalBrauerComparison B)
    (S : LocalSymbol) (hd : S.radicand ≠ 0) (hc : S.parameter ≠ 0)
    (e : LocalClosure S.place)
    (he : e^2 = algebraMap (completion S.place) (LocalClosure S.place) S.radicand)
    (c : (completion S.place)ˣ) (u : B.Br S.place)
    (raw : F.represents S.place (cyclicCochain S.place e (c : completion S.place)) u)
    (hn : normClass S.radicand c = normClass S.radicand (Units.mk0 S.parameter hc)) :
    u = B.symbol S hd hc := by
  let T : LocalSymbol := ⟨S.place,S.radicand,c⟩
  have hu := F.unique T.place _ u (B.symbol T hd c.ne_zero) raw (F.cyclic T hd c.ne_zero e he)
  refine hu.trans ?_
  change B.cyclic S.place S.radicand hd (Additive.ofMul (normClass S.radicand (Units.mk0 ↑c c.ne_zero))) =
    B.cyclic S.place S.radicand hd (Additive.ofMul (normClass S.radicand (Units.mk0 S.parameter hc)))
  rw [show Units.mk0 (↑c : completion S.place) c.ne_zero = c from Units.ext rfl,hn]

#print axioms norm_square_multiplier
#print axioms LocalBrauerComparison.compare_normClass
end
end Seven.Tower.Pairing
