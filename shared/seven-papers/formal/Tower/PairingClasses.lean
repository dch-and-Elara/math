import Tower.PairingPicard

namespace Seven.Tower.Pairing
open scoped nonZeroDivisors
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

abbrev FracIdeal (R : Type*) [CommRing R] := FractionalIdeal R⁰ (FractionRing R)

private theorem span_isUnit {x : R} (hx : x ≠ 0) :
    IsUnit ((Ideal.span {x} : Ideal R) : FracIdeal R) := by
  rw [FractionalIdeal.coeIdeal_span_singleton]
  let u := Units.mk0 (algebraMap R (FractionRing R) x)
    (fun h => hx ((IsFractionRing.injective R (FractionRing R)) (h.trans (map_zero _).symm)))
  exact (toPrincipalIdeal R (FractionRing R) u).isUnit

/-- If a product of two integral ideals is nonzero principal, both are
invertible as fractional ideals. -/
theorem invertible_of_opposite {I J : Ideal R} {x : R} (hx : x ≠ 0)
    (h : I * J = Ideal.span {x}) : IsUnit (I : FracIdeal R) ∧ IsUnit (J : FracIdeal R) := by
  have hu := span_isUnit hx
  rw [← h,FractionalIdeal.coeIdeal_mul] at hu
  exact IsUnit.mul_iff.mp hu

def idealClass (I : Ideal R) (h : IsUnit (I : FracIdeal R)) : Additive (ClassGroup R) :=
  Additive.ofMul (ClassGroup.mk (FractionRing R) h.unit)

theorem map_idealClass {S : Type*} [CommRing S] [IsDomain S] (f : R →+* S)
    (hf : Function.Injective f) (I : Ideal R) (hI : IsUnit (I : FracIdeal R))
    (hmap : IsUnit ((I.map f : Ideal S) : FracIdeal S)) :
    (ClassGroup.map f hf).toAdditive (idealClass I hI) = idealClass (I.map f) hmap := by
  change ClassGroup.map f hf (ClassGroup.mk _ hI.unit) = ClassGroup.mk _ hmap.unit
  rw [← ClassGroup.Quot_mk_eq_mk,← ClassGroup.Quot_mk_eq_mk]
  change ClassGroup.map f hf (QuotientGroup.mk hI.unit) = QuotientGroup.mk hmap.unit
  rw [ClassGroup.map_quotientMk]
  congr 1
  apply Units.ext
  simp only [Units.coe_map,MonoidHom.coe_ofClass,RingHom.toMonoidHom_eq_coe,
    FractionalIdeal.extendedHom'_apply,IsUnit.unit_spec]
  exact FractionalIdeal.extended_coeIdeal_eq_map _ _ _

/-- The ideal equality determines a relation in the actual class group of R. -/
theorem principal_product_class {I J : Ideal R} {x : R} {n : ℕ}
    (h : I * J ^ n = Ideal.span {x}) (hx : x ≠ 0)
    (hI : IsUnit (I : FracIdeal R)) (hJ : IsUnit (J : FracIdeal R)) :
    idealClass I hI + n • idealClass J hJ = 0 := by
  change ClassGroup.mk (FractionRing R) hI.unit * (ClassGroup.mk (FractionRing R) hJ.unit)^n = 1
  rw [← map_pow,← map_mul]
  have hcoe : ((hI.unit * hJ.unit^n : (FracIdeal R)ˣ) : FracIdeal R) = (I * J^n : Ideal R) := by
    rw [FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow,Units.val_mul,Units.val_pow_eq_pow_val,
      IsUnit.unit_spec,IsUnit.unit_spec]
  exact (ClassGroup.mk_eq_one_of_coe_ideal hcoe).mpr ⟨x,hx,h⟩

open Polynomial in
theorem graph_principal_ne_zero {K : Type*} [Field K] (d : K) (H : K[X]) :
    coordY d - coordC d H ≠ 0 := by
  intro h
  have hi := congrArg QuadraticAlgebra.im h
  change (1 : K[X]) - 0 = 0 at hi
  simp at hi

/-- A principal product with a nonzero exponent supplies both invertible
ideals and the resulting class relation. -/
theorem principal_power_classes {I J : Ideal R} {x : R} {n : ℕ} (hn : n ≠ 0)
    (h : I * J^n = Ideal.span {x}) (hx : x ≠ 0) :
    ∃ (hI : IsUnit (I : FracIdeal R)) (hJ : IsUnit (J : FracIdeal R)),
      idealClass I hI + n • idealClass J hJ = 0 := by
  obtain ⟨hI, hJpow⟩ := invertible_of_opposite hx h
  rw [FractionalIdeal.coeIdeal_pow] at hJpow
  have hJ := (isUnit_pow_iff hn).mp hJpow
  exact ⟨hI,hJ,principal_product_class h hx hI hJ⟩

/-- The conjugate-factor identity has a principal ideal on each side.
Passing to classes gives the local coboundary relation. -/
theorem principal_comparison_class {I J T : Ideal R} {x y : R}
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hI : IsUnit (I : FracIdeal R)) (hJ : IsUnit (J : FracIdeal R))
    (hT : IsUnit (T : FracIdeal R))
    (he : I * J * Ideal.span {x} = Ideal.span {y} * T) :
    idealClass I hI + idealClass J hJ = idealClass T hT := by
  let ux := span_isUnit hx
  let uy := span_isUnit hy
  have hx' : ClassGroup.mk (FractionRing R) ux.unit = 1 :=
    (ClassGroup.mk_eq_one_of_coe_ideal ux.unit_spec).mpr ⟨x,hx,rfl⟩
  have hy' : ClassGroup.mk (FractionRing R) uy.unit = 1 :=
    (ClassGroup.mk_eq_one_of_coe_ideal uy.unit_spec).mpr ⟨y,hy,rfl⟩
  have hprod : hI.unit * hJ.unit * ux.unit = uy.unit * hT.unit := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,Units.val_mul,IsUnit.unit_spec,IsUnit.unit_spec,
      IsUnit.unit_spec,IsUnit.unit_spec,IsUnit.unit_spec]
    simpa only [FractionalIdeal.coeIdeal_mul] using congrArg (fun J : Ideal R => (J : FracIdeal R)) he
  have e := congrArg (ClassGroup.mk (FractionRing R)) hprod
  change ClassGroup.mk (FractionRing R) hI.unit * ClassGroup.mk (FractionRing R) hJ.unit =
    ClassGroup.mk (FractionRing R) hT.unit
  simpa only [map_mul,hx',hy',mul_one,one_mul] using e

#print axioms principal_product_class
#print axioms principal_power_classes
#print axioms principal_comparison_class
#print axioms map_idealClass
end
end Seven.Tower.Pairing
