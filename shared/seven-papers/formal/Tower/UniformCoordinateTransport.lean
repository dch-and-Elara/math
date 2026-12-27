import Tower.UniformStandardCompletions

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global Seven.Tower.FixedField
noncomputable section

section Completion
variable {a : Side} (V W : Place a) (e : V.Ring ≃+* W.Ring)

local instance (P : Place a) : (completionIdeal P).IsMaximal := completionIdeal_maximal P
local instance (P : Place a) : IsAdicComplete (completionIdeal P) P.Ring :=
  AdicCompletion.isAdicComplete_self (ideal P.g) (ideal P.g).fg_of_isNoetherianRing
local instance (P : Place a) : IsLocalRing P.Ring :=
  isLocalRing_of_isAdicComplete_maximal (completionIdeal P)

theorem completion_equiv_mem (x : V.Ring) : e x ∈ completionIdeal W ↔ x ∈ completionIdeal V := by
  rw [IsLocalRing.eq_maximalIdeal (completionIdeal_maximal W),
      IsLocalRing.eq_maximalIdeal (completionIdeal_maximal V)]
  exact not_congr (isUnit_map_iff e x)

def completionResidueTransport : residueField V →+* residueField W :=
  (completionResidueEquiv W).toRingHom.comp
    ((Ideal.Quotient.lift (completionIdeal V) ((Ideal.Quotient.mk (completionIdeal W)).comp e.toRingHom)
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((completion_equiv_mem V W e x).mpr hx))).comp
    (completionResidueEquiv V).symm.toRingHom)

theorem completionResidueTransport_apply (x : V.Ring) :
    completionResidueTransport V W e (reductionMap V x) = reductionMap W (e x) := by
  have hv (P : Place a) (y : P.Ring) :
      completionResidueEquiv P (Ideal.Quotient.mk (completionIdeal P) y) = reductionMap P y := by
    simp [completionResidueEquiv,RingHom.quotientKerEquivOfSurjective_apply_mk]
  rw [← hv V x,← hv W (e x)]
  simp [completionResidueTransport]

theorem completion_sign_equiv (u : V.Ringˣ) :
    completionSign W (Units.map e.toMonoidHom u) = completionSign V u := by
  classical
  let _ := residueField_field V
  let _ := residueField_field W
  let _ := residueField_finite V
  let _ := residueField_finite W
  change residueSign _ (Units.map (reductionMap W).toMonoidHom (Units.map e.toMonoidHom u)) =
    residueSign _ (Units.map (reductionMap V).toMonoidHom u)
  rw [residueSign_eq,residueSign_eq]
  apply congrArg tok
  apply decide_eq_decide.mpr
  apply not_congr
  change IsSquare (reductionMap W (e u.val)) ↔ IsSquare (reductionMap V u.val)
  constructor
  · intro h
    have h' := h.map (completionResidueTransport W V e.symm)
    rwa [completionResidueTransport_apply,RingEquiv.symm_apply_apply] at h'
  · intro h
    have h' := h.map (completionResidueTransport V W e)
    rwa [completionResidueTransport_apply] at h'

end Completion

section Factors
variable {a : Side} {p : ℕ} [Fact p.Prime] (Q R : FreshFactor a p)
local instance : Algebra ℤ_[p] Q.place.Ring := Q.integerAlgebra
local instance : Algebra ℤ_[p] R.place.Ring := R.integerAlgebra
local instance : Algebra ℚ_[p] Q.place.L := Q.fieldAlgebra
local instance : Algebra ℚ_[p] R.place.L := R.fieldAlgebra

theorem FreshFactor.coordEquiv_fractionEquiv (e : Q.place.Ring ≃ₐ[ℤ_[p]] R.place.Ring)
    (odd : p ≠ 2) (x : Sq Q.place.L) :
    R.coordEquiv odd (sqMap (Q.fractionEquiv R e).toRingHom x) = Q.coordEquiv odd x := by
  obtain ⟨u,rfl⟩ := quotient_sq_surjective Q.place.L x
  obtain ⟨⟨v,n⟩,rfl⟩ := assemble_surjective Q.uniformizer u
  rw [← cl_unit,show n = Multiplicative.ofAdd n.toAdd from rfl,assemble_eq,sqMap_cl]
  let σ := Q.fractionEquiv R e
  let w := Units.map e.toRingEquiv.toMonoidHom v
  change squareCoordinates R.uniformizer (completionSign R.place)
    (cl (σ (algebraMap Q.place.Ring Q.place.L v.val *
      (algebraMap Q.place.Ring Q.place.L (p : Q.place.Ring))^n.toAdd))) = _
  rw [map_mul,map_zpow₀,Q.fractionEquiv_apply_int,Q.fractionEquiv_apply_int,map_natCast]
  change squareCoordinates R.uniformizer (completionSign R.place)
    (cl (algebraMap R.place.Ring R.place.L w.val *
      (algebraMap R.place.Ring R.place.L (p : R.place.Ring))^n.toAdd)) =
      squareCoordinates Q.uniformizer (completionSign Q.place) _
  rw [squareCoordinates_zpow,squareCoordinates_zpow,completion_sign_equiv]

end Factors

#print axioms FreshFactor.coordEquiv_fractionEquiv
end
end Seven.Tower.Uniform
