import Tower.UniformCompletion
import Tower.UniformLocalGeometry

namespace Seven.Tower.Uniform
open Seven.Descent Seven.Descent.Global NumberField IsLocalRing
noncomputable section
set_option linter.unusedSectionVars false

section DVR
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] {t : R} (ht : Irreducible t)

lemma squareCoordinates_zpow (χ : Rˣ →* Sign) (u : Rˣ) (n : ℤ) :
    squareCoordinates (K:=K) ht χ (cl (algebraMap R K u.val*(algebraMap R K t)^n)) =
      (Multiplicative.ofAdd (n : ZMod 2),χ u) := by
  rw [← assemble_eq ht u n,cl_unit]
  change unitCoordinates ht χ (assemble ht (u,Multiplicative.ofAdd n)) = _
  simp only [unitCoordinates,MonoidHom.comp_apply,MonoidHom.prod_apply,MulEquiv.coe_toMonoidHom,
    normalize_apply,MonoidHom.snd_apply,MonoidHom.fst_apply]
  rfl

lemma squareCoordinates_ker (χ : Rˣ →* Sign)
    (lift : ∀ u : Rˣ, χ u = 1 → IsSquare u.val) {x : Sq K}
    (one : squareCoordinates ht χ x = 1) : x = 1 := by
  obtain ⟨a,rfl⟩ := quotient_sq_surjective K x
  obtain ⟨⟨u,n⟩,rfl⟩ := assemble_surjective ht a
  rw [← cl_unit,show n = Multiplicative.ofAdd n.toAdd from rfl,assemble_eq] at one ⊢
  rw [squareCoordinates_zpow] at one
  have h0 : (n.toAdd : ZMod 2) = 0 := congrArg (fun z : Coord => z.1.toAdd) one
  have h1 : χ u = 1 := congrArg Prod.snd one
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n.toAdd 2).mp h0
  rw [cl_eq]
  apply ((lift u h1).map (algebraMap R K)).mul
  exact ⟨(algebraMap R K t)^j,by rw [hj,mul_comm,zpow_mul,show (↑(2:ℕ):ℤ) = 2 from rfl,
    zpow_two]⟩

def squareCoordinatesEquiv (χ : Rˣ →* Sign)
    (lift : ∀ u : Rˣ, χ u = 1 → IsSquare u.val) (hit : Function.Surjective χ) :
    Sq K ≃* Coord := by
  apply MulEquiv.ofBijective (squareCoordinates ht χ)
  refine ⟨?_,?_⟩
  · intro x y h
    apply (sq_eq _ _).mp
    apply squareCoordinates_ker ht χ lift
    rw [map_mul,h,coor_sq]
  · rintro ⟨i,b⟩
    obtain ⟨u,hu⟩ := hit b
    refine ⟨cl (algebraMap R K (u.val*t ^ (readBit i).toNat)),?_⟩
    rw [squareCoordinates_apply, hu]
    congr 1
    rw [← tok_read i]
    generalize readBit i = c
    cases c <;> rfl
end DVR

section Completion
variable {a : Side} (v : Place a) (odd : (2:O a) ∉ ideal v.g)
attribute [local instance] residueField_field residueField_finite place_ideal_maximal

include odd in
lemma residue_odd : ringChar (residueField v) ≠ 2 := by
  intro h
  apply odd
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_ofNat,← show (↑(2:ℕ):residueField v) = 2 from rfl,← h]
  exact (ringChar.spec (residueField v) (ringChar (residueField v))).mpr (dvd_refl _)

include odd in
lemma completion_sign_lift (u : v.Ringˣ) (h : completionSign v u = 1) :
    IsSquare u.val := by
  let I := ideal v.g
  let J := completionIdeal v
  let _ : J.IsMaximal := completionIdeal_maximal v
  let _ : IsAdicComplete J v.Ring := AdicCompletion.isAdicComplete_self I I.fg_of_isNoetherianRing
  let _ := isLocalRing_of_isAdicComplete_maximal J
  let ρ := reductionMap v
  have e : ρ u.val ≠ 0 := (u.isUnit.map ρ).ne_zero
  have hs : IsSquare (ρ u.val) := by
    classical
    change residueSign _ (Units.map ρ.toMonoidHom u) = 1 at h
    rw [residueSign_eq,← tok_false, tok_inj.eq_iff,decide_eq_false_iff_not,not_not] at h
    exact h
  obtain ⟨r,hr⟩ := hs
  obtain ⟨y,hy⟩ := AdicCompletion.evalOneₐ_surjective I r
  have he : ρ y = r := hy
  have ker : RingHom.ker ρ = J := AdicCompletion.ker_evalOneₐ_eq_map I I.fg_of_isNoetherianRing
  have yu : IsUnit y := by
    by_contra nh
    have hm : y ∈ maximalIdeal v.Ring := nh
    rw [← IsLocalRing.eq_maximalIdeal (show J.IsMaximal from inferInstance),← ker,RingHom.mem_ker] at hm
    exact e (by rw [hr,← he,hm,zero_mul])
  have two : IsUnit (2:v.Ring) := by simpa only [map_ofNat] using completion_unit odd
  apply square_of_unit_derivative (I:=J) (two.mul yu)
  rw [← ker,RingHom.mem_ker,map_sub,map_pow,he,sq,hr,sub_self]

include odd in
lemma completion_sign_hit : Function.Surjective (completionSign v) := by
  intro b
  rw [← tok_read b]
  cases h : readBit b
  · exact ⟨1,map_one _⟩
  · let _ := Fintype.ofFinite (residueField v)
    classical
    obtain ⟨r,hr⟩ := quadraticChar_exists_neg_one (F := residueField v) (residue_odd v odd)
    have rn : r ≠ 0 := by
      intro e
      rw [e,quadraticChar_zero] at hr
      omega
    let I := ideal v.g
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective r
    have nx : x ∉ I := fun e => rn (hx ▸ Ideal.Quotient.eq_zero_iff_mem.mpr e)
    obtain ⟨u,hu⟩ := completion_unit nx
    refine ⟨u,?_⟩
    change residueSign _ (Units.map (reductionMap v).toMonoidHom u) = _
    rw [residueSign_eq]
    have e : (Units.map (reductionMap v).toMonoidHom u).val = r :=
      (congrArg (reductionMap v) hu).trans hx
    rw [e]
    simp [(quadraticChar_neg_one_iff_not_isSquare.mp hr)]

def completionCoordinates {t : v.Ring} (ht : Irreducible t) : Sq v.L ≃* Coord :=
  squareCoordinatesEquiv ht (completionSign v) (completion_sign_lift v odd) (completion_sign_hit v odd)

end Completion

#print axioms completionCoordinates
end
end Seven.Tower.Uniform
