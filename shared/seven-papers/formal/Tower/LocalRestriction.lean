import Tower.LocalCone

namespace Seven.Tower.Ambient
open Seven.Tower.Norm Seven.Tower.RationalSites
noncomputable section
variable {C : Coeff rational} (h : Compatible C) (v : Place)

include h in
lemma cob_restrict (z : (raw C).cycles) (a : C.M)
    (hz : (raw C).boundary a = z.val) :
    cob C v (C.embed v a) = localCochain C v z := by
  funext g
  change C.localAct v g (C.embed v a) - _ = C.embed v (z.val _)
  rw [← hz]
  exact (show C.embed _ (C.act _ a - a) = _ by rw [map_sub,h]).symm

def localCycles (h : Compatible C) : (raw C).cycles →+ (completionModule C v).cycles where
  toFun z := ⟨localCochain C v z,by
    obtain ⟨lz,hz,_,k,a,ha⟩ := z.property
    refine ⟨(lz.comp (C.embed v)).comp_continuous (localMap v).continuous,?_,
      fun i => Empty.elim i,k,C.embed v a,?_⟩
    · intro g t
      change C.embed v (z.val (localMap v (g*t))) =
        C.embed v (z.val (localMap v g)) + C.localAct v g (C.embed v (z.val (localMap v t)))
      change Field.absoluteGaloisGroup (completion v) at g t
      exact (congrArg (fun y => C.embed v (z.val y)) (map_mul (localMap v) g t)).trans
        ((congrArg (C.embed v) (hz _ _)).trans ((map_add (C.embed v) _ _).trans
          (congrArg (fun y => C.embed v (z.val (localMap v g)) + y)
            (h v g (z.val (localMap v t))))))
    · change cob C v (C.embed v a) = _
      have hb := cob_restrict h v ((2^k:ℕ) • z) a ha
      rw [map_nsmul] at hb
      exact hb⟩
  map_zero' := Subtype.ext (localCochain C v).map_zero
  map_add' _ _ := Subtype.ext ((localCochain C v).map_add _ _)

include h in
theorem compatibleBoundary (z : (raw C).cycles) (w : C.M)
    (rel : (z,w) ∈ (raw C).resolution.B) :
    (localCycles v h z, C.embed v w) ∈ (completionModule C v).resolution.B := by
  change z.val - (raw C).boundary w = 0 at rel
  exact sub_eq_zero.mpr (cob_restrict h v z w (sub_eq_zero.mp rel).symm).symm

def localLift (h : Compatible C) : (doubling C).lifts →+ (localDouble C v).lifts where
  toFun x := ⟨(localCycles v h x.val.1, C.embed v x.val.2),by
    have e := compatibleBoundary h v ((2:ℕ) • x.val.1) x.val.2 x.property
    exact Eq.mp (congrArg (fun z : (completionModule C v).cycles =>
      (z, C.embed v x.val.2) ∈ (completionModule C v).resolution.B)
      (map_nsmul (localCycles v h) 2 x.val.1)) e⟩
  map_zero' := Subtype.ext (Prod.ext (localCycles v h).map_zero (C.embed v).map_zero)
  map_add' _ _ := Subtype.ext (Prod.ext ((localCycles v h).map_add _ _) ((C.embed v).map_add _ _))

include h in
theorem localRel :
    (doubling C).relations ≤ (localDouble C v).relations.comap (localLift v h) := by
  rintro ⟨x,hx⟩ ⟨⟨z,a⟩,hb,he⟩
  change (z,(2:ℕ) • a) = x at he
  subst x
  exact ⟨(localCycles v h z,C.embed v a),compatibleBoundary h v z a hb,
    Prod.ext rfl (map_nsmul (C.embed v) 2 a).symm⟩

def localH (h : Compatible C) : H C →+ LocalH C v :=
  QuotientAddGroup.map _ _ (localLift v h) (localRel h v)

include h in
theorem local_square (p : Seven.Descent.Global.PlaceQ) (x : H C) :
    forgetLocal C (place p) (localH (place p) h x) = loc h p (forgetTwo C x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (doubling C).relations x
  rfl

end
#print axioms local_square
end Seven.Tower.Ambient
