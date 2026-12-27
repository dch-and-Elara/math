import Tower.AmbientMaps

namespace Seven.Tower.Ambient
open Seven.Tower.Norm Seven.Tower.RationalSites
noncomputable section
variable {C D : Coeff rational}
section
variable (f : C.Hom D)

/-- Apply an equivariant map to the continuous cocycle and its trivialization. -/
def mapLift : (doubling C).lifts →+ (doubling D).lifts where
  toFun x := ⟨((extend f).onCycles x.val.1, f.f x.val.2),by
    have h := (extend f).arrow.cob _ _ x.property
    change ((extend f).onCycles ((2:ℕ) • x.val.1), f.f x.val.2) ∈ (raw D).resolution.B at h
    exact Eq.mp (congrArg (fun z : (raw D).cycles => (z, f.f x.val.2) ∈ (raw D).resolution.B)
      (map_nsmul (extend f).onCycles 2 x.val.1)) h⟩
  map_zero' := Subtype.ext (Prod.ext (extend f).onCycles.map_zero f.f.map_zero)
  map_add' _ _ := Subtype.ext (Prod.ext ((extend f).onCycles.map_add _ _) (f.f.map_add _ _))

theorem mapRel :
    (doubling C).relations ≤ (doubling D).relations.comap (mapLift f) := by
  rintro ⟨x,hx⟩ ⟨⟨z,a⟩,hb,he⟩
  change (z,(2:ℕ) • a) = x at he
  subst x
  refine ⟨((extend f).onCycles z, f.f a),(extend f).arrow.cob z a hb,?_⟩
  exact Prod.ext rfl (map_nsmul f.f 2 a).symm

def mapH : H C →+ H D :=
  QuotientAddGroup.map _ _ (mapLift f) (mapRel f)

lemma mapH_connect (x : Points C) :
    mapH f (connect C x) = connect D (f.fixed x) := by
  change (doubling D).proj (mapLift f ((doubling C).connect x)) =
    (doubling D).proj ((doubling D).connect (f.fixed x))
  exact congrArg (doubling D).proj (Subtype.ext (Prod.ext (extend f).onCycles.map_zero rfl))

lemma forget_mapH (x : H C) :
    forgetTwo D (mapH f x) = (extend f).push (forgetTwo C x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (doubling C).relations x
  rfl

end

def transferH (e : C = D) : H C ≃+ H D := match e with | rfl => AddEquiv.refl _

lemma forget_transferH (e : C = D) (x : H C) :
    forgetTwo D (transferH e x) = transfer e (forgetTwo C x) := by subst D; rfl

variable {n : ℕ} {F : Primes.Data} {a : Seven.Characters.Cube n} {d : ℚ}

def raiseH (avoid : ¬ F.good 85121) (h : d = F.twist a) :
    H (left d) →+ H (Jacobian.geometric.weil (signature F n)) :=
  (mapH (Jacobian.geometric.restriction (signature F n) a)).comp
    (transferH (line_eq avoid h)).toAddMonoidHom

lemma forget_raiseH (avoid : ¬ F.good 85121) (h : d = F.twist a) (x : H (left d)) :
    forgetTwo _ (raiseH avoid h x) = raiseTo avoid h (forgetTwo _ x) := by
  simp only [raiseH,raiseTo,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    forget_mapH,forget_transferH]

end
#print axioms mapH_connect
#print axioms forget_raiseH
end Seven.Tower.Ambient
