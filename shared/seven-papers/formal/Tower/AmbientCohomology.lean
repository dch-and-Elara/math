import Tower.RationalExact
import Tower.GeometricPoints
import Tower.NormExact

namespace Seven.Tower.Ambient
open Seven.Descent.Global Seven.Tower.Norm Seven.Tower.LocalGlobal Seven.Tower.RationalSites
noncomputable section

def place (p : PlaceQ) : Place :=
  if h : p.val = 0 then none else some ⟨p.val,p.property.resolve_left h⟩

theorem covers : Function.Surjective place := by
  rintro (_|⟨p,hp⟩)
  · exact ⟨⟨0,.inl rfl⟩,rfl⟩
  · exact ⟨⟨p,.inr hp⟩,by simp [place,hp.ne_zero]⟩

variable (C : Coeff rational)

/-- No local vanishing condition in the ambient Weil–Châtelet group.
The global cocycles remain continuous and two-primary. -/
abbrev raw : Coeff rational :=
  { C with
    L := fun _ => PUnit
    abv := fun _ => inferInstance
    embed := fun _ => 0
    localAct := fun _ _ => 0 }

abbrev WC := (raw C).Classes

def cob (v : Place) : C.L v →+ (rational.Gv v → C.L v) where
  toFun x g := C.localAct v g x - x
  map_zero' := by ext; simp
  map_add' x y := by funext g; simp; abel

abbrev obstruction (v : Place) := (rational.Gv v → C.L v) ⧸ (cob C v).range

def localCochain (v : Place) : (raw C).cycles →+ (rational.Gv v → C.L v) where
  toFun z g := C.embed v (z.val (rational.res v g))
  map_zero' := by funext g; exact map_zero _
  map_add' x y := by funext g; exact map_add _ _ _

def Compatible : Prop := ∀ v g x,
  C.embed v (C.act (rational.res v g) x) = C.localAct v g (C.embed v x)

variable {C} (h : Compatible C)

def loc (h : Compatible C) (p : PlaceQ) : WC C →+ obstruction C (place p) :=
  QuotientAddGroup.lift (raw C).principal
    ((QuotientAddGroup.mk' (cob C (place p)).range).comp (localCochain C (place p))) (by
      intro z hz
      obtain ⟨x,hx⟩ := hz
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨C.embed _ x,?_⟩
      funext g
      change C.localAct _ g (C.embed _ x) - _ = C.embed _ (z.val _)
      change C.boundary x = z.val at hx
      rw [← hx]
      exact (show C.embed _ (C.act _ x - x) = _ by rw [map_sub,h]).symm)

lemma loc_iff (z : (raw C).cycles) (p : PlaceQ) :
    loc h p ((raw C).cls z) = 0 ↔ ∃ t : C.L (place p), ∀ g,
      C.embed (place p) (z.val (rational.res (place p) g)) = C.localAct (place p) g t - t := by
  change QuotientAddGroup.mk' (cob C (place p)).range (localCochain C (place p) z) = 0 ↔ _
  rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
  exact exists_congr (fun t => eq_comm.trans funext_iff)

def forget (C : Coeff rational) : C.cycles →+ (raw C).cycles where
  toFun z := ⟨z.val,z.property.1,z.property.2.1,
    fun _ => ⟨0,fun _ => Subsingleton.elim _ _⟩,z.property.2.2.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def incl (C : Coeff rational) : C.Classes →+ WC C :=
  QuotientAddGroup.lift C.principal ((raw C).cls.comp (forget C)) (by
    intro z hz
    exact (QuotientAddGroup.eq_zero_iff _).mpr (show forget C z ∈ (raw C).principal from hz))

lemma incl_injective (C : Coeff rational) : Function.Injective (incl C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro t
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective C.principal t
  intro hz
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (show forget C z ∈ (raw C).principal from (QuotientAddGroup.eq_zero_iff _).mp hz)

lemma image : (incl C).range = primary (loc h) := by
  ext t
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨?_,(raw C).primary _⟩
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective C.principal a
    exact (sha_iff _ _).mpr fun p => (loc_iff h (forget C z) p).mpr (z.property.2.2.1 _)
  · intro ht
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (raw C).principal t
    have L : ∀ v, ∃ t : C.L v, ∀ g,
        C.embed v (z.val (rational.res v g)) = C.localAct v g t - t := by
      intro v
      obtain ⟨p,rfl⟩ := covers v
      exact (loc_iff h z p).mp ((sha_iff _ _).mp ht.1 p)
    exact ⟨C.cls ⟨z.val,z.property.1,z.property.2.1,L,z.property.2.2.2⟩,rfl⟩

def identify : primary (loc h) ≃+ C.Classes :=
  (AddEquiv.addSubgroupCongr (image h).symm).trans
    (AddEquiv.ofBijective (incl C).rangeRestrict ⟨fun _ _ e => incl_injective C (congrArg Subtype.val e),
      (incl C).rangeRestrict_surjective⟩).symm

theorem twisted_compatible (d : ℚ) : Compatible (twisted Jacobian.geometric d) := by
  intro v g x
  change Jacobian.geometric.embed v
    ((if character d (rational.res v g) then -Jacobian.geometric.act (rational.res v g)
      else Jacobian.geometric.act (rational.res v g)) x) =
    (if character d (rational.res v g) then -Jacobian.geometric.localAct v g
      else Jacobian.geometric.localAct v g) (Jacobian.geometric.embed v x)
  split
  · exact (map_neg (Jacobian.geometric.embed v) (Jacobian.geometric.act (rational.res v g) x)).trans
      (congrArg Neg.neg (Jacobian.embed_equivariant v g x))
  · exact Jacobian.embed_equivariant v g x

end
#print axioms identify
#print axioms twisted_compatible
end Seven.Tower.Ambient
