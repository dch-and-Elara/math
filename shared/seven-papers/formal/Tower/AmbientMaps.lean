import Tower.DoubleHom
import Tower.AllSubfields

namespace Seven.Tower.Ambient
open Seven.Descent.Global Seven.Tower.Norm Seven.Tower.RationalSites
noncomputable section
variable {C D : Coeff rational}

def extend (f : C.Hom D) : (raw C).Hom (raw D) where
  f := f.f
  fv _ := 0
  eqv := f.eqv
  eqv_v _ _ _ := Subsingleton.elim _ _
  nat _ _ := Subsingleton.elim _ _

theorem incl_natural (f : C.Hom D) (x : C.Classes) :
    incl D (f.push x) = (extend f).push (incl C x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective C.principal x
  rfl

theorem incl_identify (h : Compatible C) (x : LocalGlobal.primary (loc h)) :
    incl C (identify h x) = x.val := by
  obtain ⟨y,rfl⟩ := (identify h).symm.surjective x
  rw [AddEquiv.apply_symm_apply]
  rfl

def transfer (e : C = D) : WC C ≃+ WC D := classCongr (congrArg raw e)

theorem incl_congr (e : C = D) (x : C.Classes) :
    incl D (classCongr e x) = transfer e (incl C x) := by subst D; rfl

variable {n : ℕ} {F : Primes.Data} {a : Seven.Characters.Cube n} {d : ℚ}
theorem line_eq (avoid : ¬ F.good 85121) (h : d = F.twist a) :
    left d = Jacobian.geometric.line (signature F n) a := by
  rw [h,left,twisted,char_eq F avoid]
  rfl

def raiseTo (avoid : ¬ F.good 85121) (h : d = F.twist a) :
    WC (left d) →+ WC (Jacobian.geometric.weil (signature F n)) :=
  (extend (Jacobian.geometric.restriction (signature F n) a)).push.comp
    (transfer (line_eq avoid h)).toAddMonoidHom

theorem raiseTo_restrict (avoid : ¬ F.good 85121) (h : d = F.twist a)
    (x : LocalGlobal.primary (loc (twisted_compatible d))) :
    incl _ ((Jacobian.geometric.restriction (signature F n) a).push
      (classCongr (line_eq avoid h) (identify (twisted_compatible d) x))) =
      raiseTo avoid h x.val := by
  rw [incl_natural,incl_congr,incl_identify]
  rfl

end
#print axioms raiseTo_restrict
end Seven.Tower.Ambient
