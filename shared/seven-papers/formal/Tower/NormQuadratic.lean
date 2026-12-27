import Tower.NormCohomology

namespace Seven.Tower.Norm.Coeff
noncomputable section
variable {S : Sites} (C : Coeff S) (χ : S.G → Bool)

def diagonal : C.Hom (C.induced χ) where
  f := (AddMonoidHom.id _).prod (AddMonoidHom.id _)
  fv _ := (AddMonoidHom.id _).prod (AddMonoidHom.id _)
  eqv := by
    intro g x
    cases e : χ g <;>
      simp only [induced,pairAct,e,Bool.false_eq_true,↓reduceIte] <;> rfl
  eqv_v := by
    intro v g x
    cases e : χ (S.res v g) <;>
      simp only [induced,pairAct,e,Bool.false_eq_true,↓reduceIte] <;> rfl
  nat := by
    intro v x
    rfl

def antiDiagonal : (C.twist χ).Hom (C.induced χ) where
  f := (AddMonoidHom.id _).prod (-(AddMonoidHom.id _))
  fv _ := (AddMonoidHom.id _).prod (-(AddMonoidHom.id _))
  eqv := by
    intro g x
    change C.M at x
    cases e : χ g <;>
      simp only [induced,twist,pairAct,e,Bool.false_eq_true,↓reduceIte]
    · change ((C.act g) x,-(C.act g) x) = ((C.act g) x,(C.act g) (-x))
      rw [map_neg]
    · change (-(C.act g) x,- -(C.act g) x) = ((C.act g) (-x),(C.act g) x)
      rw [map_neg,neg_neg]
  eqv_v := by
    intro v g x
    change C.L v at x
    cases e : χ (S.res v g) <;>
      simp only [induced,twist,pairAct,e,Bool.false_eq_true,↓reduceIte]
    · change ((C.localAct v g) x,-(C.localAct v g) x) = ((C.localAct v g) x,(C.localAct v g) (-x))
      rw [map_neg]
    · change (-(C.localAct v g) x,- -(C.localAct v g) x) = ((C.localAct v g) (-x),(C.localAct v g) x)
      rw [map_neg,neg_neg]
  nat := by
    intro v x
    change C.M at x
    change ((C.embed v) x,-(C.embed v) x) = ((C.embed v) x,(C.embed v) (-x))
    rw [map_neg]

def trace : (C.induced χ).Hom C where
  f := AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _
  fv _ := AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _
  eqv := by
    intro g x
    cases e : χ g <;>
      simp only [induced,pairAct,e,Bool.false_eq_true,↓reduceIte]
    · change (C.act g) x.1 + (C.act g) x.2 = (C.act g) (x.1+x.2)
      rw [map_add]
    · change (C.act g) x.2 + (C.act g) x.1 = (C.act g) (x.1+x.2)
      rw [map_add,add_comm]
  eqv_v := by
    intro v g x
    cases e : χ (S.res v g) <;>
      simp only [induced,pairAct,e,Bool.false_eq_true,↓reduceIte]
    · change (C.localAct v g) x.1 + (C.localAct v g) x.2 = (C.localAct v g) (x.1+x.2)
      rw [map_add]
    · change (C.localAct v g) x.2 + (C.localAct v g) x.1 = (C.localAct v g) (x.1+x.2)
      rw [map_add,add_comm]
  nat := by
    intro v x
    change (C.embed v) x.1 + (C.embed v) x.2 = (C.embed v) (x.1+x.2)
    rw [map_add]

def antiTrace : (C.induced χ).Hom (C.twist χ) where
  f := AddMonoidHom.fst _ _ - AddMonoidHom.snd _ _
  fv _ := AddMonoidHom.fst _ _ - AddMonoidHom.snd _ _
  eqv := by
    intro g x
    cases e : χ g <;>
      simp only [induced,twist,pairAct,e,Bool.false_eq_true,↓reduceIte]
    · change (C.act g) x.1 - (C.act g) x.2 = (C.act g) (x.1-x.2)
      rw [map_sub]
    · change (C.act g) x.2 - (C.act g) x.1 = -(C.act g) (x.1-x.2)
      rw [map_sub,neg_sub]
  eqv_v := by
    intro v g x
    cases e : χ (S.res v g) <;>
      simp only [induced,twist,pairAct,e,Bool.false_eq_true,↓reduceIte]
    · change (C.localAct v g) x.1 - (C.localAct v g) x.2 = (C.localAct v g) (x.1-x.2)
      rw [map_sub]
    · change (C.localAct v g) x.2 - (C.localAct v g) x.1 = -(C.localAct v g) (x.1-x.2)
      rw [map_sub,neg_sub]
  nat := by
    intro v x
    change (C.embed v) x.1 - (C.embed v) x.2 = (C.embed v) (x.1-x.2)
    rw [map_sub]

def conjugate : (C.induced χ).Hom (C.induced χ) where
  f := (AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _)
  fv _ := (AddMonoidHom.snd _ _).prod (AddMonoidHom.fst _ _)
  eqv := by
    intro g x
    cases e : χ g <;>
      simp only [induced,pairAct,e,Bool.false_eq_true,↓reduceIte] <;> rfl
  eqv_v := by
    intro v g x
    cases e : χ (S.res v g) <;>
      simp only [induced,pairAct,e,Bool.false_eq_true,↓reduceIte] <;> rfl
  nat := by
    intro v x
    rfl

theorem cls_onto (C : Coeff S) : Function.Surjective C.cls :=
  QuotientAddGroup.mk'_surjective _

/-- The maps on the locally trivial two-primary cohomology groups
are induced by explicit homomorphisms of coefficient groups. -/
def quadratic : Maps C.Classes (C.twist χ).Classes (C.induced χ).Classes where
  i := (C.diagonal χ).push
  j := (C.antiDiagonal χ).push
  n := (C.trace χ).push
  m := (C.antiTrace χ).push
  σ := (C.conjugate χ).push
  tr := by
    intro u
    obtain ⟨x,rfl⟩ := (C.induced χ).cls_onto u
    rw [Hom.push_cls,Hom.push_cls,Hom.push_cls,← map_add]
    apply congrArg _; apply Subtype.ext; funext g
    change ((x.val g).1 + (x.val g).2,(x.val g).1 + (x.val g).2) =
      ((x.val g).1 + (x.val g).2,(x.val g).2 + (x.val g).1)
    rw [add_comm (x.val g).2]
  skew := by
    intro u
    obtain ⟨x,rfl⟩ := (C.induced χ).cls_onto u
    rw [Hom.push_cls,Hom.push_cls,Hom.push_cls,← map_sub]
    apply congrArg _; apply Subtype.ext; funext g
    change ((x.val g).1 - (x.val g).2,-((x.val g).1 - (x.val g).2)) =
      ((x.val g).1 - (x.val g).2,(x.val g).2 - (x.val g).1)
    rw [neg_sub]
  ni := by
    intro u
    obtain ⟨x,rfl⟩ := C.cls_onto u
    rw [Hom.push_cls,Hom.push_cls,← map_add]
    rfl
  mj := by
    intro u
    obtain ⟨x,rfl⟩ := (C.twist χ).cls_onto u
    rw [Hom.push_cls,Hom.push_cls,← map_add]
    apply congrArg _; apply Subtype.ext; funext g
    change x.val g - -x.val g = x.val g + x.val g
    rw [sub_neg_eq_add]
  nj := by
    intro u
    obtain ⟨x,rfl⟩ := (C.twist χ).cls_onto u
    rw [Hom.push_cls,Hom.push_cls,← map_zero C.cls]
    apply congrArg _; apply Subtype.ext; funext g
    exact add_neg_cancel (x.val g)
  mi := by
    intro u
    obtain ⟨x,rfl⟩ := C.cls_onto u
    rw [Hom.push_cls,Hom.push_cls,← map_zero (C.twist χ).cls]
    apply congrArg _; apply Subtype.ext; funext g
    exact sub_self (x.val g)

theorem composites :
    (∀ x, (C.quadratic χ).N ((C.quadratic χ).R x) = x+x) ∧
    (∀ y, (C.quadratic χ).R ((C.quadratic χ).N y) = y+y) :=
  ⟨(C.quadratic χ).nr,(C.quadratic χ).rn⟩

end
#print axioms quadratic
#print axioms composites
end Seven.Tower.Norm.Coeff
