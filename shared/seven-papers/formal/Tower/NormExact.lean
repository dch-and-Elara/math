import Tower.NormResolution
import Tower.NormFixed

namespace Seven.Tower.Norm
noncomputable section
namespace Resolution
variable {Y T Y' T' U X : Type} [AddCommGroup Y] [AddCommGroup T]
    [AddCommGroup Y'] [AddCommGroup T'] [AddCommGroup U] [AddCommGroup X]
    (E : Resolution Y T) (D : Resolution Y' T') (R : Resolution U X)

def prod : Resolution (Y × Y') (T × T') where
  W := E.W × D.W
  Z := E.Z × D.Z
  pts := inferInstance
  coc := inferInstance
  B := {
    carrier := {t | (t.1.1,t.2.1) ∈ E.B ∧ (t.1.2,t.2.2) ∈ D.B}
    zero_mem' := ⟨E.B.zero_mem,D.B.zero_mem⟩
    add_mem' := fun h k => ⟨E.B.add_mem h.1 k.1,D.B.add_mem h.2 k.2⟩
    neg_mem' := fun h => ⟨E.B.neg_mem h.1,D.B.neg_mem h.2⟩ }
  k := E.k.prodMap D.k
  q := E.q.prodMap D.q
  inj := fun _ _ h => Prod.ext (E.inj (congrArg Prod.fst h)) (D.inj (congrArg Prod.snd h))
  onto := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := E.onto x
    obtain ⟨b,rfl⟩ := D.onto y
    exact ⟨(a,b),rfl⟩
  fixed := by
    rintro ⟨x,y⟩
    change ((0,x) ∈ E.B ∧ (0,y) ∈ D.B) ↔ _
    rw [E.fixed,D.fixed]
    constructor
    · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      exact ⟨(a,b),rfl⟩
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨⟨a,congrArg Prod.fst h⟩,⟨b,congrArg Prod.snd h⟩⟩
  exact := by
    rintro ⟨x,y⟩
    change (E.q x,D.q y) = (0,0) ↔ _
    rw [Prod.mk.injEq,E.exact,D.exact]
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b),ha,hb⟩
    · rintro ⟨⟨a,b⟩,ha,hb⟩
      exact ⟨⟨a,ha⟩,⟨b,hb⟩⟩

namespace Arrow
variable {E D R}

def prod {i : U →+ Y} {j : U →+ Y'} {u : X →+ T} {v : X →+ T'}
    (a : R.Arrow E i u) (b : R.Arrow D j v) :
    R.Arrow (E.prod D) (i.prod j) (u.prod v) where
  w := a.w.prod b.w
  z := a.z.prod b.z
  pt _ := Prod.ext (a.pt _) (b.pt _)
  cl _ := Prod.ext (a.cl _) (b.cl _)
  cob _ _ h := ⟨a.cob _ _ h,b.cob _ _ h⟩

def coprod {i : Y →+ U} {j : Y' →+ U} {u : T →+ X} {v : T' →+ X}
    (a : E.Arrow R i u) (b : D.Arrow R j v) :
    (E.prod D).Arrow R (i.coprod j) (u.coprod v) where
  w := a.w.coprod b.w
  z := a.z.coprod b.z
  pt y := (congrArg₂ (· + ·) (a.pt y.1) (b.pt y.2)).trans (R.k.map_add _ _).symm
  cl x := (R.q.map_add _ _).trans (congrArg₂ (· + ·) (a.cl x.1) (b.cl x.2))
  cob _ _ h := R.B.add_mem (a.cob _ _ h.1) (b.cob _ _ h.2)

end Arrow
end Resolution

namespace Coeff
variable {S : Sites} (C : Coeff S)

/-- Fixed points and continuous locally trivial cohomology for
the same global coefficient module. -/
def resolution : Resolution (fixedPoints C.act) C.Classes where
  W := C.M
  Z := C.cycles
  pts := inferInstance
  coc := inferInstance
  B := (C.cycles.subtype.comp (AddMonoidHom.fst _ _) -
    C.boundary.comp (AddMonoidHom.snd _ _)).ker
  k := (fixedPoints C.act).subtype
  q := C.cls
  inj := Subtype.val_injective
  onto := QuotientAddGroup.mk'_surjective _
  fixed := by
    intro w
    change (0 : S.G → C.M) - C.boundary w = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro h
      refine ⟨⟨w,fun g => ?_⟩,rfl⟩
      exact sub_eq_zero.mp (congrFun h.symm g)
    · rintro ⟨w,rfl⟩
      exact funext fun g => (sub_eq_zero.mpr (w.property g)).symm
  exact := by
    intro z
    change QuotientAddGroup.mk' C.principal z = 0 ↔
      ∃ w, z.val - C.boundary w = 0
    rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
    exact exists_congr fun _ => eq_comm.trans sub_eq_zero.symm

def Hom.fixed {C D : Coeff S} (F : C.Hom D) :
    fixedPoints C.act →+ fixedPoints D.act where
  toFun x := ⟨F.f x.val,fun g => (F.eqv g x.val).symm.trans (congrArg F.f (x.property g))⟩
  map_zero' := Subtype.ext F.f.map_zero
  map_add' _ _ := Subtype.ext (F.f.map_add _ _)

def Hom.arrow {C D : Coeff S} (F : C.Hom D) :
    C.resolution.Arrow D.resolution F.fixed F.push where
  w := F.f
  z := F.onCycles
  pt _ := rfl
  cl _ := rfl
  cob := by
    intro x a h
    change C.M at a
    change x.val - C.boundary a = 0 at h
    change (F.onCycles x).val - D.boundary (F.f a) = 0
    rw [sub_eq_zero]
    funext g
    change F.f (x.val g) = D.act g (F.f a) - F.f a
    rw [sub_eq_zero.mp h]
    change F.f (C.act g a - a) = _
    rw [map_sub,F.eqv]

variable (χ : S.G → Bool)

def forward : (C.induced χ).resolution.Arrow (C.resolution.prod (C.twist χ).resolution)
    (C.global χ).q.N (C.quadratic χ).N :=
  (C.trace χ).arrow.prod (C.antiTrace χ).arrow

def backward : (C.resolution.prod (C.twist χ).resolution).Arrow (C.induced χ).resolution
    (C.global χ).q.R (C.quadratic χ).R :=
  (C.diagonal χ).arrow.coprod (C.antiDiagonal χ).arrow

end Coeff
end
#print axioms Coeff.resolution
#print axioms Coeff.forward
#print axioms Coeff.backward
end Seven.Tower.Norm
