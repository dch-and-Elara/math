import Tower.NormTransfer

namespace Seven.Tower.Norm
noncomputable section

/-- A simultaneous presentation of fixed points and locally trivial
primary classes. B is the graph z = d(w) restricted to admissible cocycles. -/
structure Resolution (Y T : Type) [AddCommGroup Y] [AddCommGroup T] where
  W : Type
  Z : Type
  pts : AddCommGroup W
  coc : AddCommGroup Z
  B : AddSubgroup (Z × W)
  k : Y →+ W
  q : Z →+ T
  inj : Function.Injective k
  onto : Function.Surjective q
  fixed : ∀ w, (0,w) ∈ B ↔ w ∈ k.range
  exact : ∀ z, q z = 0 ↔ ∃ w, (z,w) ∈ B

attribute [instance] Resolution.pts Resolution.coc

namespace Resolution
variable {Y T Y' T' : Type} [AddCommGroup Y] [AddCommGroup T]
    [AddCommGroup Y'] [AddCommGroup T'] (E : Resolution Y T) (D : Resolution Y' T')

structure Arrow (g : Y →+ Y') (f : T →+ T') where
  w : E.W →+ D.W
  z : E.Z →+ D.Z
  pt : ∀ y, w (E.k y) = D.k (g y)
  cl : ∀ x, D.q (z x) = f (E.q x)
  cob : ∀ x a, (x,a) ∈ E.B → (z x,w a) ∈ D.B

namespace Arrow
variable {E D} {g : Y →+ Y'} {f : T →+ T'} (A : Arrow E D g f)

/-- Pairs consisting of an everywhere locally soluble cocycle and a
global geometric trivialization of its image. -/
def lifts : AddSubgroup (E.Z × D.W) :=
  D.B.comap (A.z.prodMap (AddMonoidHom.id D.W))

def relations : AddSubgroup A.lifts :=
  (E.B.map ((AddMonoidHom.id E.Z).prodMap A.w)).comap A.lifts.subtype

abbrev Sel := A.lifts ⧸ A.relations
def proj : A.lifts →+ A.Sel := QuotientAddGroup.mk' A.relations

def connect : Y' →+ A.lifts where
  toFun y := ⟨(0,D.k y),by
    change (A.z 0,D.k y) ∈ D.B
    rw [map_zero]
    exact (D.fixed _).mpr ⟨y,rfl⟩⟩
  map_zero' := Subtype.ext (Prod.ext rfl D.k.map_zero)
  map_add' x y := Subtype.ext (Prod.ext (zero_add _).symm (D.k.map_add x y))

theorem connect_ker (y : Y') : A.proj (A.connect y) = 0 ↔ y ∈ g.range := by
  rw [proj,AddMonoidHom.mem_ker.symm,QuotientAddGroup.ker_mk']
  constructor
  · rintro ⟨⟨z,a⟩,hb,h⟩
    have hz : z = 0 := congrArg Prod.fst h
    subst z
    obtain ⟨t,rfl⟩ := (E.fixed a).mp hb
    exact ⟨t,D.inj ((A.pt t).symm.trans (congrArg Prod.snd h))⟩
  · rintro ⟨t,rfl⟩
    exact ⟨(0,E.k t),(E.fixed _).mpr ⟨t,rfl⟩,Prod.ext rfl (A.pt t)⟩

def δ : (Y' ⧸ g.range) →+ A.Sel :=
  QuotientAddGroup.lift g.range (A.proj.comp A.connect)
    (fun y hy => (A.connect_ker y).mpr hy)

theorem δ_inj : Function.Injective A.δ := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective g.range y
  exact fun h => (QuotientAddGroup.eq_zero_iff _).mpr ((A.connect_ker b).mp h)

def forget : A.lifts →+ f.ker where
  toFun u := ⟨E.q u.val.1,by
    rw [AddMonoidHom.mem_ker,← A.cl]
    exact (D.exact _).mpr ⟨u.val.2,u.property⟩⟩
  map_zero' := Subtype.ext E.q.map_zero
  map_add' _ _ := Subtype.ext (E.q.map_add _ _)

def ρ : A.Sel →+ f.ker := QuotientAddGroup.lift A.relations A.forget (by
  rintro u ⟨⟨z,a⟩,hb,h⟩
  rw [AddMonoidHom.mem_ker]
  apply Subtype.ext
  change E.q u.val.1 = 0
  have e : z = u.val.1 := congrArg Prod.fst h
  rw [← e]
  exact (E.exact _).mpr ⟨a,hb⟩)

theorem ρ_onto : Function.Surjective A.ρ := by
  rintro ⟨t,ht⟩
  obtain ⟨x,rfl⟩ := E.onto t
  obtain ⟨w,hw⟩ := (D.exact _).mp ((A.cl x).trans (AddMonoidHom.mem_ker.mp ht))
  exact ⟨A.proj ⟨(x,w),hw⟩,rfl⟩

theorem exactness : A.δ.range = A.ρ.ker := by
  apply le_antisymm
  · rintro _ ⟨b,rfl⟩
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective g.range b
    rw [AddMonoidHom.mem_ker]
    exact Subtype.ext E.q.map_zero
  · intro s
    obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective A.relations s
    intro hu
    have he : E.q u.val.1 = 0 := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hu)
    obtain ⟨a,ha⟩ := (E.exact _).mp he
    have e : (0,u.val.2 - A.w a) ∈ D.B := by
      have h : (A.z u.val.1,u.val.2) ∈ D.B := u.property
      simpa only [Prod.mk_sub_mk,sub_self] using D.B.sub_mem h (A.cob _ _ ha)
    obtain ⟨b,hb⟩ := (D.fixed _).mp e
    refine ⟨QuotientAddGroup.mk' _ b,?_⟩
    change A.proj (A.connect b) = A.proj u
    symm
    rw [← sub_eq_zero,← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨(u.val.1,a),ha,Prod.ext ?_ ?_⟩
    · exact (sub_zero _).symm
    change A.w a = u.val.2 - D.k b
    rw [hb,sub_sub_cancel]

def sequence [Finite A.Sel] : Exact g f :=
  ⟨A.Sel,_,inferInstance,A.δ,A.ρ,A.δ_inj,A.ρ_onto,A.exactness⟩

end Arrow
end Resolution
end
#print axioms Resolution.Arrow.sequence
#print axioms Resolution.Arrow.exactness
end Seven.Tower.Norm
