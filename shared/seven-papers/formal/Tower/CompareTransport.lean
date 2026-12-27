import Tower.CompareShapiro

namespace Seven.Tower.Compare
open Seven.Tower.Norm
noncomputable section

variable {S T : Sites} (C : Coeff S)

def Crossed (z : S.G → C.M) : Prop := ∀ g h, z (g*h) = z g + C.act g (z h)

def LocalTest (v : S.V) (z : S.G → C.M) : Prop :=
  ∃ a : C.L v, ∀ g, C.embed v (z (S.res v g)) = C.localAct v g a - a

structure GlobalIso (A : Coeff T) where
  grp : S.G ≃* T.G
  continuous : Continuous grp
  continuous_inv : Continuous grp.symm
  coeff : C.M ≃+ A.M
  equivariant : ∀ g x, coeff (C.act g x) = A.act (grp g) (coeff x)

namespace GlobalIso
variable {C} {A : Coeff T} (e : GlobalIso C A)

def symm : GlobalIso A C where
  grp := e.grp.symm
  continuous := e.continuous_inv
  continuous_inv := e.continuous
  coeff := e.coeff.symm
  equivariant g x := by
    apply e.coeff.injective
    rw [e.coeff.apply_symm_apply,e.equivariant,e.grp.apply_symm_apply,e.coeff.apply_symm_apply]

def push (z : S.G → C.M) : T.G → A.M := fun g => e.coeff (z (e.grp.symm g))

theorem symm_push (z : S.G → C.M) : e.symm.push (e.push z) = z := by
  funext g
  simp [push,symm]

theorem push_symm (z : T.G → A.M) : e.push (e.symm.push z) = z := e.symm.symm_push z

theorem push_crossed {z : S.G → C.M} (h : Crossed C z) : Crossed A (e.push z) := by
  unfold Crossed at h
  intro g t
  simp only [push,map_mul,h,map_add,e.equivariant,e.grp.apply_symm_apply]

theorem push_boundary (x : C.M) : e.push (C.boundary x) = A.boundary (e.coeff x) := by
  funext g
  change e.coeff (C.act (e.grp.symm g) x - x) = _
  rw [map_sub,e.equivariant,e.grp.apply_symm_apply]
  rfl

def onCycles (loc : ∀ z, Crossed C z → (∀ v, LocalTest C v z) →
    ∀ w, LocalTest A w (e.push z)) : C.cycles →+ A.cycles where
  toFun z := ⟨e.push z.val,by
    obtain ⟨h,c,l,k,a,ha⟩ := z.property
    refine ⟨(h.comp e.coeff).comp_continuous e.continuous_inv,e.push_crossed c,loc _ c l,
      k,e.coeff a,?_⟩
    rw [← e.push_boundary,ha]
    funext g
    exact map_nsmul e.coeff _ _⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero e.coeff)
  map_add' x y := Subtype.ext (funext fun _ => map_add e.coeff _ _)

theorem respects (loc : ∀ z, Crossed C z → (∀ v, LocalTest C v z) →
    ∀ w, LocalTest A w (e.push z)) : C.principal ≤ A.principal.comap (e.onCycles loc) := by
  rintro z ⟨a,ha⟩
  exact ⟨e.coeff a,(e.push_boundary a).symm.trans (congrArg e.push ha)⟩

def onClasses (loc : ∀ z, Crossed C z → (∀ v, LocalTest C v z) →
    ∀ w, LocalTest A w (e.push z)) : C.Classes →+ A.Classes :=
  QuotientAddGroup.map _ _ (e.onCycles loc) (e.respects loc)

def classes (h : ∀ z, Crossed C z → ((∀ v, LocalTest C v z) ↔
    ∀ w, LocalTest A w (e.push z))) : C.Classes ≃+ A.Classes := by
  let f := e.onClasses (fun z c => (h z c).mp)
  let g := e.symm.onClasses (fun z c l => (h _ (e.symm.push_crossed c)).mpr (by
    rwa [e.push_symm]))
  have hf : Function.LeftInverse g f := by
    intro y
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective C.principal y
    apply congrArg C.cls
    apply Subtype.ext
    exact e.symm_push z.val
  have hg : Function.RightInverse g f := by
    intro y
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective A.principal y
    apply congrArg A.cls
    apply Subtype.ext
    exact e.push_symm z.val
  exact AddEquiv.ofBijective f ⟨hf.injective,hg.surjective⟩

def points : Coeff.fixedPoints C.act ≃+ Coeff.fixedPoints A.act where
  toFun x := ⟨e.coeff x.val,fun g => by
    obtain ⟨s,rfl⟩ := e.grp.surjective g
    rw [← e.equivariant,x.property s]⟩
  invFun x := ⟨e.coeff.symm x.val,fun g => by
    apply e.coeff.injective
    rw [e.equivariant,e.coeff.apply_symm_apply,x.property (e.grp g)]⟩
  left_inv x := Subtype.ext (e.coeff.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.coeff.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (e.coeff.map_add x.val y.val)

/-- Changing the embedding of a completion conjugates its restriction.
On a crossed homomorphism the resulting correction is a coboundary. -/
theorem test_conj {z : S.G → C.M} (hz : Crossed C z)
    {v : S.V} {w : T.V} (s : S.G) (gmap : T.Gv w ≃ S.Gv v)
    (j : C.L v ≃+ A.L w)
    (res : ∀ g, S.res v (gmap g) = s * e.grp.symm (T.res w g) * s⁻¹)
    (embed : ∀ x, j (C.embed v (C.act s x)) = A.embed w (e.coeff x))
    (eqv : ∀ g x, j (C.localAct v (gmap g) x) = A.localAct w g (j x))
    (nat : ∀ g x, C.embed v (C.act (S.res v g) x) = C.localAct v g (C.embed v x)) :
    LocalTest C v z ↔ LocalTest A w (e.push z) := by
  let k := j (C.embed v (z s))
  have adj (g : T.Gv w) :
      j (C.embed v (z (S.res v (gmap g)))) =
        A.embed w (e.push z (T.res w g)) + k - A.localAct w g k := by
    have hg : S.res v (gmap g) * s = s * e.grp.symm (T.res w g) := by rw [res]; group
    have hc := hz (S.res v (gmap g)) s
    rw [hg,hz s] at hc
    have he := congrArg (fun x => j (C.embed v x)) hc
    simp only [map_add,embed,nat,eqv,push,k] at he ⊢
    exact eq_sub_of_add_eq (he.symm.trans (add_comm _ _))
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨j a+k,fun g => ?_⟩
    have h := adj g
    rw [ha,map_sub,eqv] at h
    rw [map_add]
    rw [eq_sub_iff_add_eq] at h
    apply eq_sub_of_add_eq
    calc
      _ = (A.embed w (e.push z (T.res w g)) + k) + j a := by abel
      _ = _ := by rw [← h]; abel
  · rintro ⟨b,hb⟩
    refine ⟨j.symm (b-k),fun g => ?_⟩
    obtain ⟨t,rfl⟩ := gmap.surjective g
    apply j.injective
    rw [adj,hb,map_sub,eqv,j.apply_symm_apply,map_sub]
    abel

end GlobalIso
end
end Seven.Tower.Compare
