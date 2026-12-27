import Tower.NormExact

namespace Seven.Tower.Norm.Resolution
noncomputable section
variable {Y T Y' T' : Type} [AddCommGroup Y] [AddCommGroup T]
    [AddCommGroup Y'] [AddCommGroup T'] {E : Resolution Y T} {D : Resolution Y' T'}
    {g : Y →+ Y'} {f : T →+ T'}

/-- Every geometric point has an admissible principal cocycle. -/
def Principal (E : Resolution Y T) : Prop := ∀ a : E.W, ∃ z : E.Z, (z,a) ∈ E.B

namespace Arrow
variable (A : E.Arrow D g f)

/-- Honest kernel-valued cocycles, already locally principal in the source. -/
def trivialization : A.z.ker →+ A.lifts where
  toFun x := ⟨(x.val,0),by
    change (A.z x.val,0) ∈ D.B
    rw [AddMonoidHom.mem_ker.mp x.property]
    exact D.B.zero_mem⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (zero_add _).symm)

def principalKer := A.relations.comap A.trivialization

theorem principalKer_iff (x : A.z.ker) :
    x ∈ A.principalKer ↔ ∃ a, (x.val,a) ∈ E.B ∧ A.w a = 0 := by
  constructor
  · rintro ⟨⟨z,a⟩,hz,he⟩
    have e : z = x.val := congrArg Prod.fst he
    exact ⟨a,e ▸ hz,congrArg Prod.snd he⟩
  · rintro ⟨a,h,ha⟩
    exact ⟨(x.val,a),h,Prod.ext rfl ha⟩

abbrev KernelSel := A.z.ker ⧸ A.principalKer

def kernelMap : A.KernelSel →+ A.Sel :=
  QuotientAddGroup.map _ _ A.trivialization le_rfl

theorem kernel_inj : Function.Injective A.kernelMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective A.principalKer x
  intro hz
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  change A.trivialization z ∈ A.relations
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

/-- A geometric preimage a of w changes the representative (z,w)
by the relation (da,φa). The new representative takes values in ker φ. -/
theorem kernel_surj (src : E.Principal) (dst : ∀ z : D.Z, (z,0) ∈ D.B → z = 0)
    (onto : Function.Surjective A.w) : Function.Surjective A.kernelMap := by
  intro x
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective A.relations x
  obtain ⟨a,ha⟩ := onto u.val.2
  obtain ⟨t,ht⟩ := src a
  have hm := A.cob _ _ ht
  rw [ha] at hm
  have hk : A.z (u.val.1 - t) = 0 := by
    rw [map_sub]
    apply dst
    have e : (A.z u.val.1,u.val.2) ∈ D.B := u.property
    simpa only [Prod.mk_sub_mk,sub_self] using D.B.sub_mem e hm
  let y : A.z.ker := ⟨u.val.1 - t,hk⟩
  refine ⟨QuotientAddGroup.mk' _ y,Eq.symm ?_⟩
  change A.proj u = A.proj (A.trivialization y)
  rw [← sub_eq_zero,← map_sub]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨(t,a),ht,Prod.ext (sub_sub_cancel u.val.1 t).symm
    (ha.trans (sub_zero u.val.2).symm)⟩

def kernelEquiv (src : E.Principal) (dst : ∀ z : D.Z, (z,0) ∈ D.B → z = 0)
    (onto : Function.Surjective A.w) : A.KernelSel ≃+ A.Sel :=
  AddEquiv.ofBijective _ ⟨A.kernel_inj,A.kernel_surj src dst onto⟩

end Arrow
end
#print axioms Arrow.kernelEquiv
end Seven.Tower.Norm.Resolution
