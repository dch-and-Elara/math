import Network.AlignRing

namespace Network.Align
open Submodule
variable {R : Type} [Ring R]

private theorem right_mul {U : Submodule Rᵐᵒᵖ R} {x : R} (hx : x ∈ U) (b : R) : x*b ∈ U :=
  U.smul_mem (MulOpposite.op b) hx

/-- A finite right ideal has a left identity. Adjoin a generator x by
    applying regularity just to x-e*x. -/
theorem local_unit (reg : ∀ x : R, ∃ y, x*y*x=x) (U : Submodule Rᵐᵒᵖ R) (hu : U.FG) :
    ∃ e ∈ U, ∀ x ∈ U, e*x = x := by
  refine fg_sup_span_induction (motive := fun W _ => ∃ e ∈ W, ∀ x ∈ W, e*x=x)
    ⟨0,zero_mem _,fun x hx => by rw [(show x = 0 from hx),mul_zero]⟩ ?_ U hu
  rintro W x _ ⟨e,he,h⟩
  let q := x-e*x
  obtain ⟨y,hy⟩ := reg q
  let a := q*y
  let V := W ⊔ span Rᵐᵒᵖ {x}
  have hx : x ∈ V := mem_sup_right (mem_span_singleton_self _)
  have he' : e ∈ V := mem_sup_left he
  have ha : a ∈ V := right_mul (V.sub_mem hx (right_mul he' _)) y
  have hr : (e + (a-a*e))*x=x := by
    rw [add_mul,sub_mul,mul_assoc a,← mul_sub]
    change e*x+q*y*q=x
    rw [hy]
    exact add_sub_cancel _ _
  refine ⟨e+(a-a*e),V.add_mem he' (V.sub_mem ha (right_mul ha _)),?_⟩
  intro z hz
  obtain ⟨u,hu',v,hv,rfl⟩ := mem_sup.mp hz
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hv
  change (e + (a-a*e))*(u+x*r.unop)=u+x*r.unop
  rw [mul_add,← mul_assoc _ x,hr,add_mul,sub_mul,mul_assoc a e u,h u hu',
    sub_self,add_zero]

theorem regular_splits (reg : ∀ x : R, ∃ y, x*y*x=x) : Splits Rᵐᵒᵖ R := by
  constructor
  · intro U h
    obtain ⟨e,he,hx⟩ := local_unit reg U h
    refine ⟨(left e).ker,Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩
    · intro x h1 h2
      exact (hx x h2).symm.trans (show e*x=0 from h1)
    · apply top_unique
      intro x _
      apply mem_sup.mpr
      refine ⟨x-e*x,?_,e*x,right_mul he x,sub_add_cancel ..⟩
      change e*(x-e*x)=0
      rw [mul_sub,hx _ (right_mul he x),sub_self]
  · intro W Q h f hf
    obtain ⟨e,he,hx⟩ := local_unit reg Q h
    obtain ⟨w,hw⟩ := hf ⟨e,he⟩
    let g : Q →ₗ[Rᵐᵒᵖ] W := ((left w.val).comp Q.subtype).codRestrict W
      (fun x => right_mul w.property x.val)
    refine ⟨g,fun x => ?_⟩
    have heq : g x = MulOpposite.op x.val • w := rfl
    rw [heq,map_smul,hw]
    exact Subtype.ext (hx x.val x.property)

#print axioms regular_splits
end Network.Align