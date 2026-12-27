import Tower.NormQuadratic
import Tower.NormFuture

namespace Seven.Tower.Norm.Coeff
noncomputable section

variable {G M : Type} [AddCommGroup M] (σ : G → M →+ M) (χ : G → Bool)

def fixedPoints : AddSubgroup M where
  carrier := {x | ∀ g, σ g x = x}
  zero_mem' := fun g => map_zero _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  neg_mem' := fun hx g => by rw [map_neg,hx g]

def signedAct (g : G) : M →+ M := if χ g then -(σ g) else σ g

def permAct (g : G) : M × M →+ M × M := pairAct (σ g) (χ g)

theorem pair_iff (x : M × M) :
    x ∈ fixedPoints (permAct σ χ) ↔
    ∀ g, if χ g then σ g x.2 = x.1 ∧ σ g x.1 = x.2
    else σ g x.1 = x.1 ∧ σ g x.2 = x.2 := by
  change (∀ g, permAct σ χ g x = x) ↔ _
  apply forall_congr'
  intro g
  cases e : χ g <;> simp only [permAct,pairAct,e,Bool.false_eq_true,↓reduceIte,Prod.ext_iff] <;> rfl

theorem signed_iff (x : M) : x ∈ fixedPoints (signedAct σ χ) ↔
    ∀ g, σ g x = if χ g then -x else x := by
  change (∀ g, signedAct σ χ g x = x) ↔ _
  apply forall_congr'
  intro g
  cases e : χ g
  · simp [signedAct,e]
  simp only [signedAct,e,↓reduceIte]
  exact neg_eq_iff_eq_neg

/-- Fixed geometric points for the original, twisted and induced modules. -/
def points : Points (fixedPoints σ) (fixedPoints (signedAct σ χ))
    (fixedPoints (permAct σ χ)) where
  i := {
    toFun x := ⟨(x.val,x.val),(pair_iff _ _ _).mpr fun g => by
      have h := x.property g
      cases e : χ g <;> simp [h]⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  j := {
    toFun x := ⟨(x.val,-x.val),(pair_iff _ _ _).mpr fun g => by
      have h := (signed_iff _ _ _).mp x.property g
      cases e : χ g <;> simp [e] at h ⊢ <;> simp [h]⟩
    map_zero' := Subtype.ext (Prod.ext rfl neg_zero)
    map_add' x y := Subtype.ext (Prod.ext rfl (neg_add _ _)) }
  n := {
    toFun u := ⟨u.val.1+u.val.2,fun g => by
      have h := (pair_iff _ _ _).mp u.property g
      cases e : χ g <;> simp [e] at h <;> rw [map_add,h.1,h.2]; abel⟩
    map_zero' := Subtype.ext (zero_add _)
    map_add' x y := Subtype.ext (add_add_add_comm _ _ _ _) }
  m := {
    toFun u := ⟨u.val.1-u.val.2,(signed_iff _ _ _).mpr fun g => by
      have h := (pair_iff _ _ _).mp u.property g
      cases e : χ g <;> simp [e] at h ⊢ <;> rw [h.1,h.2]⟩
    map_zero' := Subtype.ext (sub_zero _)
    map_add' x y := Subtype.ext (add_sub_add_comm _ _ _ _) }
  σ := {
    toFun u := ⟨(u.val.2,u.val.1),(pair_iff _ _ _).mpr fun g => by
      have h := (pair_iff _ _ _).mp u.property g
      cases e : χ g <;> simp [e] at h ⊢ <;> exact h.symm⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  tr u := Subtype.ext (Prod.ext rfl (add_comm _ _))
  skew u := Subtype.ext (Prod.ext rfl (neg_sub _ _))
  ni _ := rfl
  mj _ := Subtype.ext (sub_neg_eq_add _ _)
  nj _ := Subtype.ext (add_neg_cancel _)
  mi _ := Subtype.ext (sub_self _)
  inj _ _ h := Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  inj' _ _ h := Subtype.ext (congrArg Prod.fst (congrArg Subtype.val h))
  fixed u h := by
    have e : u.val.2 = u.val.1 := congrArg Prod.fst (congrArg Subtype.val h)
    refine ⟨⟨u.val.1,fun g => ?_⟩,Subtype.ext (Prod.ext rfl e.symm)⟩
    have ht := (pair_iff _ _ _).mp u.property g
    rw [e] at ht
    cases hg : χ g <;> simpa [hg] using ht
  anti u h := by
    have e : u.val.2 = -u.val.1 := congrArg Prod.fst (congrArg Subtype.val h)
    refine ⟨⟨u.val.1,(signed_iff _ _ _).mpr (fun g => ?_)⟩,Subtype.ext (Prod.ext rfl e.symm)⟩
    have ht := (pair_iff _ _ _).mp u.property g
    rw [e] at ht
    cases hg : χ g <;> simp [hg] at ht ⊢
    · exact ht
    exact ht.2

def pointModel : Local := ⟨_,_,_,_,_,_,points σ χ⟩

def splitEquiv (h : ∀ g, χ g = false) :
    fixedPoints (permAct σ χ) ≃+ fixedPoints σ × fixedPoints σ where
  toFun x := ⟨⟨x.val.1,fun g => by
    have e := (pair_iff σ χ x.val).mp x.property g
    simp only [h g,Bool.false_eq_true,↓reduceIte] at e
    exact e.1⟩,
    ⟨x.val.2,fun g => by
      have e := (pair_iff σ χ x.val).mp x.property g
      simp only [h g,Bool.false_eq_true,↓reduceIte] at e
      exact e.2⟩⟩
  invFun x := ⟨(x.1.val,x.2.val),(pair_iff σ χ _).mpr fun g => by
    simp only [h g,Bool.false_eq_true,↓reduceIte]
    exact ⟨x.1.property g,x.2.property g⟩⟩
  map_add' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem split_outside (h : ∀ g, χ g = false) : (pointModel σ χ).Outside :=
  .inl ⟨splitEquiv σ χ h,fun _ => rfl⟩

theorem split_index (h : ∀ g, χ g = false) : (pointModel σ χ).idx = 1 := by
  apply AddSubgroup.index_eq_one.mpr
  apply AddMonoidHom.range_eq_top.mpr
  intro x
  change ↥(fixedPoints σ) at x
  have hx : (x.val,0) ∈ fixedPoints (permAct σ χ) :=
    (pair_iff _ _ _).mpr (fun g => by simp [h g,x.property g])
  exact ⟨⟨_,hx⟩,Subtype.ext (add_zero x.val)⟩

/-- At a nonsplit place projection to the first component identifies
the induced invariants with points fixed by the character kernel. -/
def geometry [Group G] (law : ∀ g h x, σ (g*h) x = σ g (σ h x))
    (one : ∀ x, σ 1 x = x) (mul : ∀ g h, χ (g*h) = (χ g ^^ χ h))
    (s : G) (hs : χ s = true) (half : ∀ x : M, ∃ p, p+p = x) :
    Geometric (points σ χ) where
  V := M
  grp := inferInstance
  Γ := G
  negative := χ
  other := ⟨s,hs⟩
  act := σ
  ι := (AddMonoidHom.fst _ _).comp (fixedPoints (permAct σ χ)).subtype
  inj := by
    intro x y e
    change x.val.1 = y.val.1 at e
    have snd (t : fixedPoints (permAct σ χ)) : σ s t.val.1 = t.val.2 := by
      have ht := (pair_iff _ _ _).mp t.property s
      rw [hs,ite_eq_left rfl] at ht
      exact ht.2
    exact Subtype.ext (Prod.ext e (by rw [← snd,← snd,e]))
  halves := half
  action := by
    intro g u
    have ht := (pair_iff _ _ _).mp u.property g
    change σ g u.val.1 = if χ g then u.val.2 else u.val.1
    cases e : χ g <;> simp [e] at ht ⊢
    · exact ht.1
    exact ht.2
  descent := by
    intro v hv
    have inj : Function.Injective (σ s) := by
      intro a b e
      have he := congrArg (σ s⁻¹) e
      simpa only [← law,inv_mul_cancel,one] using he
    have sq : σ s (σ s v) = v := by rw [← law]; exact hv _ (by rw [mul,hs]; rfl)
    refine ⟨⟨(v,σ s v),(pair_iff _ _ _).mpr ?_⟩,rfl⟩
    intro g
    cases e : χ g
    · refine ⟨hv _ e,inj ?_⟩
      change σ s (σ g (σ s v)) = σ s (σ s v)
      rw [sq,← law,← law]
      exact hv _ (by simp [mul,hs,e])
    · refine ⟨?_,inj ?_⟩
      · rw [← law]; exact hv _ (by simp [mul,hs,e])
      change σ s (σ g v) = σ s (σ s v)
      rw [sq,← law]; exact hv _ (by simp [mul,hs,e])

variable {S : Sites} (C : Coeff S)

def global (χ : S.G → Bool) : Local := pointModel C.act χ
def completion (χ : S.G → Bool) (v : S.V) : Local :=
  pointModel (C.localAct v) (χ ∘ S.res v)

end
#print axioms split_index
#print axioms geometry
#print axioms points
#print axioms completion
end Seven.Tower.Norm.Coeff
