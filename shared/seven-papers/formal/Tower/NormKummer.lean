import Tower.NormMasks

namespace Seven.Tower.Norm
noncomputable section
variable {A B U : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
    {Q : Points A B U}

/-- Geometric points, with a quadratic character. Over the split algebra
one can use the two geometric copies, with the factor interchange. -/
structure Geometric (Q : Points A B U) where
  V : Type
  grp : AddCommGroup V
  Γ : Type
  negative : Γ → Bool
  other : ∃ g, negative g = true
  act : Γ → V →+ V
  ι : U →+ V
  inj : Function.Injective ι
  halves : ∀ x : V, ∃ p, p+p = x
  action : ∀ g u, act g (ι u) = if negative g then ι (Q.σ u) else ι u
  descent : ∀ v, (∀ g, negative g = false → act g v = v) → v ∈ ι.range

attribute [instance] Geometric.grp

namespace Geometric
variable (E : Geometric Q)

def fixedOver : AddSubgroup E.V where
  carrier := {x | ∀ g, E.negative g = false → E.act g x = x}
  zero_mem' := fun g _ => map_zero (E.act g)
  add_mem' := fun hx hy g hg => by rw [map_add,hx g hg,hy g hg]
  neg_mem' := fun hx g hg => by rw [map_neg,hx g hg]

/-- Projection from induced invariants to the points fixed by the kernel
of the quadratic character. -/
def upperEquiv : U ≃+ E.fixedOver :=
  AddEquiv.ofBijective (E.ι.codRestrict E.fixedOver fun u g hg => by
    simp only [E.action,hg,Bool.false_eq_true,↓reduceIte]) ⟨fun _ _ h => E.inj (congrArg Subtype.val h),by
      rintro ⟨v,hv⟩
      obtain ⟨u,hu⟩ := E.descent v hv
      exact ⟨u,Subtype.ext hu⟩⟩

/-- Equality of the two connecting cocycles after choosing halves.
Changing a half by a geometric two-torsion point absorbs a coboundary. -/
def coincide (x : A) (y : B) : Prop :=
  ∃ p q : E.V, p+p = E.ι (Q.i x) ∧ q+q = E.ι (Q.j y) ∧
    ∀ g, E.act g p - p = (if E.negative g then -(E.act g q) else E.act g q) - q

def ordinary (p : E.V) (g : E.Γ) : E.V := E.act g p - p

def signed (q : E.V) (g : E.Γ) : E.V :=
  (if E.negative g then -(E.act g q) else E.act g q) - q

/-- Equality of cohomology classes for any chosen pair of halves.
The ordinary and twisted actions agree on geometric two-torsion. -/
theorem coincide_of_halves (x : A) (y : B) (p q : E.V)
    (hp : p+p = E.ι (Q.i x)) (hq : q+q = E.ι (Q.j y)) :
    E.coincide x y ↔ ∃ t : E.V, t+t = 0 ∧
      ∀ g, E.ordinary p g = E.signed q g + E.ordinary t g := by
  have add (q t : E.V) (ht : t+t = 0) (g : E.Γ) :
      E.signed (q+t) g = E.signed q g + E.ordinary t g := by
    have hh : -(E.act g t) = E.act g t := by
      apply neg_eq_of_add_eq_zero_left
      rw [← map_add,ht,map_zero]
    unfold signed ordinary
    cases E.negative g <;> simp only [Bool.false_eq_true,↓reduceIte,map_add,neg_add_rev]
    · abel
    · rw [hh]; abel
  have adm (p t : E.V) (g : E.Γ) :
      E.ordinary (p+t) g = E.ordinary p g + E.ordinary t g := by
    simp only [ordinary,map_add]
    abel
  constructor
  · rintro ⟨p',q',hp',hq',e⟩
    let a := p'-p
    let b := q'-q
    have ha : a+a = 0 := by dsimp [a]; rw [sub_add_sub_comm,hp',hp,sub_self]
    have hb : b+b = 0 := by dsimp [b]; rw [sub_add_sub_comm,hq',hq,sub_self]
    refine ⟨b-a,by rw [sub_add_sub_comm,hb,ha,sub_self],?_⟩
    intro g
    have he : E.ordinary (p+a) g = E.signed (q+b) g := by
      rw [show p+a = p' by dsimp [a]; abel,show q+b = q' by dsimp [b]; abel]
      exact e g
    rw [adm,add q b hb] at he
    calc
      E.ordinary p g = (E.ordinary p g + E.ordinary a g) - E.ordinary a g := by abel
      _ = E.signed q g + E.ordinary (b-a) g := by
        rw [he]
        simp only [ordinary,map_sub]
        abel
  · rintro ⟨t,ht,e⟩
    refine ⟨p,q+t,hp,?_,fun g => ?_⟩
    · rw [add_add_add_comm,hq,ht,add_zero]
    · exact (e g).trans (add q t ht g).symm

theorem coincide_iff (x : A) (y : B) :
    E.coincide x y ↔ ∃ u, Q.n u = x ∧ Q.m u = y := by
  constructor
  · rintro ⟨p,q,hp,hq,h⟩
    have he : ∀ g, E.negative g = false → E.act g (p+q) = p+q := by
      intro g hg
      have h1 := h g
      have h2 := congrArg (E.act g) hp
      rw [hg,ite_eq_right (by decide)] at h1
      rw [map_add,E.action,hg,ite_eq_right (by decide),← hp] at h2
      rw [map_add]
      calc
        _ = (E.act g p + E.act g p) - (E.act g p - E.act g q) := by abel
        _ = _ := by
          have ht : E.act g p - E.act g q = p - q := by
            calc
              _ = (E.act g p - p) + (p - E.act g q) := by abel
              _ = _ := by rw [h1]; abel
          rw [h2,ht]; abel
    obtain ⟨u,hu⟩ := E.descent _ he
    obtain ⟨g,hg⟩ := E.other
    have h1 := h g
    rw [hg,ite_eq_left rfl] at h1
    have hs : E.ι (Q.σ u) = p - q := by
      rw [← show E.act g (E.ι u) = E.ι (Q.σ u) by rw [E.action,hg,ite_eq_left rfl],hu,map_add]
      calc
        _ = E.act g p - p + (p + E.act g q) := by abel
        _ = _ := by rw [h1]; abel
    refine ⟨u,?_,?_⟩
    · apply Q.inj; apply E.inj
      rw [Q.tr,map_add,hu,hs,← hp]; abel
    · apply Q.inj'; apply E.inj
      rw [Q.skew,map_sub,hu,hs,← hq]; abel
  · rintro ⟨u,rfl,rfl⟩
    obtain ⟨p,hp⟩ := E.halves (E.ι (Q.i (Q.n u)))
    refine ⟨p,E.ι u - p,hp,?_,?_⟩
    · rw [Q.skew,map_sub,sub_add_sub_comm,hp,Q.tr,map_add]
      abel
    intro g
    rw [map_sub,E.action]
    cases hg : E.negative g
    · simp only [Bool.false_eq_true,↓reduceIte]
      have h2 := congrArg (E.act g) hp
      rw [map_add,E.action,hg,ite_eq_right (by decide),← hp] at h2
      calc
        _ = (E.act g p + E.act g p) - (p + E.act g p) := by abel
        _ = _ := by rw [h2]; abel
    · simp only [↓reduceIte]
      rw [Q.tr,map_add] at hp
      calc
        _ = E.act g p + p - (p+p) := by abel
        _ = _ := by rw [hp]; abel

theorem interprets {C : Type} [AddCommGroup C] (k : A →+ C) (l : B →+ C)
    (mask : C → ℕ) (hf : Function.Injective mask) (r : Row)
    (kummer : ∀ x y, k x = l y ↔ E.coincide x y)
    (hk : Set.image mask k.range = {t | t ∈ Seven.Descent.spanOf r.left})
    (hl : Set.image mask l.range = {t | t ∈ Seven.Descent.spanOf r.right}) :
    Interprets Q r := by
  refine ⟨C,_,k,l,mask,hf,?_,hk,hl⟩
  intro x
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨Q.m u,((kummer _ _).mpr ((E.coincide_iff _ _).mpr ⟨u,rfl,rfl⟩)).symm⟩
  · rintro ⟨y,h⟩
    obtain ⟨u,e,_⟩ := (E.coincide_iff _ _).mp ((kummer _ _).mp h.symm)
    exact ⟨u,e⟩
end Geometric
end
#print axioms Geometric.coincide_iff
#print axioms Geometric.coincide_of_halves
#print axioms Geometric.upperEquiv
#print axioms Geometric.interprets
end Seven.Tower.Norm
