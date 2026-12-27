import Tower.CompareCompletions

namespace Seven.Tower.Compare
open Seven.Tower.Norm Seven.Characters RationalSites Jacobian Primes.Data
noncomputable section
attribute [local instance] Primes.Data.normNumberField

abbrev signed (d : ℚ) (g : Absolute) : Pic L →+ Pic L :=
  Coeff.signedAct (fun t : Absolute => send t.toRingEquiv.toRingHom) (character d) g

abbrev localSigned {F : Type} [Field F] (d : ℚ)
    (r : Gal(AlgebraicClosure F/F) → Absolute) (g : Gal(AlgebraicClosure F/F)) :=
  Coeff.signedAct (fun t : Gal(AlgebraicClosure F/F) => send t.toRingEquiv.toRingHom)
    (fun t => character d (r t)) g

theorem signed_one (d : ℚ) (x : Pic L) : signed d 1 x = x := by
  have h : character d 1 = false := by simp [character]
  simp only [signed,Coeff.signedAct,h,Bool.false_eq_true,ite_false]
  exact Jacobian.action_one x

theorem signed_mul (d : ℚ) (g h : Absolute) (x : Pic L) :
    signed d (g*h) x = signed d g (signed d h x) := by
  unfold signed Coeff.signedAct
  rw [character_mul]
  have e := Jacobian.action g h x
  change send (g*h).toRingEquiv.toRingHom x =
    send g.toRingEquiv.toRingHom (send h.toRingEquiv.toRingHom x) at e
  cases character d g <;> cases character d h <;>
    simp only [Bool.xor, Bool.false_eq_true, ite_false, ite_true, AddMonoidHom.neg_apply,
      map_neg, neg_neg] <;> first | exact e | exact congrArg Neg.neg e

def sendEquiv {F F' : Type} [Field F] [Field F'] (f : F ≃+* F') : Pic F ≃+ Pic F' where
  toFun := send f.toRingHom
  invFun := send f.symm.toRingHom
  map_add' := (send f.toRingHom).map_add
  left_inv x := by
    rw [comp, show f.symm.toRingHom.comp f.toRingHom = RingHom.id F from
      RingHom.ext f.symm_apply_apply]
    exact Jacobian.id x
  right_inv x := by
    rw [comp, show f.toRingHom.comp f.symm.toRingHom = RingHom.id F' from
      RingHom.ext f.apply_symm_apply]
    exact Jacobian.id x

structure Presentation (G : Type) [Group G] [TopologicalSpace G] where
  abs : G →* Absolute
  embedding : Topology.IsEmbedding abs
  V : Type
  F : V → Type
  [field : ∀ v, Field (F v)]
  incl : ∀ v, L →+* AlgebraicClosure (F v)
  res : ∀ v, Gal(AlgebraicClosure (F v)/F v) →* G
  commutes : ∀ v g x, incl v (abs (res v g) x) = g (incl v x)

attribute [instance] Presentation.field

namespace Presentation
variable {G : Type} [Group G] [TopologicalSpace G] (P : Presentation G)

abbrev sites : Sites where
  G := G
  group := inferInstance
  top := inferInstance
  V := P.V
  Gv v := Gal(AlgebraicClosure (P.F v)/P.F v)
  res v := P.res v

abbrev coeff (d : ℚ) : Coeff P.sites where
  M := Pic L
  ab := inferInstance
  act g := signed d (P.abs g)
  L v := Pic (AlgebraicClosure (P.F v))
  abv _ := inferInstance
  embed v := send (P.incl v)
  localAct v g := localSigned d (fun t => P.abs (P.res v t)) g

theorem local_mul (d : ℚ) (v : P.V) (g h : P.sites.Gv v) (x : (P.coeff d).L v) :
    (P.coeff d).localAct v (g*h) x =
      (P.coeff d).localAct v g ((P.coeff d).localAct v h x) := by
  change localSigned d _ (g*h) x = localSigned d _ g (localSigned d _ h x)
  unfold localSigned Coeff.signedAct
  simp only [map_mul,character_mul]
  have e : send (g*h).toRingEquiv.toRingHom x =
      send g.toRingEquiv.toRingHom (send h.toRingEquiv.toRingHom x) :=
    (comp h.toRingEquiv.toRingHom g.toRingEquiv.toRingHom x).symm
  cases character d (P.abs (P.res v g)) <;> cases character d (P.abs (P.res v h)) <;>
    simp only [Bool.xor, Bool.false_eq_true, ite_false, ite_true, AddMonoidHom.neg_apply,
      map_neg, neg_neg] <;> first | exact e | exact congrArg Neg.neg e

theorem equiv_local (d : ℚ) (v : P.V) (g : P.sites.Gv v) (x : Pic L) :
    (P.coeff d).embed v ((P.coeff d).act (P.sites.res v g) x) =
      (P.coeff d).localAct v g ((P.coeff d).embed v x) := by
  let a := P.abs (P.res v g)
  have e : (P.incl v).comp a.toRingEquiv.toRingHom =
      g.toRingEquiv.toRingHom.comp (P.incl v) := RingHom.ext (P.commutes v g)
  have h : send (P.incl v) (send a.toRingEquiv.toRingHom x) =
      send g.toRingEquiv.toRingHom (send (P.incl v) x) := by rw [comp,comp,e]
  change send (P.incl v) (signed d a x) =
    localSigned d (fun t => P.abs (P.res v t)) g (send (P.incl v) x)
  unfold signed localSigned Coeff.signedAct
  dsimp only
  change _ = (if character d a then -send g.toRingEquiv.toRingHom
    else send g.toRingEquiv.toRingHom) (send (P.incl v) x)
  cases character d a <;> simp only [Bool.false_eq_true,ite_false,ite_true,AddMonoidHom.neg_apply,map_neg]
  · exact h
  · exact congrArg Neg.neg h

def quotient (d : ℚ) {n : ℕ} (π : G → Cube n)
    (mul : ∀ g h, π (g*h) = π g + π h) (lc : IsLocallyConstant π)
    (onto : Function.Surjective π) : Quotient (P.coeff d) n where
  π := π
  mul := mul
  lc := lc
  onto := onto
  act_one x := by change signed d (P.abs 1) x = x; rw [map_one,signed_one]
  act_mul g h x := by change signed d (P.abs (g*h)) x = _; rw [map_mul,signed_mul]
  local_mul := P.local_mul d
  res_mul v g h := (P.res v).map_mul g h
  equiv_local := P.equiv_local d

end Presentation

def rationalPresentation : Presentation Absolute where
  abs := MonoidHom.id _
  embedding := Topology.IsEmbedding.id
  V := Place
  F := completion
  incl v := (Jacobian.incl v).toRingHom
  res v := (localMap v).toMonoidHom
  commutes := Jacobian.commutes

def actualPresentation (D : Primes.Data) (n : ℕ) : Presentation (D.Gamma n) where
  abs := (D.K n).fixingSubgroup.subtype
  embedding := Topology.IsEmbedding.subtypeVal
  V := D.AllPlaces n
  F := placeField D n
  incl v := (placeIncl D n v).toRingHom
  res v :=
    { toFun := placeRestrict D n v
      map_mul' := placeRestrict_mul D n v
      map_one' := by
        have h := placeRestrict_mul D n v 1 1
        rw [one_mul] at h
        exact (mul_left_cancel ((mul_one _).trans h)).symm }
  commutes := place_commutes D n

theorem rational_coeff (d : ℚ) : rationalPresentation.coeff d = twisted geometric d := rfl

theorem actual_coeff (D : Primes.Data) (n : ℕ) (d : ℚ) :
    (actualPresentation D n).coeff d = actual D n d := rfl

namespace FieldMatch
variable {E : IntermediateField ℚ L} {F F' : Type} [Field F] [Field F']
  {i : L →+* AlgebraicClosure F} {j : L →+* AlgebraicClosure F'}
  {r : Gal(AlgebraicClosure F/F) → Absolute} {a : Absolute}
  (m : FieldMatch E i j r a)

private def signEquiv (A : Type) [AddCommGroup A] (b : Bool) : A ≃+ A :=
  if b then AddEquiv.neg A else AddEquiv.refl _

def picEquiv (d : ℚ) : Pic (AlgebraicClosure F) ≃+ Pic (AlgebraicClosure F') :=
  ((sendEquiv m.iso).trans (signEquiv _ (character d (a⁻¹*m.adjust.val)))).symm

theorem pic_embed (d : ℚ) (x : Pic L) :
    m.picEquiv d (send i (signed d a⁻¹ (signed d m.adjust.val x))) = send j x := by
  apply (m.picEquiv d).symm.injective
  rw [AddEquiv.symm_apply_apply,← signed_mul]
  let b := a⁻¹*m.adjust.val
  have e : m.iso.toRingHom.comp j = i.comp b.toRingEquiv.toRingHom :=
    RingHom.ext m.global_eq
  have h : send m.iso.toRingHom (send j x) = send i (send b.toRingEquiv.toRingHom x) := by
    rw [comp,comp,e]
  change send i (signed d b x) =
    signEquiv _ (character d b) (send m.iso.toRingHom (send j x))
  rw [h]
  unfold signed Coeff.signedAct signEquiv
  cases character d b <;> simp

theorem pic_act (d : ℚ) (r' : Gal(AlgebraicClosure F'/F') → Absolute)
    (c : ∀ g x, i (r g x) = g (i x)) (c' : ∀ g x, j (r' g x) = g (j x))
    (g : Gal(AlgebraicClosure F'/F')) (y : Pic (AlgebraicClosure F)) :
    m.picEquiv d (localSigned d r (m.aut g).val y) =
      localSigned d r' g (m.picEquiv d y) := by
  let t := (m.aut g).val
  let b := a⁻¹*m.adjust.val
  have hg : b * r' g = r t * b := by
    have h := m.restriction r' c c' g
    change a * r t * a⁻¹ = m.adjust.val * r' g * m.adjust.val⁻¹ at h
    dsimp only [b]
    calc
      _ = a⁻¹ * (m.adjust.val * r' g * m.adjust.val⁻¹) * m.adjust.val := by group
      _ = _ := by rw [← h]; group
  have hχ : character d (r t) = character d (r' g) := by
    have h : (character d b ^^ character d (r' g)) =
        (character d (r t) ^^ character d b) :=
      (character_mul d b (r' g)).symm.trans ((congrArg (character d) hg).trans
        (character_mul d (r t) b))
    have cancel : ∀ b t u : Bool, (b ^^ u) = (t ^^ b) → t = u := by decide
    exact cancel _ _ _ h
  let y' := m.picEquiv d y
  have e : m.iso.toRingHom.comp g.toRingEquiv.toRingHom =
      t.toRingEquiv.toRingHom.comp m.iso.toRingHom := RingHom.ext (m.aut_eq g)
  have h : send m.iso.toRingHom (send g.toRingEquiv.toRingHom y') =
      send t.toRingEquiv.toRingHom (send m.iso.toRingHom y') := by rw [comp,comp,e]
  have hy : (m.picEquiv d).symm y' = y := (m.picEquiv d).symm_apply_apply y
  apply (m.picEquiv d).symm.injective
  rw [AddEquiv.symm_apply_apply,← hy,AddEquiv.apply_symm_apply]
  change localSigned d r t (signEquiv _ (character d b) (send m.iso.toRingHom y')) =
    signEquiv _ (character d b) (send m.iso.toRingHom (localSigned d r' g y'))
  unfold localSigned Coeff.signedAct signEquiv
  dsimp only
  by_cases hb : character d b = true <;> by_cases hg' : character d (r' g) = true <;>
    simp only [hχ,hb,hg',ite_false,ite_true,AddEquiv.neg_apply,AddEquiv.refl_apply,
      AddMonoidHom.neg_apply,map_neg,neg_neg] <;> first | exact h.symm | exact congrArg Neg.neg h.symm

end FieldMatch
end
end Seven.Tower.Compare
