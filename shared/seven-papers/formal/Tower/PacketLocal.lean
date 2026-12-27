import Tower.EtaleDiagram
import Tower.UniformGlobal

namespace Seven.Tower.Ambient
open Seven.Descent Seven.Descent.Global Seven.Tower.RationalSites Seven.Tower.Uniform
noncomputable section
variable {C : Norm.Coeff rational} {h : Compatible C} {a : Side} {d : ℤ}
  {p : ℕ} {M : Type} [CommGroup M]

structure Fresh (E : Etale h a d) (p : ℕ) (M : Type) [CommGroup M] where
  prime : p.Prime
  e : LocalH C (place ⟨p,.inr prime⟩) ≃+ Additive M
  restrict : Class a →* M
  natural : ∀ x, e (localH (place ⟨p,.inr prime⟩) h x) =
    Additive.ofMul (restrict (E.e x).toMul)

variable {E : Etale h a d}
namespace Fresh
variable (F : Fresh E p M)

def image : Subgroup M where
  carrier := {x | ∃ t, F.e (connectLocal _ _ t) = Additive.ofMul x}
  one_mem' := ⟨0,by rw [map_zero,map_zero];rfl⟩
  mul_mem' := by
    rintro _ _ ⟨t,ht⟩ ⟨u,hu⟩
    exact ⟨t+u,by rw [map_add,map_add,ht,hu];rfl⟩
  inv_mem' := by
    rintro _ ⟨t,ht⟩
    exact ⟨-t,by rw [map_neg,map_neg,ht];rfl⟩

theorem image_iff (x : H C) :
    loc h ⟨p,.inr F.prime⟩ (forgetTwo C x) = 0 ↔ F.restrict (E.e x).toMul ∈ F.image := by
  rw [← local_square,← AddMonoidHom.mem_ker,← local_middle]
  change (∃ t, connectLocal _ _ t = localH _ h x) ↔
    ∃ t, F.e (connectLocal _ _ t) = Additive.ofMul (F.restrict (E.e x).toMul)
  rw [← F.natural]
  exact exists_congr fun _ => F.e.injective.eq_iff.symm

lemma branch : F.restrict (cl (-(d : K a)*theta a)) ∈ F.image := by
  obtain ⟨w,hw⟩ := E.branch
  have hm : forgetTwo C (connect C w) = 0 :=
    AddMonoidHom.mem_ker.mp (by rw [← middle];exact ⟨w,rfl⟩)
  have e := (F.image_iff (connect C w)).mp (by rw [hm,map_zero])
  rw [hw] at e
  exact e

theorem card :
    Nat.card F.image = (twice (LocalPts C (place ⟨p,.inr F.prime⟩))).range.index := by
  let f : F.image ≃ (connectLocal C (place ⟨p,.inr F.prime⟩)).range := {
    toFun x := ⟨F.e.symm (Additive.ofMul x.val),by
      obtain ⟨t,ht⟩ := x.property
      exact ⟨t,F.e.toEquiv.eq_symm_apply.mpr ht⟩⟩
    invFun y := ⟨(F.e y.val).toMul,by
      obtain ⟨t,ht⟩ := y.property
      exact ⟨t,congrArg F.e ht⟩⟩
    left_inv x := Subtype.ext (congrArg Additive.toMul (F.e.apply_symm_apply _))
    right_inv x := Subtype.ext (F.e.symm_apply_apply _) }
  rw [Nat.card_congr (f.trans (QuotientAddGroup.quotientKerEquivRange _).toEquiv.symm)]
  change (connectLocal _ _).ker.index = _
  rw [local_kernel]
end Fresh

def Etale.oldImage (E : Etale h a d) (p : ℕ) : Subgroup (Fibre a p) :=
  if hp : p = 0 ∨ p ∈ support then
    let v : RecordedPlace := ⟨⟨p,hp.imp_right rational_prime⟩,hp⟩
    (localChart v (E.ev v) (E.size v)).image
  else ⊥

def Etale.uniform (E : Etale h a d) {ps : List ℕ} (hs : Valid ps)
    {n : ℕ} {v : Index n → ℕ} {N : Index n → Type} [∀ i, CommGroup (N i)]
    (s : ∀ i, Fresh E (v i) (N i)) :
    UniformDescent (ps:=ps) a d v N (loc h) (forgetTwo C) where
  rootKernel := (E.e.toEquiv.trans Additive.toMul).trans (project a).symm
  oldImage := E.oldImage
  newLoc i := (s i).restrict
  newImage i := (s i).image
  compareOld q x hq := by
    have hp := hq.imp_right (hs.subset q.val)
    let t : RecordedPlace := ⟨q,hp⟩
    let A := localChart t (E.ev t) (E.size t)
    have eq := A.mem_iff (localH (place t.val) h x)
    change (E.ev t (localH _ h x)).toMul ∈ A.image ↔ forgetLocal _ _ _ = 0 at eq
    rw [E.natural,local_square] at eq
    rw [Etale.oldImage,dif_pos hp]
    exact eq.symm
  compareNew i _ x := (s i).image_iff x
  good p hp ht x := by
    obtain ⟨h₂,hh⟩ := monic_good a d hp ht
    exact E.good p hp h₂ (by rwa [monic_quintic_map]) x

end
#print axioms Fresh.card
#print axioms Etale.uniform
end Seven.Tower.Ambient
