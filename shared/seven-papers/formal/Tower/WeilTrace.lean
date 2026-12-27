import Tower.WeilCube

namespace Seven.Tower.Norm.Coeff
open Seven.Characters Finset
noncomputable section
variable {n : ℕ} {M N : Type} [AddCommGroup M] [AddCommGroup N]

lemma shift_comm (k h : Cube n) (f : M →+ N) (x : Cube n → M) :
    translate (AddMonoidHom.id N) k (translate f h x) =
    translate f h (translate (AddMonoidHom.id M) k x) := by
  funext i
  change f (x (i+k+h)) = f (x (i+h+k))
  rw [add_right_comm]

lemma fourier_inverse_term (a : Cube n) (x : Cube n → M) :
    cubeDiagonal a M (fourier a M x) = ∑ k, entry a k • translate (AddMonoidHom.id M) k x := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply]
  change entry a i • (∑ j, entry a j • x j) = ∑ k, entry a k • x (i+k)
  rw [smul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft i) _ _ ?_
  intro k
  change _ = entry a i • entry a (i+k) • x (i+k)
  rw [smul_smul,← shifted,← add_assoc,cube_add_self,zero_add]

variable {S : Sites} (C : Coeff S) (χ : S.G → Cube n)

def shift (k : Cube n) : (C.weil χ).Hom (C.weil χ) where
  f := translate (AddMonoidHom.id C.M) k
  fv v := translate (AddMonoidHom.id (C.L v)) k
  eqv _ := shift_comm _ _ _
  eqv_v _ _ := shift_comm _ _ _
  nat _ := shift_comm _ _ _

theorem shift_unit : (C.shift χ 0).push = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro t
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (C.weil χ).principal t
  change (C.weil χ).cls ((C.shift χ 0).onCycles x) = (C.weil χ).cls x
  congr 1
  apply Subtype.ext
  funext g
  change translate (AddMonoidHom.id C.M) 0 (x.val g) = x.val g
  funext i
  change x.val g (i+0) = x.val g i
  rw [add_zero]

theorem cycles_identity (a : Cube n) (x : (C.weil χ).cycles) :
    (C.restriction χ a).onCycles ((C.corestriction χ a).onCycles x) =
      ∑ k, entry a k • (C.shift χ k).onCycles x := by
  apply Subtype.ext
  change _ = (C.weil χ).cycles.subtype (∑ k, entry a k • (C.shift χ k).onCycles x)
  rw [map_sum]
  simp only [map_zsmul]
  funext g
  simp only [Finset.sum_apply,Pi.smul_apply]
  exact fourier_inverse_term a (x.val g)

theorem mackey (a : Cube n) (t : (C.weil χ).Classes) :
    (C.restriction χ a).push ((C.corestriction χ a).push t) =
      signedTrace (fun k => (C.shift χ k).push) a t := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (C.weil χ).principal t
  change (C.weil χ).cls ((C.restriction χ a).onCycles ((C.corestriction χ a).onCycles x)) =
    signedTrace _ a _
  rw [cycles_identity,map_sum]
  simp only [map_zsmul]
  rfl

def components : Components (fun a => (C.line χ a).Classes) (C.weil χ).Classes where
  action k := (C.shift χ k).push
  unit := C.shift_unit χ
  cor a := (C.corestriction χ a).push
  res a := (C.restriction χ a).push
  mackey := C.mackey χ

end
#print axioms mackey
#print axioms components
end Seven.Tower.Norm.Coeff
