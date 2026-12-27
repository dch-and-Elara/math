import Tower.PairingKummerGuide
import Tower.KummerDual

namespace Seven.Tower.Signed
open Seven.Tower.Norm Seven.Tower.Ambient Seven.Tower.RationalSites
open Seven.Tower.Pairing Seven.Tower.Pairing.NeighborPicard
noncomputable section

variable {C D : Coeff rational}

structure Eigen (C : Coeff rational) where
  u : C.M
  a : ℚ
  acts : ∀ g, C.act g u = if character a g then -u else u

namespace Eigen
variable (P : Eigen C)

def cycle : (raw C).cycles :=
  signCycle (raw C) P.u (character P.a) (quadratic_character_lc _) (character_mul _)
    P.acts (fun _ => ⟨0,fun _ => Subsingleton.elim _ _⟩)

def lift : H C :=
  (doubling C).proj ⟨(P.cycle,-P.u),by
    change (2:ℕ) • P.cycle.val - (raw C).boundary (-P.u) = 0
    apply sub_eq_zero.mpr
    funext g
    change (2:ℕ) • signCochain C P.u (character P.a) g =
      C.act g (-P.u) - -P.u
    cases hg : character P.a g <;> simp [signCochain,P.acts,hg,two_nsmul,sub_eq_add_neg]⟩

def Soluble : Prop :=
  ∀ v, ∃ E : C.L v, ∀ g, C.embed v (P.cycle.val (rational.res v g)) = C.localAct v g E - E

def full (h : P.Soluble) : C.cycles :=
  signCycle C P.u (character P.a) (quadratic_character_lc _) (character_mul _) P.acts h

variable (f : C.Hom D) (h : Compatible D)

include h in
theorem soluble (fiso : ∀ v, Function.Bijective (f.fv v)) (x : D.Classes)
    (eq : incl D x = forgetTwo D (mapH f P.lift)) : P.Soluble := by
  intro v
  obtain ⟨p,rfl⟩ := covers v
  have hz := (AddMonoidHom.mem_range.mpr ⟨x,rfl⟩ : incl D x ∈ (incl D).range)
  rw [image h,eq,forget_mapH] at hz
  have e := (loc_iff h ((extend f).onCycles P.cycle) p).mp ((LocalGlobal.sha_iff _ _).mp hz.1 p)
  obtain ⟨y,hy⟩ := e
  obtain ⟨t,rfl⟩ := (fiso _).surjective y
  refine ⟨t,fun g => (fiso _).injective ?_⟩
  rw [f.nat,map_sub,f.eqv_v]
  exact hy g

theorem identify (x : D.Classes) (eq : incl D x = forgetTwo D (mapH f P.lift))
    (r : P.Soluble) : x = f.push (C.cls (P.full r)) := by
  apply incl_injective
  rw [eq,forget_mapH,incl_natural]
  rfl

end Eigen

variable {d : ℚ} [NeZero d] {K : Type} [Field K] [Algebra ℚ K]

set_option backward.isDefEq.respectTransparency false in
theorem scaling (r : K) (hr : r^2 = algebraMap ℚ K d) :
    Function.Bijective (scalePic r hr) := by
  let f := scaleCoordinate r hr
  let g := (ClassGroup.map f.symm.toRingHom f.symm.injective).toAdditive
  have gf : Function.LeftInverse g (scalePic r hr) := by
    intro x
    refine (ClassGroup.map_map f.toRingHom f.injective f.symm.toRingHom
      f.symm.injective x.toMul).trans ?_
    have e : f.symm.toRingHom.comp f.toRingHom = RingHom.id _ :=
      RingHom.ext fun z => f.symm_apply_apply z
    simp only [e]
    exact ClassGroup.map_id _
  have fg : Function.RightInverse g (scalePic r hr) := by
    intro x
    refine (ClassGroup.map_map f.symm.toRingHom f.symm.injective f.toRingHom
      f.injective x.toMul).trans ?_
    have e : f.toRingHom.comp f.symm.toRingHom = RingHom.id _ :=
      RingHom.ext fun z => f.apply_symm_apply z
    simp only [e]
    exact ClassGroup.map_id _
  exact ⟨gf.injective,fg.surjective⟩

end
#print axioms Eigen.soluble
#print axioms Eigen.identify
#print axioms scaling
end Seven.Tower.Signed
