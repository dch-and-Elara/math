import Tower.NormMaps
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Seven.Tower.Norm
noncomputable section

structure Sites where
  G : Type
  group : Group G
  top : TopologicalSpace G
  V : Type
  Gv : V → Type
  res : ∀ v, Gv v → G

attribute [instance] Sites.group Sites.top

/-- Discrete geometric coefficients, including the possibly larger
geometric points over each completed field. The construction only uses
the displayed operators, so applies in particular to Galois actions. -/
structure Coeff (S : Sites) where
  M : Type
  ab : AddCommGroup M
  act : S.G → M →+ M
  L : S.V → Type
  abv : ∀ v, AddCommGroup (L v)
  embed : ∀ v, M →+ L v
  localAct : ∀ v, S.Gv v → L v →+ L v

attribute [instance] Coeff.ab Coeff.abv

namespace Coeff
variable {S : Sites} (C : Coeff S)

def boundary : C.M →+ (S.G → C.M) where
  toFun m g := C.act g m - m
  map_zero' := by ext; simp
  map_add' := by intro a b; funext g; simp only [map_add,Pi.add_apply]; abel

/-- Continuous crossed homomorphisms trivial at every place, with
some power of two a global coboundary. -/
def cycles : AddSubgroup (S.G → C.M) where
  carrier := {x | IsLocallyConstant x ∧ (∀ g h, x (g*h) = x g + C.act g (x h)) ∧
    (∀ v, ∃ t : C.L v, ∀ g, C.embed v (x (S.res v g)) = C.localAct v g t - t) ∧
    ∃ k : ℕ, (2^k : ℕ) • x ∈ C.boundary.range}
  zero_mem' := by
    refine ⟨IsLocallyConstant.zero,by simp,fun v => ⟨0,by simp⟩,0,?_⟩
    rw [smul_zero]; exact C.boundary.range.zero_mem
  add_mem' := by
    rintro x y ⟨hx,ex,lx,k,hk⟩ ⟨hy,ey,ly,j,hj⟩
    refine ⟨hx.add hy,?_,?_,k+j,?_⟩
    · intro g h
      simp only [Pi.add_apply,ex,ey,map_add]; abel
    · intro v
      obtain ⟨a,ha⟩ := lx v
      obtain ⟨b,hb⟩ := ly v
      exact ⟨a+b,fun g => by rw [Pi.add_apply,map_add,ha,hb,map_add]; abel⟩
    · rw [smul_add,pow_add]
      apply C.boundary.range.add_mem
      · rw [mul_comm,mul_smul]; exact C.boundary.range.nsmul_mem hk _
      rw [mul_smul]; exact C.boundary.range.nsmul_mem hj _
  neg_mem' := by
    rintro x ⟨hx,ex,lx,k,hk⟩
    refine ⟨hx.neg,?_,?_,k,?_⟩
    · intro g h
      rw [Pi.neg_apply,ex,Pi.neg_apply,Pi.neg_apply,map_neg]; abel
    · intro v
      obtain ⟨a,ha⟩ := lx v
      exact ⟨-a,fun g => by rw [Pi.neg_apply,map_neg,ha,map_neg]; abel⟩
    · rw [smul_neg]; exact C.boundary.range.neg_mem hk

def principal : AddSubgroup C.cycles := C.boundary.range.comap C.cycles.subtype
abbrev Classes := C.cycles ⧸ C.principal

def cls : C.cycles →+ C.Classes := QuotientAddGroup.mk' C.principal

theorem primary (x : C.Classes) : ∃ k : ℕ, (2^k : ℕ) • x = 0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective C.principal x
  obtain ⟨k,hk⟩ := z.property.2.2.2
  exact ⟨k,by rw [← map_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).mpr hk⟩

/-- Action of a quadratic character on the twisted coefficient
module and permutation of the two factors of restriction of scalars. -/
def twist (χ : S.G → Bool) : Coeff S :=
  { C with act := fun g => if χ g then -(C.act g) else C.act g
           localAct := fun v g => if χ (S.res v g) then -(C.localAct v g) else C.localAct v g }

def pairAct {M : Type} [AddCommGroup M] (f : M →+ M) (b : Bool) : M × M →+ M × M :=
  if b then (f.comp (AddMonoidHom.snd M M)).prod (f.comp (AddMonoidHom.fst M M))
  else f.prodMap f

def induced (χ : S.G → Bool) : Coeff S where
  M := C.M × C.M
  ab := inferInstance
  act g := pairAct (C.act g) (χ g)
  L v := C.L v × C.L v
  abv _ := inferInstance
  embed v := (C.embed v).prodMap (C.embed v)
  localAct v g := pairAct (C.localAct v g) (χ (S.res v g))

structure Hom (D : Coeff S) where
  f : C.M →+ D.M
  fv : ∀ v, C.L v →+ D.L v
  eqv : ∀ g a, f (C.act g a) = D.act g (f a)
  eqv_v : ∀ v g a, fv v (C.localAct v g a) = D.localAct v g (fv v a)
  nat : ∀ v a, fv v (C.embed v a) = D.embed v (f a)

namespace Hom
variable {C} {D : Coeff S} (T : C.Hom D)

def onCycles : C.cycles →+ D.cycles where
  toFun x := ⟨T.f ∘ x.val,by
    obtain ⟨hx,ex,lx,k,a,ha⟩ := x.property
    refine ⟨hx.comp T.f,?_,?_,k,T.f a,?_⟩
    · intro g h
      simp only [Function.comp_apply,ex,map_add,T.eqv]
    · intro v
      obtain ⟨b,hb⟩ := lx v
      exact ⟨T.fv v b,fun g => by
        rw [Function.comp_apply,← T.nat,hb,map_sub,T.eqv_v]⟩
    · funext g
      have he := congrArg T.f (congrFun ha g)
      simpa only [boundary,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.smul_apply,
        map_sub,T.eqv,map_nsmul,Function.comp_apply] using he⟩
  map_zero' := Subtype.ext (funext fun _ => T.f.map_zero)
  map_add' x y := Subtype.ext (funext fun _ => T.f.map_add _ _)

theorem preserves : C.principal ≤ D.principal.comap T.onCycles := by
  rintro x ⟨a,ha⟩
  refine ⟨T.f a,?_⟩
  funext g
  change D.act g (T.f a) - T.f a = T.f (x.val g)
  rw [← T.eqv,← map_sub]
  exact congrArg T.f (congrFun ha g)

def push : C.Classes →+ D.Classes :=
  QuotientAddGroup.map C.principal D.principal T.onCycles T.preserves

theorem push_cls (x : C.cycles) : T.push (C.cls x) = D.cls (T.onCycles x) := rfl

end Hom
end Coeff
end
#print axioms Coeff.primary
end Seven.Tower.Norm
