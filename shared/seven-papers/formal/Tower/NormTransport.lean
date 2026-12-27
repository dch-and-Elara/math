import Tower.NormArithmetic

namespace Seven.Tower.Norm
noncomputable section
variable {A B U A' B' U' : Type}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup U']
  (a : A ≃+ A') (b : B ≃+ B') (u : U ≃+ U')

def move {X Y X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup X'] [AddCommGroup Y'] (e : X ≃+ X') (d : Y ≃+ Y') (f : X →+ Y) :
    X' →+ Y' := d.toAddMonoidHom.comp (f.comp e.symm.toAddMonoidHom)

theorem move_apply {X Y X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup X'] [AddCommGroup Y'] (e : X ≃+ X') (d : Y ≃+ Y') (f : X →+ Y)
    (x : X') : move e d f x = d (f (e.symm x)) := rfl

def Maps.transport (Q : Maps A B U) : Maps A' B' U' where
  i := move a u Q.i
  j := move b u Q.j
  n := move u a Q.n
  m := move u b Q.m
  σ := move u u Q.σ
  tr y := by simp [move_apply,Q.tr]
  skew y := by simp [move_apply,Q.skew]
  ni y := by simp [move_apply,Q.ni]
  mj y := by simp [move_apply,Q.mj]
  nj y := by simp [move_apply,Q.nj]
  mi y := by simp [move_apply,Q.mi]

def Exact.transport {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {g : X →+ Y} {f : A →+ B} (E : Exact g f)
    (f' : A' →+ B') (h : ∀ x, f' (a x) = b (f x)) : Exact g f' := by
  let e : f.ker →+ f'.ker := {
    toFun x := ⟨a x.val,by rw [AddMonoidHom.mem_ker,h,AddMonoidHom.mem_ker.mp x.property,map_zero]⟩
    map_zero' := Subtype.ext a.map_zero
    map_add' _ _ := Subtype.ext (a.map_add _ _) }
  have hi : Function.Injective e :=
    fun _ _ he => Subtype.ext (a.injective (congrArg Subtype.val he))
  have hs : Function.Surjective e := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := a.surjective y
    rw [AddMonoidHom.mem_ker,h] at hy
    exact ⟨⟨x,by rw [AddMonoidHom.mem_ker]; exact b.injective (hy.trans b.map_zero.symm)⟩,rfl⟩
  refine ⟨E.Sel,E.grp,E.fin,E.δ,e.comp E.ρ,E.inj,hs.comp E.onto,?_⟩
  rw [E.exactness]
  ext x
  rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,← e.map_zero,hi.eq_iff]

def pull (P : A →+ AddChar A ℂ) : A' →+ AddChar A' ℂ where
  toFun x := (P (a.symm x)).compAddMonoidHom a.symm.toAddMonoidHom
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem pull_inj {P : A →+ AddChar A ℂ} (h : Function.Injective P) :
    Function.Injective (pull a P) := by
  intro x y e
  apply a.symm.injective
  apply h
  ext z
  simpa [pull] using DFunLike.congr_fun e (a z)

def Pairings.transport {Q : Maps A B U} (P : Pairings Q) : Pairings (Q.transport a b u) where
  a := pull a P.a
  b := pull b P.b
  u := pull u P.u
  ndA := pull_inj _ P.ndA
  ndB := pull_inj _ P.ndB
  ndU := pull_inj _ P.ndU
  adjA y x := by simp [pull,Maps.transport,move_apply,P.adjA]
  adjB y x := by simp [pull,Maps.transport,move_apply,P.adjB]

open Primes
variable {D : Data} {n : ℕ} {V : Type} [Fintype V]

/-- Change only the identifications of the three Sha groups. In particular
the Selmer types, all local groups and the support are unchanged. -/
def Step.transport (T : Step D n V A B U) : Step D n V A' B' U' where
  sha := T.sha.transport a b u
  pts := T.pts
  branch := T.branch
  forward := T.forward.transport u (a.prodCongr b) _ (by
    intro x; apply Prod.ext <;> simp [Maps.transport,Maps.N,move_apply] <;> rfl)
  backward := T.backward.transport (a.prodCongr b) u _ (by
    rintro ⟨x,y⟩
    change (T.sha.transport a b u).R (a x,b y) = u (T.sha.R (x,y))
    simp [Maps.transport,Maps.R,move_apply])
  components := fun _ _ _ => (T.components (Finite.of_equiv _ a.symm.toEquiv)
    (Finite.of_equiv _ b.symm.toEquiv) (Finite.of_equiv _ u.symm.toEquiv)).transport a b u
  support := T.support
  places := T.places
  volume := T.volume
  torsion := T.torsion

theorem Step.transport_formula (T : Step D n V A B U) (h : T.SelmerFormula) :
    (T.transport a b u).SelmerFormula := h

end
#print axioms Step.transport
#print axioms Step.transport_formula
end Seven.Tower.Norm
