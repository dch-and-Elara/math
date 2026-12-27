import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel

namespace Seven.Tower.Norm
noncomputable section

/-- The two restrictions and two traces, after untwisting. These are identities
of maps, and impose no cardinality or nondegeneracy assumptions. -/
structure Maps (A B U : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup U] where
  i : A →+ U
  j : B →+ U
  n : U →+ A
  m : U →+ B
  σ : U →+ U
  tr : ∀ u, i (n u) = u + σ u
  skew : ∀ u, j (m u) = u - σ u
  ni : ∀ x, n (i x) = x+x
  mj : ∀ x, m (j x) = x+x
  nj : ∀ x, n (j x) = 0
  mi : ∀ x, m (i x) = 0

variable {A B U : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
namespace Maps
variable (Q : Maps A B U)
def N : U →+ A × B := Q.n.prod Q.m
def R : A × B →+ U := Q.i.coprod Q.j

theorem rn (u : U) : Q.R (Q.N u) = u + u := by
  change Q.i (Q.n u) + Q.j (Q.m u) = _
  rw [Q.tr,Q.skew]
  abel

theorem nr (x : A × B) : Q.N (Q.R x) = x + x := by
  change (Q.n (Q.i x.1 + Q.j x.2),Q.m (Q.i x.1 + Q.j x.2)) = _
  rw [map_add,map_add,Q.ni,Q.nj,Q.mj,Q.mi,add_zero,zero_add]
  rfl
end Maps

abbrev twice (X : Type) [AddCommGroup X] := nsmulAddMonoidHom (α := X) 2

/-- Galois descent for points. The restrictions on cohomology need not
be injective, so these properties are kept separate from Maps. -/
structure Points (A B U : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup U]
    extends Maps A B U where
  inj : Function.Injective i
  inj' : Function.Injective j
  fixed : ∀ u, σ u = u → u ∈ i.range
  anti : ∀ u, σ u = -u → u ∈ j.range

namespace Points
variable (Q : Points A B U)

theorem ker_n (u : U) : Q.n u = 0 ↔ ∃ b, Q.j b = u := by
  constructor
  · intro h
    apply Q.anti
    have hx := Q.tr u
    rw [h,map_zero] at hx
    exact eq_neg_of_add_eq_zero_right hx.symm
  · rintro ⟨b,rfl⟩
    exact Q.nj b

theorem norm_kernel : Nat.card Q.N.ker = Nat.card (twice B).ker := by
  let f : (twice B).ker → Q.N.ker := fun b => ⟨Q.j b,by
    apply Prod.ext
    · exact Q.nj _
    · exact (Q.mj _).trans (by simpa [twice,two_smul] using AddMonoidHom.mem_ker.mp b.property)⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun _ _ h =>
    Subtype.ext (Q.inj' (congrArg Subtype.val h)),?_⟩)).symm
  rintro ⟨u,hu⟩
  have hn : Q.n u = 0 := congrArg Prod.fst (AddMonoidHom.mem_ker.mp hu)
  obtain ⟨b,rfl⟩ := (Q.ker_n u).mp hn
  have hm : Q.m (Q.j b) = 0 := congrArg Prod.snd (AddMonoidHom.mem_ker.mp hu)
  exact ⟨⟨b,by rw [AddMonoidHom.mem_ker]; simpa [twice,two_smul,Q.mj] using hm⟩,rfl⟩

theorem res_kernel : Nat.card Q.R.ker = Nat.card (twice B).ker := by
  let f : Q.R.ker → (twice B).ker := fun x => ⟨x.val.2,by
    have h := Q.nr x.val
    rw [AddMonoidHom.mem_ker.mp x.property,map_zero] at h
    rw [AddMonoidHom.mem_ker]
    simpa [twice,two_smul] using congrArg Prod.snd h.symm⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · rintro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,k⟩ e
    have he : b = d := congrArg Subtype.val e
    subst d
    change Q.i a + Q.j b = 0 at h
    change Q.i c + Q.j b = 0 at k
    exact Subtype.ext (Prod.ext (Q.inj (add_right_cancel (h.trans k.symm))) rfl)
  · rintro ⟨b,hb⟩
    have h := Q.skew (Q.j b)
    have he : Q.m (Q.j b) = 0 := by
      rw [Q.mj]; simpa [twice,two_smul] using AddMonoidHom.mem_ker.mp hb
    rw [he,map_zero] at h
    obtain ⟨a,ha⟩ := Q.fixed _ (sub_eq_zero.mp h.symm).symm
    refine ⟨⟨(-a,b),?_⟩,rfl⟩
    change Q.i (-a) + Q.j b = 0
    rw [map_neg,ha,neg_add_cancel]

/-- Projection to the first norm. This works with infinite local point groups. -/
theorem norm_index :
    Q.N.range.index = (twice B).range.index * Q.n.range.index := by
  let k := AddMonoidHom.inr A B
  let p := AddMonoidHom.fst A B
  have h1 : Q.N.range.comap k = (twice B).range := by
    ext b
    constructor
    · rintro ⟨u,h⟩
      have hn : Q.n u = 0 := congrArg Prod.fst h
      obtain ⟨c,rfl⟩ := (Q.ker_n _).mp hn
      have hm : Q.m (Q.j c) = b := congrArg Prod.snd h
      exact ⟨c,by simpa [twice,two_smul,Q.mj] using hm⟩
    · rintro ⟨c,rfl⟩
      exact ⟨Q.j c,Prod.ext (Q.nj _) (by change Q.m (Q.j c) = (twice B) c
                                         simp [Q.mj,twice,two_smul])⟩
  have h2 : k.range ⊔ Q.N.range = Q.n.range.comap p := by
    apply le_antisymm
    · apply sup_le
      · rintro _ ⟨b,rfl⟩; exact ⟨0,Q.n.map_zero⟩
      · rintro _ ⟨u,rfl⟩; exact ⟨u,rfl⟩
    · rintro ⟨a,b⟩ ⟨u,hu⟩
      change Q.n u = a at hu
      subst a
      have h : k (b-Q.m u) + Q.N u ∈ k.range ⊔ Q.N.range :=
        AddSubgroup.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩
      simpa [k,Maps.N] using h
  have h3 : Function.Surjective p := fun a => ⟨(a,0),rfl⟩
  rw [← AddSubgroup.relIndex_mul_index (show Q.N.range ≤ k.range ⊔ Q.N.range from le_sup_right),
    AddSubgroup.relIndex_sup_right,← AddSubgroup.index_comap,h1,h2,
    AddSubgroup.index_comap_of_surjective _ h3]

end Points
end
#print axioms Points.norm_index
#print axioms Points.res_kernel
end Seven.Tower.Norm
