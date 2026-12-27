import Tower.Selmer
import Mathlib.GroupTheory.IndexNSmul

namespace Seven.Tower.LocalGlobal

lemma finite_double (T : Type) [AddCommGroup T] [Finite T] :
    (nsmulAddMonoidHom (α:=T) 2).range.index = Nat.card (Two T) := by
  let f := nsmulAddMonoidHom (α:=T) 2
  have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [← AddSubgroup.index_eq_card, AddSubgroup.index_ker, mul_comm] at h
  have he : Nat.card f.ker = Nat.card (Two T) := rfl
  rw [← he]
  exact Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card f.range from Nat.card_pos)
    (f.range.index_mul_card.trans h)

theorem point_index {T M : Type} [AddCommGroup T] [AddCommGroup M] [Finite T]
    (r : ℕ) (e : M ≃+ (Fin r → ℤ) × T) (two : Nat.card (Two T) = 2) :
    (nsmulAddMonoidHom (α:=M) 2).range.index = 2^(r+1) := by
  have he : (nsmulAddMonoidHom (α:=(Fin r → ℤ) × T) 2).range =
      (nsmulAddMonoidHom (α:=Fin r → ℤ) 2).range.prod
        (nsmulAddMonoidHom (α:=T) 2).range := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨⟨y.1,rfl⟩,⟨y.2,rfl⟩⟩
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      exact ⟨(a,b),Prod.ext ha hb⟩
  rw [← AddSubgroup.index_map_equiv _ e,AddEquiv.map_range_nsmulAddMonoidHom,
    he,AddSubgroup.index_prod,AddSubgroup.index_range_nsmul,finite_double,two,pow_succ]
  simp

/-- Deduction from exactness on the two global cohomology groups before
any local constraints. The point group is supplied in Mordell-Weil
coordinates; two-torsion is read only on its finite summand. -/
theorem selmer_count {V : Type*} {G H T M : Type}
    [AddCommGroup G] [AddCommGroup H] [AddCommGroup T] [AddCommGroup M] [Finite T]
    {L : V → Type*} [∀ v, AddCommGroup (L v)] (loc : ∀ v, G →+ L v)
    [Fintype (Two (primary loc))] (r : ℕ)
    (e : M ≃+ (Fin r → ℤ) × T) (two : Nat.card (Two T) = 2)
    (i : M →+ H) (δ : H →+ G)
    (pt : i.ker = (nsmulAddMonoidHom (α:=M) 2).range)
    (ex : i.range = δ.ker)
    (hr : ∀ x : G, x ∈ δ.range ↔ (2:ℕ) • x = 0)
    (columns : List ℕ) (mat : selmer loc δ ≃ Seven.Descent.Solutions columns 0) :
    KummerCount (primary loc) r (Matrix.ways columns 0) := by
  apply count loc δ r columns _ mat hr
  rw [← ex,← AddSubgroup.index_ker,pt,point_index r e two]

#print axioms selmer_count
end Seven.Tower.LocalGlobal
