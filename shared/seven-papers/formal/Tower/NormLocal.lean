import Tower.NormKummer
import Tower.NormOrbit

namespace Seven.Tower.Norm
noncomputable section
structure Local where
  A : Type
  B : Type
  U : Type
  left : AddCommGroup A
  right : AddCommGroup B
  up : AddCommGroup U
  q : Points A B U

attribute [instance] Local.left Local.right Local.up
namespace Local
variable (L : Local)

def idx := L.q.n.range.index

/-- Identify each Kummer image separately with its squareclass span. -/
def Tested (r : Row) : Prop :=
  ∃ (E : Geometric L.q) (C : Type) (_ : AddCommGroup C)
    (k : L.A →+ C) (l : L.B →+ C) (mask : C → ℕ),
    Function.Injective mask ∧ (∀ x y, k x = l y ↔ E.coincide x y) ∧
    Set.image mask k.range = {t | t ∈ Seven.Descent.spanOf r.left} ∧
    Set.image mask l.range = {t | t ∈ Seven.Descent.spanOf r.right}

theorem tested_index (r : Row) (h : L.Tested r) : L.idx = r.ratio := by
  obtain ⟨E,C,_,k,l,mask,hf,hk,ha,hb⟩ := h
  exact (E.interprets k l mask hf r hk ha hb).index

/-- At odd good ramification the local reduction on both sides has
the same target. The formal kernel is divisible by two. -/
def Good (p f : ℕ) : Prop :=
  ∃ (C : Type) (_ : AddCommGroup C) (_ : Finite C) (a : L.A →+ C) (u : L.U →+ C),
    Function.Surjective a ∧ (∀ x, u (L.q.i x) = a x) ∧
    (∀ y, u (L.q.σ y) = u y) ∧
    (∀ x, a x = 0 → ∃ z, z+z = x) ∧
    ∃ _ : Fact p.Prime, Nonempty (Fibre C p f)

theorem good_index (p f : ℕ) (hp : Signs p) (hf : f = 1 ∨ f = 2) (h : L.Good p f) :
    L.idx = 2^f := by
  obtain ⟨C,_,_,a,u,ha,hi,hu,h2,_,⟨R⟩⟩ := h
  obtain ⟨T⟩ := R.reduction hp
  obtain ⟨e⟩ := T.orbit_equiv hp hf
  have he : L.q.n.range = (twice C).range.comap a := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨u y,?_⟩
      rw [← hi,L.q.tr,map_add,hu]
      simp [twice,two_smul]
    · rintro ⟨c,hc⟩
      obtain ⟨z,rfl⟩ := ha c
      have hz : a (x - (z+z)) = 0 := by
        rw [map_sub,map_add,sub_eq_zero]
        simpa [twice,two_smul] using hc.symm
      obtain ⟨w,hw⟩ := h2 _ hz
      refine ⟨L.q.i w + L.q.i z,?_⟩
      rw [map_add,L.q.ni,L.q.ni,hw,sub_add_cancel]
  unfold idx
  rw [he,AddSubgroup.index_comap_of_surjective _ ha,← orbit_count f hf,← Nat.card_congr e]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card (twice C).range from Nat.card_pos)
  rw [AddSubgroup.index_mul_card,AddSubgroup.card_ker_mul_card_range]

/-- Three ways to eliminate a place. The unramified case uses a
surjective norm on the special fibre and lifting of the formal trace.
The last clause includes two coincident ramified branch lines. -/
def Quiet : Prop :=
  (∃ e : L.U ≃+ L.A × L.A, ∀ y, L.q.n y = (e y).1 + (e y).2) ∨
  (∃ (C F : Type) (_ : AddCommGroup C) (_ : AddCommGroup F)
      (a : L.A →+ C) (u : L.U →+ F) (r : F →+ C),
    Function.Surjective u ∧ Function.Surjective r ∧ (∀ y, a (L.q.n y) = r (u y)) ∧
    (∀ x, a x = 0 → ∃ z, z+z = x)) ∨
  (∃ (E : Geometric L.q) (C : Type) (_ : AddCommGroup C)
      (k : L.A →+ C) (l : L.B →+ C),
    (∀ x y, k x = l y ↔ E.coincide x y) ∧ k.range = l.range)

theorem quiet_index (h : L.Quiet) : L.idx = 1 := by
  apply AddSubgroup.index_eq_one.mpr
  apply AddMonoidHom.range_eq_top.mpr
  intro x
  rcases h with ⟨e,he⟩|⟨C,F,_,_,a,u,r,hu,hr,hc,h2⟩|⟨E,C,_,k,l,hk,he⟩
  · exact ⟨e.symm (x,0),by rw [he,e.apply_symm_apply]; simp⟩
  · obtain ⟨v,hv⟩ := hr (a x)
    obtain ⟨y,rfl⟩ := hu v
    obtain ⟨z,hz⟩ := h2 (x-L.q.n y) (by rw [map_sub,hc,hv,sub_self])
    exact ⟨L.q.i z + y,by rw [map_add,L.q.ni,hz,sub_add_cancel]⟩
  · have hx : k x ∈ l.range := he ▸ (show k x ∈ k.range from ⟨_,rfl⟩)
    obtain ⟨y,hy⟩ := hx
    obtain ⟨u,h,_⟩ := (E.coincide_iff _ _).mp ((hk _ _).mp hy.symm)
    exact ⟨u,h⟩
end Local
end
#print axioms Local.good_index
#print axioms Local.quiet_index
#print axioms Local.tested_index
end Seven.Tower.Norm
