import Article.Wiring

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

variable {A : Lists I B}

omit [Fintype I] [Fintype B] in
theorem Pattern.decode (C : Pattern R S f d) (h : x∈S) : ∃ z ⊆ C.K, C.w z=x := by
  have a := (congrArg (fun T => x∈T) C.support).mp h
  simpa only [mem_image,mem_powerset] using a

def Pattern.cell (C : Pattern R S f d) (U : Finset I) := group C.L U

namespace Pattern
variable (C : Pattern R S f d)

omit [Fintype B] in
theorem cell_in {U} (u : U≠∅) : C.cell U ⊆ R := by
  intro i h
  have e := mem_group.mp h
  by_contra m
  exact u (e.symm.trans (C.law.outside i m))

omit [Fintype B] in
theorem cell_counts {U} (u : U≠∅) {z} (s : z⊆C.K) :
    content (C.cell U) (C.w z)=content (C.cell U) (C.w ∅) := by
  have k := C.law.groups U _ s
  have h : (R.filter fun i => C.L i=U)=C.cell U := by
    ext i
    rw [mem_filter,cell,mem_group]
    exact ⟨And.right,fun g => ⟨C.cell_in u (mem_group.mpr g),g⟩⟩
  rwa [h] at k

omit [Fintype B] in
theorem route (hx : x∈S) (ok : Allowed A S) {U} (u : U≠∅) (m : (C.cell U).Nonempty) :
    Route A x (C.cell U) := by
  obtain ⟨z,h,rfl⟩ := C.decode hx
  obtain ⟨i,hi⟩ := m
  obtain ⟨t,k⟩ := ne_empty_iff_nonempty.mp u
  have sub : U⊆C.K := (mem_group.mp hi : C.L i=U) ▸ C.law.sub i
  have g := stays_in h (singleton_subset_iff.mpr (sub k))
  refine ⟨⟨i,hi⟩,C.w (z ∆ {t}),(C.cell_counts u h).trans (C.cell_counts u g).symm,fun j hj =>
    ⟨?_,ok _ (C.point g) j⟩⟩
  rw [Ne,C.law.reads j _ h _ g,bit_add,mem_group.mp hj,show bit U {t}=1 by simp [bit,k]]
  have p : bit U z=0 ∨ bit U z=1 := by unfold bit;omega
  rcases p with p|p <;> rw [p] <;> decide

omit [Fintype B] in
theorem pairwise {U V} (h : U≠V) : Disjoint (C.cell U) (C.cell V) :=
  disjoint_left.mpr fun _ a b => h ((mem_group.mp a).symm.trans (mem_group.mp b))

omit [Fintype B] in
include C in
theorem find (hx : x∈S) (ok : Allowed A S) : Circuits R x A d := by
  let T := fun p => C.cell {p}
  have m (p) (hp : p∈C.K) : (T p).Nonempty := by
    obtain ⟨i,_,k⟩ := C.basis p hp
    exact ⟨i,mem_group.mpr k⟩
  have inj : Set.InjOn T C.K := by
    intro p hp q _ e
    obtain ⟨i,g⟩ := m p hp
    have l : i∈T q := e ▸ g
    exact singleton_inj.mp ((mem_group.mp g).symm.trans (mem_group.mp l))
  have plan : Routes R x A (C.K.image T) := by
    constructor
    · intro U h
      obtain ⟨p,_,rfl⟩ := mem_image.mp h
      exact C.cell_in (singleton_nonempty _).ne_empty
    · intro U h
      obtain ⟨p,g,rfl⟩ := mem_image.mp h
      exact C.route hx ok (singleton_nonempty _).ne_empty (m _ g)
    intro U h V k ne
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp k
    exact C.pairwise (fun e => ne (congrArg C.cell e))
  have z := plan.circuits
  rwa [card_image_iff.mpr inj,C.card] at z

end Pattern

end
end Multislice
