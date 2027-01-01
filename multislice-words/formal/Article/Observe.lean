import Article.Profile

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

omit [Fintype I] [Fintype B] in
theorem bit_choose {p : I} {J : Finset I} : bit J {p} = if p∈J then 1 else 0 := by
  by_cases t : p∈J <;> simp [bit,t]

omit [Fintype I] [Fintype B] in
theorem bit_distinguish {L M K : Finset I} (a : L⊆K) (b : M⊆K) (m : M≠∅) (ne : L≠M) :
    ∃ z⊆K, bit L z=0 ∧ bit M z=1 := by
  by_cases t : M⊆L
  · obtain ⟨p,h⟩ := ne_empty_iff_nonempty.mp m
    obtain ⟨q,g,n⟩ := not_subset.mp (show ¬L⊆M from fun k => ne (Finset.Subset.antisymm k t))
    have u : p≠q := fun e => n (e ▸ h)
    refine ⟨{p,q},insert_subset (b h) (singleton_subset_iff.mpr (a g)),?_⟩
    simp [bit_insert (by simpa : p∉({q}:Finset I)),bit_choose,h,t h,g,n]
  obtain ⟨p,h,n⟩ := not_subset.mp t
  exact ⟨{p},singleton_subset_iff.mpr (b h),by simp [bit_choose,n,h]⟩

namespace Pattern
variable (C : Pattern R S f d)

omit [Fintype I] [Fintype B] in
theorem read_active (p : I) :
    p∈active R S ↔ C.L p≠∅ := by
  have v := C.point (empty_subset _)
  have e (y) (hy : y∈S) : ∃ z⊆C.K, C.w z=y := C.decode hy
  by_cases n : C.L p=∅
  · have h : (letters S p).card≤1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      obtain ⟨z,l,rfl⟩ := e _ hx
      obtain ⟨u,m,rfl⟩ := e _ hy
      exact (C.law.reads p _ l _ m).mpr (by simp [n,bit])
    rw [active,mem_filter]
    exact iff_of_false (fun k => by omega) (not_not.mpr n)
  obtain ⟨k,t⟩ := ne_empty_iff_nonempty.mp n
  have s := singleton_subset_iff.mpr (C.law.sub p t)
  have f : C.w ∅ p ≠ C.w {k} p := fun z => by
    have g := (C.law.reads p _ (empty_subset _) _ s).mp z
    simp [bit,t] at g
  have eq : letters S p = {C.w ∅ p,C.w {k} p} := by
    refine Finset.Subset.antisymm ?_ (insert_subset (mem_letters v _)
      (singleton_subset_iff.mpr (mem_letters (C.point s) _)))
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨z,h,rfl⟩ := e _ hx
    rw [mem_insert,mem_singleton,C.law.reads _ _ h _ (empty_subset _),C.law.reads _ _ h _ s]
    have g : bit (C.L p) z=0 ∨ bit (C.L p) z=1 := by unfold bit;omega
    simpa [bit_choose,t,show bit (C.L p) ∅=0 by simp [bit]] using g
  have r : p∈R := by by_contra k;exact n (C.law.outside p k)
  exact iff_of_true (mem_filter.mpr ⟨r,by rw [eq,card_pair f]⟩) n

omit [Fintype I] [Fintype B] in
theorem separated (p q : I) (h : q∈active R S) : Sep S p q ↔ C.L p ≠ C.L q := by
  constructor
  · rintro ⟨x,hx,y,hy,a,b⟩ eq
    obtain ⟨z,n,rfl⟩ := C.decode hx
    obtain ⟨u,k,rfl⟩ := C.decode hy
    rw [C.law.reads _ _ n _ k,eq] at a
    exact b ((C.law.reads _ _ n _ k).mpr a)
  intro ne
  obtain ⟨z,s,g,k⟩ := bit_distinguish (C.law.sub p) (C.law.sub q) ((C.read_active _).mp h) ne
  exact ⟨_,C.point s,_,C.point (empty_subset _),
    (C.law.reads p _ s _ (empty_subset _)).mpr (by simp [g,show bit (C.L p) ∅=0 by simp [bit]]),
    fun e => by have := (C.law.reads q _ s _ (empty_subset _)).mp e
                rw [k,show bit (C.L q) ∅=0 by simp [bit]] at this;omega⟩

end Pattern

end
end Multislice
