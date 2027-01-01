import Article.Maximal

namespace Multislice.Change
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1430000
variable {I B P G : Type} [Fintype P] [Fintype B] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j k l : I} {b c t : B} {x y : Word I B}
    (D : Change R μ S f a i b c)
local notation "U" => Other R S (μ a) i
local notation "L" => row S i b
local notation "N" => row S i c
local notation "T" => slice S i b
local notation "V" => slice S i c

theorem marked_pos (h : D.Maximal x) : (D.marks x).Nonempty := by
  by_contra! e
  have a := mem_slice.mp h.1
  have m := mem_slice.mp (D.maximal_target h)
  have g := determine D.H.valid.fixed D.H.valid.const a.1 m.1 i
    (fun j _ n => D.away n (by rw [e];simp))
  exact D.ne (a.2.symm.trans ((congrFun g.symm i).trans m.2))

theorem lower_neighbor (h : D.Maximal x) (mk : k∈D.marks x)
    (u : t∈L k) (ne : t≠D.left k) :
    ∃ y∈T, y≠x ∧ ∀ j, j≠i → y j = (Function.update (D.replace x) k t) j ∨ j∈D.marks y := by
  have a := (D.marked.mp mk).1
  have kr := (mem_filter.mp a).2.1
  have ki := (mem_erase.mp (mem_filter.mp a).1).1
  let z := Function.update (D.replace x) k t
  have e : z i = c := (Function.update_of_ne ki.symm _ _).trans (D.replaced x)
  have p (j) (r : j∈R) (n : j≠i) : z j∈N j := by
    by_cases g : j=k
    · rw [g,show z k=t from Function.update_self _ _ _,(D.new_hole a).2]
      exact mem_erase.mpr ⟨ne,row_sub _ _ _ _ u⟩
    rw [show z j=_ from Function.update_of_ne g _ _]
    exact D.valid_target h.1 r n
  have o (j) (r : j∉R) : z j=x j := by
    have g : j≠k := fun w => r (w.symm ▸ kr)
    exact (Function.update_of_ne g _ _).trans (D.outside r)
  have d (j) (n : j≠i) : x j=z j ∨ j∈D.marks x := by
    by_cases g : j=k
    · subst j;exact .inr mk
    exact or_iff_not_imp_right.mpr fun q => (D.away n q).symm.trans (Function.update_of_ne g _ _).symm
  have notin : z∉V := by
    intro hz
    have eq := determine D.H.valid.fixed D.H.valid.const
      (mem_slice.mp (D.maximal_target h)).1 (mem_slice.mp hz).1 k
      (fun j _ n => Function.update_of_ne n _ _)
    have l : t=D.right k := by
      have v := congrFun eq k
      rwa [show z k=t from Function.update_self _ _ _,D.onMark mk] at v
    exact D.right_not a (l ▸ u)
  exact (D.test h.1 z e p o d).resolve_left notin

theorem lower_marks (h : D.Maximal x) (mk : k∈D.marks x)
    (hy : y∈T) (neq : y≠x)
    (w : ∀ j, j≠i → y j = (Function.update (D.replace x) k t) j ∨ j∈D.marks y) :
    ∃ l, l∉D.marks x ∧ l∈D.marks y ∧ D.marks y=insert l ((D.marks x).erase k) ∧
      D.Maximal y := by
  have sub : (D.marks x).erase k ⊆ D.marks y := by
    intro j hj
    obtain ⟨ne,m⟩ := mem_erase.mp hj
    have a := (D.marked.mp m).1
    have ki := (mem_erase.mp (mem_filter.mp a).1).1
    rcases w _ ki with e|e
    · rw [Function.update_of_ne ne,D.onMark m] at e
      exact (D.right_not a (e ▸ mem_letters hy j)).elim
    exact e
  have extra : ¬D.marks y ⊆ D.marks x := by
    intro all
    apply neq
    apply determine D.H.valid.fixed D.H.valid.const (mem_slice.mp h.1).1 (mem_slice.mp hy).1 k
    intro j _ n
    by_cases r : j=i
    · rw [r,(mem_slice.mp hy).2,(mem_slice.mp h.1).2]
    by_cases g : j∈D.marks y
    · exact (D.marked.mp g).2.trans (D.marked.mp (all g)).2.symm
    have e := (w j r).resolve_right g
    rw [Function.update_of_ne n,D.away r (fun a => g (sub (mem_erase.mpr ⟨n,a⟩)))] at e
    exact e
  obtain ⟨l,hl,n⟩ := not_subset.mp extra
  have e : (insert l ((D.marks x).erase k)).card = (D.marks x).card := by
    rw [card_insert_of_notMem (fun m => n (mem_erase.mp m).2),card_erase_add_one mk]
  have eq := eq_of_subset_of_card_le (insert_subset hl sub) (by rw [e];exact h.2 _ hy)
  exact ⟨l,n,hl,eq.symm,hy,fun w hw => (h.2 _ hw).trans (by rw [←eq,e])⟩

end
end Multislice.Change
