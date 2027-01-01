import Article.Elementary

namespace Multislice
open Finset Equiv
open scoped Classical symmDiff
noncomputable section
set_option maxHeartbeats 1280000
variable {I B P G : Type} [Fintype I] [Fintype B] [Fintype P] [AddCommGroup G]
    {R K L : Finset I} {S T : Finset (Word I B)} {f : Word I B → G}
    {μ : P → ℕ} {ν : B → ℕ} {a : P} {x y : Word I B}
    {i j : I} {d : ℕ}

omit [Fintype B] in
theorem Elementary.grow (A : Block R S f K) (hx : x∈S) (len : K.card=μ a)
    (e : Elementary (R \ K) (remove μ a) (pin S K x)) : Elementary R μ S := by
  obtain ⟨b,y,h,inj,E⟩ := e
  have hy : y∈S := by
    have t : y∈pin S K x := by rw [E];exact mem_image.mpr ⟨1,mem_univ _,rfl⟩
    exact (mem_pin.mp t).1
  have no (i) (m : i∈R) (n : i∉K) : b i≠a := by
    intro eq
    have z := h a
    rw [remove,Function.update_self] at z
    exact (card_pos.mpr (show ((R \ K).filter fun j => b j=a).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_sdiff.mpr ⟨m,n⟩,eq⟩⟩)).ne' z
  refine ⟨extend K a b,y,extend_fills A.inc len h,?_,?_⟩
  · intro i hi j hj eq t
    by_cases p : i∈K
    · by_cases q : j∈K
      · exact A.distinct hy p q t
      exact (no j hj q (by simpa [extend,p,q] using eq.symm)).elim
    by_cases q : j∈K
    · exact (no i hi p (by simpa [extend,p,q] using eq)).elim
    exact inj i (mem_sdiff.mpr ⟨hi,p⟩) j (mem_sdiff.mpr ⟨hj,q⟩)
      (by simpa [extend,p,q] using eq) t
  rw [factor_support A hx,E]
  ext z
  rw [grow_mem,mem_image]
  constructor
  · rintro ⟨σ,u,m,rfl⟩
    obtain ⟨τ,_,rfl⟩ := mem_image.mp m
    exact ⟨combine A.inc b a (σ,τ),mem_univ _,rfl⟩
  rintro ⟨σ,_,rfl⟩
  obtain ⟨⟨τ,ρ⟩,rfl⟩ := (product_perms A.inc len h).2 σ
  exact ⟨τ,_,mem_image_of_mem _ (mem_univ ρ),rfl⟩

omit [Fintype I] [Fintype B] in
theorem Block.active_peel (A : Block R S f K) (hx : x∈S) :
    (active R S).card = (active (R \ K) (pin S K x)).card + if K.card=2 then 2 else 0 := by
  have e : active R S=active (R \ K) (pin S K x) ∪ (if K.card=2 then K else ∅) := by
    ext i
    rw [active,active,mem_union,mem_filter,mem_filter,mem_sdiff]
    by_cases m : i∈K
    · rw [A.full _ m];split <;> simp_all [A.inc m]
    rw [A.alphabet hx m];split <;> simp [m]
  have n : Disjoint (active (R \ K) (pin S K x)) K :=
    disjoint_left.mpr fun _ m => (mem_sdiff.mp (mem_filter.mp m).1).2
  rw [e,card_union_of_disjoint (by split;exact n;simp)]
  split <;> simp_all

omit [Fintype B] in
theorem Elementary.one [Nonempty (I → P)] (w : Valid R μ S f)
    (e : S.card=price μ) (n : ∀ a, μ a≤1) : Elementary R μ S := by
  obtain ⟨b,l⟩ := singleton_filling n w.len
  have q : price μ=1 := prod_eq_one fun u _ => by
    have a : μ u=0 ∨ μ u=1 := by have := n u;omega
    rcases a with t|t <;> simp [t]
  obtain ⟨x,h⟩ := card_eq_one.mp (e.trans q)
  refine ⟨b,x,l,?_,?_⟩
  · intro i hi j hj v _
    have k := (l (b i)).le.trans (n _)
    exact card_le_one.mp k _ (mem_filter.mpr ⟨hi,rfl⟩) _ (mem_filter.mpr ⟨hj,v.symm⟩)
  have z : Subsingleton (young (label R b)) := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [label_count l,q])
  rw [h]
  ext u
  rw [mem_image,mem_singleton]
  exact ⟨by rintro rfl;exact ⟨1,mem_univ _,rfl⟩,fun ⟨τ,_,k⟩ => by rw [z.elim τ 1] at k;exact k.symm⟩

end
end Multislice
