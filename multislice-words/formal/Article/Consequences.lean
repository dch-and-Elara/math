import Article.Classified

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
variable {I B P G : Type} [Fintype P] [AddCommGroup G]
    {R K : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {x : Word I B} {a : P}

theorem restore (A : Block R S f K) (hx : x∈S) (len : K.card=μ a)
    (ih : Strong (R \ K) (remove μ a) (pin S K x) f) : Strong R μ S f := by
  constructor
  · intro i hi
    by_cases j : i∈K
    · exact A.row_uniform j
    exact A.outside_balance hx j (ih.balance _ (mem_sdiff.mpr ⟨hi,j⟩))
  · intro i hi j hj h
    have e : i≠j := by
      obtain ⟨_,_,s,_⟩ := h;exact fun q => s (by rw [q])
    by_cases n : i∈K
    · exact A.flip i n j (A.interior n h) e
    have l : j∉K := fun q => n (A.interior q h.symm)
    exact A.outside_exchange hx n l (ih.pairs _ (mem_sdiff.mpr ⟨hi,n⟩) _
      (mem_sdiff.mpr ⟨hj,l⟩) (A.outside_witness hx n l h))
  intro k hk
  obtain ⟨T,V,card⟩ := ih.fam k hk
  have lift (J) (h : J∈T) : Block R S f J ∧ J.card=k :=
    ⟨A.lift hx (V.blocks J h).1,(V.blocks J h).2⟩
  have outside (i) (hi : i∈R) (g : (letters S i).card=k) (n : i∉K) :
      ∃ J∈T, i∈J :=
    V.cover i (mem_sdiff.mpr ⟨hi,n⟩) (by rw [A.alphabet hx n,g])
  rw [parts_remove μ a (by omega : 0<k)]
  by_cases q : μ a=k
  · have ne : K∉T := by
      intro m
      obtain ⟨j,hj⟩ := A.ne
      exact (mem_sdiff.mp ((V.blocks K m).1.inc hj)).2 hj
    refine ⟨insert K T,⟨?_,?_⟩,by rw [card_insert_of_notMem ne,card,ite_eq_left q,add_comm]⟩
    · intro J m
      rcases mem_insert.mp m with rfl|m
      · exact ⟨A,len.trans q⟩
      exact lift J m
    intro i hi g
    by_cases n : i∈K
    · exact ⟨K,mem_insert_self _ _,n⟩
    obtain ⟨J,s,p⟩ := outside i hi g n
    exact ⟨J,mem_insert_of_mem s,p⟩
  refine ⟨T,⟨lift,?_⟩,by rw [ite_eq_right q,zero_add,card]⟩
  exact fun i hi g => outside i hi g fun m => q (len.symm.trans ((A.full i m).symm.trans g))

theorem Classified.strong (h : Classified f R μ S) : Strong R μ S f := by
  induction h with
  | @binary R μ S small c =>
    refine ⟨fun i _ => c.uniform i,fun i hi j hj => c.tail.pair hi hj,?_⟩
    intro k hk
    refine ⟨∅,⟨by simp,?_⟩,?_⟩
    · intro i _ j
      have := c.tail.narrow_row i
      omega
    have e : ∀ a, μ a≠k := fun a => by have := small a;omega
    simp [number,e]
  | strip _ _ _ A len hx _ ih => exact restore A hx len ih

theorem Classified.bounds (h : Classified f R μ S) {n} (hn : 2 ≤ n) (u : ∀ a, μ a≤n)
    (i : I) : (letters S i).card ≤ n := by
  induction h with
  | binary _ C => exact (C.tail.narrow_row _).trans hn
  | @strip R μ S K x a _ _ A len hx _ ih =>
    by_cases k : i∈K
    · rw [A.full _ k,len];exact u _
    rw [←A.alphabet hx k]
    apply ih
    intro b
    by_cases e : b=a
    · simp [remove,e]
    simpa [remove,e] using u b

end
end Multislice
