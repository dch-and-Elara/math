import Article.PivotExchange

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

include D in
theorem full_size (q : j∈U) : (letters T j).card=μ a-1 :=
  D.H.full_row D.pivot D.old (active_info q).2.2 (active_info q).2.1

theorem block_found (h : D.Maximal x) (mk : k∈D.marks x) :
    ∃ A, Block (R.erase i) T f A ∧ k∈A := by
  obtain ⟨u,e⟩ := D.marked.mp mk
  have g := D.H.big
  have ih := D.H.next D.pivot D.old
  have l := (mem_filter.mp u).1
  by_cases v : 4 ≤ μ a
  · exact ih.locate l (by rw [D.full_size u];omega)
  have sz : (letters T k).card=2 := by rw [D.full_size u];omega
  have z : ∃ t∈L k, t≠D.left k := by
    by_contra! n
    have p := (card_le_one (s:=L k)).mpr (fun y hy w hw => (n _ hy).trans (n _ hw).symm)
    change (letters T k).card ≤ 1 at p
    omega
  obtain ⟨t,m,n⟩ := z
  obtain ⟨j,mj,jk,xj,_,_,w⟩ := D.exchange h mk t m n
  have r := (mem_filter.mp mj).1
  have flip := ih.pairs k l j r ⟨x,h.1,by rw [e,xj];exact n.symm,w⟩
  refine ⟨{k,j},⟨insert_subset l (singleton_subset_iff.mpr r),⟨k,by simp⟩,?_,?_⟩,by simp⟩
  · intro q hq
    rw [card_pair jk.symm]
    rcases mem_insert.mp hq with rfl|hq
    · exact sz
    rw [mem_singleton.mp hq,D.full_size mj];omega
  intro q hq t ht ne
  simp only [mem_insert,mem_singleton] at hq ht
  rcases hq with rfl|rfl <;> rcases ht with rfl|rfl <;> first | exact flip | exact flip.symm | contradiction

theorem pivot_block (h : D.Maximal x) (mk : k∈D.marks x) :
    ∃ A, Block (R.erase i) T f A ∧ k∈A ∧ A ⊆ U ∧
      (∀ l∈A, D.left l=D.left k) := by
  obtain ⟨A,r,u⟩ := D.block_found h mk
  obtain ⟨g,e⟩ := D.marked.mp mk
  have f (l) (hl : l∈A) : l∈U ∧ D.left l=D.left k := by
    by_cases b : l=k
    · rw [b];exact ⟨g,rfl⟩
    have p : x l∈L k := by rw [row,←r.fills h.1 u];exact mem_image_of_mem _ hl
    have q : x l≠D.left k := (r.distinct h.1).ne hl u b |>.trans_eq e
    obtain ⟨j,mj,jk,xj,ej,_,w⟩ := D.exchange h mk (x l) p q
    have jA := r.interior u (j:=j) ⟨x,h.1,by rw [xj];exact (r.distinct h.1).ne u hl (Ne.symm b),w⟩
    have v := r.distinct h.1 jA hl xj
    exact v ▸ (show j∈U ∧ D.left j=D.left k from ⟨mj,ej⟩)
  exact ⟨A,r,u,fun j hj => (f j hj).1,fun j hj => (f j hj).2⟩

end
end Multislice.Change
