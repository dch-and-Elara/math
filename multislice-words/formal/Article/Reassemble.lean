import Article.OneBlock

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1080000
variable {I B P G : Type} [Fintype P] [Fintype B] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j : I} {b : B}

def tops (R : Finset I) (S : Finset (Word I B)) (n : ℕ) :=
  R.filter fun i => Full R S n i

omit [Fintype B] in
theorem top_mem {n} : i∈tops R S n ↔ Full R S n i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

namespace Top
variable (H : Top R μ S f a)
include H

theorem slice_block (hi : Full R S (μ a) i) (hb : b∈letters S i) :
    Block (R.erase i) (slice S i b) f (Other R S (μ a) i) := by
  have k : ∃ c∈letters S i, b≠c := by
    by_contra! z
    have n : (letters S i).card ≤ 1 := card_le_one.mpr (fun x hx y hy => (z _ hx).symm.trans (z _ hy))
    have := hi.2;have := H.big;omega
  obtain ⟨c,hc,ne⟩ := k
  exact (show Change R μ S f a i b c from ⟨H,hi,hb,hc,ne⟩).single_block

theorem top_count : (tops R S (μ a)).card = μ a := by
  obtain ⟨i,hi⟩ := H.pivot
  obtain ⟨x,hx⟩ := H.valid.ne
  have b := mem_letters hx i
  have w := H.slice_block hi b
  obtain ⟨k,m⟩ := w.ne
  have l := w.full _ m
  have j := (mem_filter.mp m).2
  rw [H.full_row hi b j (mem_erase.mp (mem_filter.mp m).1).1] at l
  have eq : Other R S (μ a) i = (tops R S (μ a)).erase i := by
    ext p;simp only [Other,tops,mem_filter,mem_erase,and_assoc]
  rw [eq,card_erase_of_mem (top_mem.mpr hi)] at l
  have n := card_pos.mpr (show (tops R S (μ a)).Nonempty from ⟨i,top_mem.mpr hi⟩)
  have := H.big;omega

/-- Reassemble each transposition by choosing a third full position.
This avoids dividing out a cofactor and works on 2-torsion as well. -/
theorem reassemble : Block R S f (tops R S (μ a)) := by
  have n := H.top_count
  have g := H.big
  refine ⟨filter_subset _ _,card_pos.mp (by omega),fun i hi =>
    (top_mem.mp hi).2.trans n.symm,?_⟩
  intro i hi j hj ne
  have h : ∃ k∈tops R S (μ a), k≠i ∧ k≠j := by
    by_contra! e
    have z : tops R S (μ a) ⊆ {i,j} := by
      intro k hk
      rw [mem_insert,mem_singleton];exact or_iff_not_imp_left.mpr (e _ hk)
    have := (card_le_card z).trans card_le_two;omega
  obtain ⟨k,hk,u,v⟩ := h
  have ki := top_mem.mp hi
  have kj := top_mem.mp hj
  intro x hx
  have a := H.slice_block (top_mem.mp hk) (mem_letters hx k)
  have t := a.flip i (mem_filter.mpr ⟨mem_erase.mpr ⟨u.symm,ki.1⟩,ki⟩)
    j (mem_filter.mpr ⟨mem_erase.mpr ⟨v.symm,kj.1⟩,kj⟩) ne x (mem_slice.mpr ⟨hx,rfl⟩)
  exact ⟨t.1,(mem_slice.mp t.2.1).1,t.2.2⟩

end Top
end
end Multislice
