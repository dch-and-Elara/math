import Article.OneTop

namespace Multislice
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1060000
variable {I B P G : Type} [Fintype P] [Fintype B] [AddCommGroup G]
    {R : Finset I} {S : Finset (Word I B)} {f : Word I B → G} {μ : P → ℕ}
    {a : P} {i j : I} {b c t : B} {x : Word I B}

omit [Fintype B] in
theorem row_sub (S : Finset (Word I B)) (i) (b) (j) :
    row S i b j ⊆ letters S j := letters_mono (slice_sub _ _ _) _

omit [Fintype B] in
theorem transpose : t∈row S i b j ↔ b∈row S j t i := by
  simp only [row,letters,mem_image,mem_slice]
  exact exists_congr fun x => by tauto

namespace Top
variable (H : Top R μ S f a) (hi : Full R S (μ a) i) (hb : b∈letters S i)

include H hi hb in
theorem stable (hj : j∈R) (ne : j≠i) (h : (row S i b j).card < μ a-1) :
    row S i b j = letters S j := by
  refine Finset.Subset.antisymm (row_sub _ _ _ _) ?_
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  by_contra bad
  have n : b ≠ x i := fun e => bad (mem_letters (mem_slice.mpr ⟨hx,e.symm⟩) _)
  let d := fun k => if k=j then row S i b j else (row S i (x i) k).erase (x k)
  have sx : x ∈ slice S i (x i) := mem_slice.mpr ⟨hx,rfl⟩
  have small (k) (_ : k∈R) (_ : k≠i) : (d k).card < μ a-1 := by
    unfold d
    split
    · exact h
    exact (card_erase_lt_of_mem (mem_letters sx k)).trans_le (H.bounds hi (mem_letters hx _) _)
  have avoid (k) (_ : k∈R) (_ : k≠i) : x k∉d k := by
    unfold d;split
    next e => subst k;exact bad
    exact notMem_erase _ _
  obtain ⟨y,hy,ny,r,z⟩ := H.box hi hx hb n d small avoid
  rcases r with e|e
  · apply ny
    apply determine H.valid.fixed H.valid.const hx hy j
    intro k l q
    by_cases g : k=i
    · rw [g,e]
    by_contra f
    apply z k l g
    unfold d
    rw [ite_eq_right q]
    exact mem_erase.mpr ⟨f,mem_letters (mem_slice.mpr ⟨hy,e⟩) _⟩
  apply z _ hj ne
  unfold d;rw [ite_eq_left rfl]
  exact mem_letters (mem_slice.mpr ⟨hy,e⟩) _

include H hi hb in
theorem nonfull (hj : j∈R) (ne : j≠i) (h : ¬Full R S (μ a) j) :
    row S i b j = letters S j := by
  rcases (H.bounds hi hb j).eq_or_lt with e|e
  · exact eq_of_subset_of_card_le (row_sub _ _ _ _) (e ▸ by
      have l := H.limit hj
      have m : (letters S j).card ≠ μ a := fun z => h ⟨hj,z⟩
      omega)
  exact H.stable hi hb hj ne e

include H hi hb in
theorem full_row (hj : Full R S (μ a) j) (ne : j≠i) :
    (row S i b j).card = μ a-1 := by
  rcases (H.bounds hi hb j).eq_or_lt with e|e
  · exact e
  have z := H.stable hi hb hj.1 ne e
  rw [z,hj.2] at e
  omega

include H hi hb in
theorem hole (hj : Full R S (μ a) j) (ne : j≠i) :
    ∃ t ∈ letters S j, row S i b j = (letters S j).erase t := by
  have z := H.full_row hi hb hj ne
  have e : (letters S j \ row S i b j).card = 1 := by
    rw [card_sdiff_of_subset (row_sub _ _ _ _),hj.2,z];have := H.big;omega
  obtain ⟨t,k⟩ := card_eq_one.mp e
  obtain ⟨m,n⟩ := mem_sdiff.mp (show t∈letters S j \ row S i b j by rw [k];simp)
  refine ⟨t,m,eq_of_subset_of_card_le ?_ (by rw [card_erase_of_mem m,hj.2,z])⟩
  intro c hc
  exact mem_erase.mpr ⟨fun w => n (w ▸ hc),row_sub _ _ _ _ hc⟩

include H hi in
theorem no_rectangle (hj : Full R S (μ a) j) (ne : j≠i)
    (t1 : t∈letters S j) (a1 : b∈letters S i) (a2 : c∈letters S i)
    (m : t∉row S i b j) (n : t∉row S i c j) : b=c := by
  obtain ⟨w,_,e⟩ := H.hole hj t1 hi ne.symm
  rw [transpose,e,mem_erase] at m n
  exact (not_ne_iff.mp (fun h => m ⟨h,a1⟩)).trans (not_ne_iff.mp (fun h => n ⟨h,a2⟩)).symm

end Top
end
end Multislice
